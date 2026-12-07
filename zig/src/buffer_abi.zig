// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// buffer_abi.zig — SNIF Buffer ABI v1: minimal working (ptr,len) linear-memory
// marshalling for crash-isolated BEAM NIFs.
//
// WHY THIS EXISTS
// ---------------
// The original burble_fft.zig exports `fn fft(data: []f32, n: usize)` — a SLICE
// parameter. Under the wasm32 `wasm_mvp` calling convention Zig REJECTS slice
// params ("parameter of type '[]f32' not allowed in function with calling
// convention 'wasm_mvp'"): WASM-MVP has no fat-pointer representation, so a
// (ptr,len) slice cannot be an export argument. This file implements the fix
// recommended by the buffer-abi design: hand-rolled (ptr,len) over WASM-MVP
// linear memory plus a guest-side bump allocator. Slices are LEGAL internally;
// they are reconstructed from a raw (ptr,len) INSIDE each export and never
// crossed the ABI boundary.
//
// COMPONENT-MODEL NOTE (deferred, per design)
// -------------------------------------------
// The design's option (b) — WebAssembly Component Model / WIT with `list<f32>`
// over the canonical ABI — is the right v2/v3 target once records/variants/
// strings proliferate. It is NOT used for v1: Zig 0.15 has no native
// component-model emit (it would require `wasm-tools component new` + a
// WASI-preview2 adapter + an authored .wit), it pulls in a far larger surface
// to verify, and it contradicts ADR-002 (wasm32-freestanding, no WASI). v1 is
// deliberately the simplest thing that builds today.
//
// BUILD INVARIANT (mirrors safe_nif.zig / the Justfile build-wasm recipe)
// ----------------------------------------------------------------------
// Compile with -OReleaseSafe and ship ReleaseSafe; both modes are built only to
// exhibit the discrimination, exactly as safe_nif.zig does.
//
// A slice rebuilt from a raw many-pointer has no bounds to check: `data[0..len]`
// accepts any `len`, in EITHER mode. Only an access past the end of linear memory
// traps in the engine. So the buffer exports do not rely on slice checks: each one
// first asks the live-block table for a REGION (below), and traps (`@trap()`, in
// every build mode) if the request is not one. A Node probe on the previous version
// read past a block, after free and at never-allocated addresses without trapping
// (verification/receipts/2026-12-01-abi-6/zig-probe.txt).
//
// ABI CONTRACT (language-agnostic; every future guest reimplements this surface)
// -----------------------------------------------------------------------------
// On wasm32 all pointers and usize are i32 at the WASM boundary, so:
//   snif_alloc(len: i32)            -> i32   byte-offset into linear `memory`, 0 = OOM
//   snif_dealloc(ptr: i32, len: i32)   -> void  (bump arena: only frees the most
//                                              recent allocation; see below)
//   snif_reset()                    -> void  reset arena to empty (per-call hook)
//   sum_f32(ptr: i32, len: i32)      -> f32   sum of `len` f32s at byte-offset ptr
//   scale_f32(ptr: i32, len: i32, k: f32) -> void  in-place multiply by k
// The linear memory itself is exported as `memory`, which is exactly what the
// host's Wasmex.Memory.{read_binary,write_binary} read/write against.

const std = @import("std");

// ── Bump arena ───────────────────────────────────────────────────────────────
// Fixed 1 MiB scratch in linear memory. No WASI, no libc, no general allocator.
// Deterministic for the proof obligations (Idris2 Compliance.idr fftBufValid /
// WasmArrayValid): a known fixed `memory` size and a 16-byte-aligned base.
//
// These globals live in LINEAR MEMORY (initialised by the module's data
// segment), NOT as mutable wasm (global) decls. A fresh instance re-runs the
// data segment, so re-instantiation is a correct no-shared-state reset — the
// pooled-worker (ADR-004 re-instantiate-per-call) model relies on this.
const ARENA_BYTES: usize = 1 << 20; // 1 MiB
var arena_buf: [ARENA_BYTES]u8 align(16) = [_]u8{0} ** ARENA_BYTES;
var arena_off: usize = 0;

/// Last allocation's start offset, so snif_dealloc can pop the most recent block
/// (a bump arena only supports LIFO free). NO_LAST = nothing to pop. (0 cannot be
/// the sentinel: the first block of the arena is at offset 0.)
const NO_LAST: usize = std.math.maxInt(usize);
var arena_last: usize = NO_LAST;

// ── Live-block table: the ABI-6 contract ─────────────────────────────────────
// verification/proofs/idris2/ABI/Region.idr states when a (ptr,len) request may
// be honoured: the whole byte range [ptr, ptr + 4*len) lies inside ONE live
// block, ptr is 4-aligned, and the block is not lent to another region. This
// table is the guest side of that contract (the Rust guest's snif-abi Registry
// is the same rule). A freed block leaves the table even when the bump arena
// cannot reclaim its bytes, so a stale pointer is refused, not read.
const MAX_LIVE: usize = 64;

const Block = struct {
    base: usize = 0, // absolute linear-memory address
    len: usize = 0,
    live: bool = false,
    lent: bool = false, // a region over it is in use
};

var blocks: [MAX_LIVE]Block = [_]Block{.{}} ** MAX_LIVE;

/// Reserve `len` bytes, 16-byte aligned (covers f32/i32/i64 alignment at once),
/// and record the block as live. Returns its linear-memory address, or 0 when
/// `len` is 0, the arena is full, or the table is full (the "third outcome").
export fn snif_alloc(len: usize) usize {
    if (len == 0) return 0;
    const slot = for (&blocks) |*b| {
        if (!b.live) break b;
    } else return 0;
    const a = std.mem.alignForward(usize, arena_off, 16);
    // a <= arena_buf.len (both multiples of 16), so this cannot overflow.
    if (len > arena_buf.len - a) return 0;
    arena_last = a;
    arena_off = a + len;
    const addr = @intFromPtr(&arena_buf[a]);
    slot.* = .{ .base = addr, .len = len, .live = true };
    return addr;
}

/// Free the live block (ptr, len): it leaves the table. A pointer or length that
/// matches no live block, or a block that is lent, is ignored. The arena rolls
/// back only when the block is the most recent allocation (a bump arena is LIFO).
export fn snif_dealloc(ptr: usize, len: usize) void {
    for (&blocks) |*b| {
        if (b.live and !b.lent and b.base == ptr and b.len == len) {
            b.live = false;
            const off = ptr - @intFromPtr(&arena_buf[0]);
            // Roll back only for the most recent block, and only if no other live
            // block lies at or above it: the arena may never hand out bytes a
            // live block still owns.
            if (off == arena_last and !liveAtOrAbove(ptr)) {
                arena_off = arena_last;
                arena_last = NO_LAST;
            }
            return;
        }
    }
}

/// Some live block starts at or above address `ptr`.
fn liveAtOrAbove(ptr: usize) bool {
    for (blocks) |b| {
        if (b.live and b.base >= ptr) return true;
    }
    return false;
}

/// Reset the arena and the table to empty. Call between SNIF invocations on a
/// reused instance (pairs with the host pool's per-call lifecycle).
export fn snif_reset() void {
    arena_off = 0;
    arena_last = NO_LAST;
    blocks = [_]Block{.{}} ** MAX_LIVE;
}

/// The region decision (Region.idr `region`): the first live block containing
/// [ptr, ptr + 4*n); refused if ptr is unaligned, the range overflows or no live
/// block contains it, or that block is already lent. On success the block is lent
/// until the caller clears `lent`.
fn lend(ptr: usize, n: usize) ?*Block {
    if (ptr % 4 != 0) return null;
    const bytes = std.math.mul(usize, n, 4) catch return null;
    const end = std.math.add(usize, ptr, bytes) catch return null;
    for (&blocks) |*b| {
        if (b.live and b.base <= ptr and end <= b.base + b.len) {
            if (b.lent) return null;
            b.lent = true;
            return b;
        }
    }
    return null;
}

// ── Buffer operations over (ptr,len) ─────────────────────────────────────────
// KEY RULE: slices may exist INTERNALLY; they may NEVER be export params
// (wasm_mvp rejects them — that is the whole bug we are fixing). Each export
// takes a raw (ptr,len) of i32s and rebuilds the slice itself.

/// Sum `len` consecutive f32 values starting at byte-offset `ptr`.
/// `len == 0` returns 0 without touching memory. Otherwise (ptr,len) must be a
/// region of a live block (see `lend`), or the call traps in every build mode.
export fn sum_f32(ptr: usize, len: usize) f32 {
    if (len == 0) return 0;
    const blk = lend(ptr, len) orelse @trap();
    defer blk.lent = false;
    const data: [*]f32 = @ptrFromInt(ptr);
    const xs = data[0..len]; // slice rebuilt INSIDE the guest (legal)
    var acc: f32 = 0;
    for (xs) |x| acc += x;
    return acc;
}

/// In-place: multiply each of `len` f32s at byte-offset `ptr` by `k`.
/// The "result" is the mutated buffer, read back by the host via the same ptr.
/// Returns nothing; `len == 0` is a no-op. Otherwise (ptr,len) must be a region
/// of a live block (see `lend`), or the call traps in every build mode.
export fn scale_f32(ptr: usize, len: usize, k: f32) void {
    if (len == 0) return;
    const blk = lend(ptr, len) orelse @trap();
    defer blk.lent = false;
    const data: [*]f32 = @ptrFromInt(ptr);
    const xs = data[0..len];
    for (xs) |*x| x.* *= k;
}

// ── Liveness / mode-discrimination witnesses ─────────────────────────────────

/// Always-true liveness probe (the buffer-ABI analogue of safe_nif.still_alive).
export fn still_alive() i32 {
    return 1;
}

/// Deliberate out-of-bounds read over a buffer: rebuilds a slice of `len`+1
/// elements but indexes element `len` (one past). ReleaseSafe TRAPS; ReleaseFast
/// returns a silent wrong value — exhibits the safety discrimination on the
/// BUFFER path (not just the scalar path), matching the eval's anti-property.
/// It deliberately does NOT use the region check: it is the witness of what an
/// unchecked (ptr,len) does, as the crash_* exports of safe_nif.zig are.
export fn crash_oob_buffer(ptr: usize, len: usize) f32 {
    if (ptr == 0) return 0;
    const data: [*]f32 = @ptrFromInt(ptr);
    const xs = data[0..len];
    var idx: usize = len; // one past the end — runtime value, not comptime
    if (xs.len == 0) idx = 0;
    return xs[idx]; // ReleaseSafe: trap; ReleaseFast: silent read
}

// ── Exhaustive-over-a-stated-domain tests (NOT compiled into the guest) ──────
// Run at the shipped integer width with `zig test -target wasm32-wasi` (usize = u32)
// and on the host (usize = u64); see verification/cbmc-zig/exhaustive.sh and
// docs/reports/quality/ZIG-CBMC-EXPERIMENT.adoc. `lend` reads the global block
// table, so this cannot run at `comptime`; it is an ordinary runtime test, exhaustive
// over the domain named in each test and checked against an oracle in arithmetic
// twice as wide as usize (it cannot wrap). TESTED-with-bounds, not a proof.
const MAXU: usize = std.math.maxInt(usize);
const Wide = std.meta.Int(.unsigned, @bitSizeOf(usize) * 2);

fn setTable(cfg: usize) void {
    snif_reset();
    switch (cfg) {
        0 => {}, // all empty
        1 => { // small blocks, one lent, one dead
            blocks[0] = .{ .base = 16, .len = 64, .live = true };
            blocks[1] = .{ .base = 96, .len = 32, .live = true };
            blocks[2] = .{ .base = 128, .len = 8, .live = true, .lent = true };
            blocks[3] = .{ .base = 200, .len = 16, .live = false };
        },
        2 => { // a block ending exactly at the top of the address space
            blocks[0] = .{ .base = 0, .len = 8, .live = true };
            blocks[1] = .{ .base = MAXU - 63, .len = 63, .live = true };
        },
        else => { // one block spanning the whole space
            blocks[0] = .{ .base = 0, .len = MAXU, .live = true };
        },
    }
}

/// Index of the block `lend` must return, or null. Exact arithmetic in `Wide`.
fn oracleLend(ptr: usize, n: usize) ?usize {
    if (@as(Wide, ptr) & 3 != 0) return null; // written differently from lend on purpose: a mutant of lend must not mutate the oracle
    const end: Wide = @as(Wide, ptr) + @as(Wide, n) * 4;
    for (blocks, 0..) |b, i| {
        if (b.live and b.base <= ptr and end <= @as(Wide, b.base) + b.len) {
            if (b.lent) return null;
            return i;
        }
    }
    return null;
}

test "lend matches the exact-arithmetic oracle (exhaustive over the stated domain)" {
    // domain: 4 tables x ptr in [0,260] and [MAX-260,MAX] x
    //         n in [0,70], [MAX/4-4,MAX/4+4], [MAX-4,MAX]  (every value, step 1)
    const ptr_ranges = [_][2]usize{ .{ 0, 260 }, .{ MAXU - 260, MAXU } };
    const n_ranges = [_][2]usize{ .{ 0, 70 }, .{ MAXU / 4 - 4, MAXU / 4 + 4 }, .{ MAXU - 4, MAXU } };
    var calls: usize = 0;
    var hits: usize = 0;
    for (0..4) |cfg| {
        for (ptr_ranges) |pr| {
            var ptr = pr[0];
            while (true) : (ptr += 1) {
                for (n_ranges) |nr| {
                    var n = nr[0];
                    while (true) : (n += 1) {
                        setTable(cfg);
                        const pre = blocks;
                        const want = oracleLend(ptr, n);
                        const got = lend(ptr, n);
                        calls += 1;
                        if (want) |i| {
                            hits += 1;
                            try testing.expect(got != null);
                            try testing.expectEqual(@intFromPtr(&blocks[i]), @intFromPtr(got.?));
                            try testing.expect(blocks[i].lent);
                            for (blocks, 0..) |b, j| {
                                if (j != i) try testing.expectEqual(pre[j].lent, b.lent);
                                try testing.expectEqual(pre[j].live, b.live);
                            }
                        } else {
                            try testing.expect(got == null);
                            for (blocks, 0..) |b, j| {
                                try testing.expectEqual(pre[j].lent, b.lent);
                                try testing.expectEqual(pre[j].live, b.live);
                            }
                        }
                        if (n == nr[1]) break;
                    }
                }
                if (ptr == pr[1]) break;
            }
        }
    }
    // the domain must actually exercise both outcomes (a vacuous oracle would pass)
    try testing.expect(hits > 1000 and hits < calls);
}

test "snif_alloc: result is in the arena, aligned, registered, and never overlaps (exhaustive over the stated domain)" {
    const lens = [_][2]usize{ .{ 0, 70 }, .{ ARENA_BYTES - 40, ARENA_BYTES + 40 }, .{ MAXU - 20, MAXU } };
    const offs = [_]usize{ 0, 1, 15, 16, 17, 100, ARENA_BYTES - 33, ARENA_BYTES - 16, ARENA_BYTES - 1, ARENA_BYTES };
    const arena_lo = @intFromPtr(&arena_buf[0]);
    var granted: usize = 0;
    for (offs) |off| {
        for (lens) |lr| {
            var len = lr[0];
            while (true) : (len += 1) {
                snif_reset();
                blocks[0] = .{ .base = arena_lo, .len = if (off == 0) 0 else off, .live = off != 0 };
                arena_off = off;
                const pre_off = arena_off;
                const addr = snif_alloc(len);
                if (addr != 0) {
                    granted += 1;
                    try testing.expect(addr % 16 == 0);
                    try testing.expect(addr >= arena_lo + pre_off);
                    try testing.expect(@as(Wide, addr) + len <= @as(Wide, arena_lo) + ARENA_BYTES);
                    var found = false;
                    for (blocks) |b| {
                        if (b.live and b.base == addr and b.len == len) found = true;
                    }
                    try testing.expect(found);
                } else {
                    // refusal changes no block
                    for (blocks[if (off == 0) 0 else 1..]) |b| try testing.expect(!b.live);
                }
                if (len == lr[1]) break;
            }
        }
    }
    try testing.expect(granted > 20);
}

test "snif_alloc: a full table refuses" {
    snif_reset();
    for (&blocks, 0..) |*b, i| b.* = .{ .base = i * 16, .len = 16, .live = true };
    try testing.expectEqual(@as(usize, 0), snif_alloc(16));
}

const testing = std.testing;
