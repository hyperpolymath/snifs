<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000034
parent: 0195b1a0-5e1f-8000-8000-000000000030
position: 3
kind: page
tags:
  - developers
  - buffers
  - abi
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Buffer ABI

The buffer ABI lets the host pass arrays to a guest. Version 1 is hand-rolled `(ptr, len)` over WebAssembly linear memory, with a guest-side allocator. Implementations: `zig/src/buffer_abi.zig` and the Rust `snif-abi` crate. The formal contract is ledger row ABI-6 (see [[ABI-Proofs]]).

## Why hand-rolled

WebAssembly MVP exports cannot take a slice: there is no fat-pointer type, and Zig rejects `[]f32` parameters under the `wasm_mvp` calling convention. The Component Model (WIT, `list<f32>`) is the right long-term answer once records, variants and strings are needed. It is deferred because Zig 0.15 cannot emit components natively, it needs a WASI adapter, and it would add far more surface to verify.

## The exports

| Export | Zig | Rust | Meaning |
|---|---|---|---|
| `snif_alloc(len) -> ptr` | yes | yes | reserve `len` bytes; 0 means refused |
| `snif_dealloc(ptr, len)` | yes | yes | free the block that exactly matches `(ptr, len)`; anything else is ignored |
| `snif_reset()` | yes | — | forget every block (for reused instances) |
| `sum_f32(ptr, n) -> f32` | yes | yes | sum `n` f32 values |
| `scale_f32(ptr, n, k)` | yes | yes | multiply `n` values in place by `k` |
| `still_alive() -> i32` | yes | yes | returns 42 |
| `crash_oob_buffer(ptr, len) -> f32` | yes | — | deliberate out-of-bounds read, for tests |

All values are 32-bit (`usize` and `u32` on wasm32). Floats are little-endian IEEE 754 single precision.

## The call sequence

```
host                                   guest
 │ snif_alloc(4n) ───────────────────▶ │ find free slot, bump arena, record block (live)
 │ ◀──────────────────────────── ptr   │   or 0 if len = 0, arena full or table full
 │ write 4n bytes at ptr               │
 │ sum_f32(ptr, n) ──────────────────▶ │ lend(ptr, n): region check, mark block lent
 │                                     │ compute; clear lent
 │ ◀──────────────────────────── sum   │   or trap if the region is refused
 │ snif_dealloc(ptr, 4n) ────────────▶ │ block leaves the table
```

The host must run the whole sequence on one instance: use `Snif.Pool.with_instance/3`. A plain `Snif.call` re-instantiates every time and would invalidate the pointer.

## The allocator (Zig)

- 1 MiB static arena, bump allocation, every block 16-byte aligned.
- A table of at most 64 live blocks, each with base, length, `live` and `lent`.
- `snif_alloc` returns 0 when `len` is 0, the arena has no room or the table is full. It never overflows the arena and never hands out bytes a live block owns.
- `snif_dealloc` frees only an exact `(ptr, len)` match on a live, not-lent block. The arena rolls back only when the freed block is the latest one and no live block lies at or above it.

The Rust `snif-abi` registry follows the same rules with 8-byte alignment and `MAX_LIVE = 64`. Its demo guest's own `GlobalAlloc` is a 1 MiB bump arena that never frees, which is fine because each call gets a fresh instance.

## The region rule

A kernel may touch `[ptr, ptr + 4n)` only if all of these hold:

1. `ptr` is 4-aligned;
2. `4n` and `ptr + 4n` do not overflow;
3. one live block contains the whole range;
4. that block is not already lent to another region.

If any fails, the kernel traps, in every build mode, before touching memory. `n = 0` is allowed and touches nothing.

## Why the region check exists

Rebuilding a slice from a raw pointer (`data[0..len]` in Zig) has no bounds to check, in any build mode; only an access past the end of all linear memory traps. A probe of the earlier Zig guest read past a block, after free, and at never-allocated addresses without trapping: it returned a neighbour's data, freed data and zeros (receipt `verification/receipts/2026-12-01-abi-6/zig-probe.txt`). The sandbox held, but the answers were wrong. The region check fixes that, and 22 tests (11 cases, in both build modes) now pin it.

## Allocation failure

If `snif_alloc` returns 0 for a non-empty request, the host returns `{:error, {:alloc_failed, bytes}}` and runs no kernel. It must not report a sum of zero. Proven in the model as its own outcome (MODEL-1r), and tested ("allocation failure is an error verdict, not a sum of zero").
