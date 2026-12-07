// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// demo-guest: the Rust SNIF cdylib (target wasm32-unknown-unknown).
//
// Produces BYTE-IDENTICAL Snif behaviour to safe_nif.zig — same export names,
// same {:ok, [v]} / {:error, _trap} host shapes — so it is a drop-in for the
// existing `Snif` Elixir behaviour and pool: only wasm_bytes/0 + exports/0
// change. VERIFIED end-to-end via wasmtime + Node host driver:
//   fibonacci(10)=55, checked_add(2,3)=5, still_alive()=42;
//   crash_panic / crash_overflow / checked_add(MAX,1) all TRAP;
//   sum_f32([1..5])=15, scale_f32([1..5],10)=[10,20,30,40,50] (in-place buffer);
//   OOB buffer read => "memory access out of bounds" trap; host survives.
//
// Crate posture: #![deny(unsafe_code)] (NOT forbid — verified that forbid makes
// #[unsafe(no_mangle)] a hard error, since `no_mangle` is under the unsafe_code
// lint in rustc 1.95). Each export therefore carries a per-item
// #[allow(unsafe_code)] for the attribute only; all real unsafe is in snif-abi.
#![no_std]
#![deny(unsafe_code)]

extern crate alloc;
use core::panic::PanicInfo;

// A Rust panic in a SNIF MUST become a wasm trap (caught by the host), never an
// unwind. panic="abort" (profile) + this handler guarantee it.
#[panic_handler]
fn panic_to_trap(_: &PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

// Minimal #[global_allocator] so no_std + `alloc` links on freestanding wasm.
// PRODUCTION NOTE: replace this PoC bump arena with `lol_alloc` or `dlmalloc`
// (both no_std, both already audited upstream) for real dealloc/reuse. The bump
// arena here never frees, which is fine because the SNIF pool RE-INSTANTIATES
// per call (ADR-004) — every call gets a fresh linear memory, so the arena is
// reset for free between calls. The address arithmetic is
// `snif_abi::bump_next`, which is checked and Kani-verified; a failed request
// leaves the arena unchanged, so a later smaller request can still succeed.
mod galloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    const CAP: usize = 1 << 20; // 1 MiB
    static mut ARENA: [u8; CAP] = [0; CAP];
    static OFFSET: AtomicUsize = AtomicUsize::new(0);
    pub struct Bump;
    #[allow(unsafe_code)]
    // SAFETY: `alloc` returns null or a pointer into ARENA, aligned to
    // `l.align()`, with `l.size()` bytes that no earlier call returned
    // (`bump_next` only moves forward and stays inside CAP). `dealloc` is a no-op.
    unsafe impl GlobalAlloc for Bump {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            let base = (&raw mut ARENA).cast::<u8>();
            let b = base as usize;
            let step = |off| snif_abi::bump_next(b, off, l.size(), l.align(), CAP).map(|(_, n)| n);
            match OFFSET.fetch_update(Relaxed, Relaxed, step) {
                Ok(prev) => match snif_abi::bump_next(b, prev, l.size(), l.align(), CAP) {
                    Some((start, _)) => base.wrapping_add(start - b),
                    None => core::ptr::null_mut(),
                },
                Err(_) => core::ptr::null_mut(),
            }
        }
        unsafe fn dealloc(&self, _p: *mut u8, _l: Layout) {}
    }
}
#[global_allocator]
static GLOBAL: galloc::Bump = galloc::Bump;

// ── Buffer ABI (THE enabler the audit flagged as missing) ─────────────────
// Contract: host calls snif_alloc(len) -> writes its payload into the exported
// `memory` at the returned offset -> calls a buffer NIF with (ptr,len[,k]) ->
// reads results back out of `memory` -> snif_dealloc(ptr,len).

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn snif_alloc(len: u32) -> u32 {
    u32::try_from(snif_abi::host_alloc(len as usize)).unwrap_or(0)
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn snif_dealloc(ptr: u32, len: u32) {
    snif_abi::host_dealloc(ptr as usize, len as usize);
}

/// Read-only buffer NIF: sum n f32s at ptr.
///
/// Traps (wasm `unreachable`) unless (ptr, n) lies inside a live `snif_alloc` block and ptr is
/// 4-aligned.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn sum_f32(ptr: u32, n: u32) -> f32 {
    let Some(mut r) = snif_abi::f32_region(ptr as usize, n as usize) else {
        // Contract violation: trap at once. The host sees {:error, _}.
        core::arch::wasm32::unreachable()
    };
    snif_logic::sum_f32(r.as_mut_slice())
}

/// In-place buffer NIF: scale every element by k (host reads result back).
///
/// Traps (wasm `unreachable`), before writing anything, unless (ptr, n) lies inside a live
/// `snif_alloc` block and ptr is 4-aligned.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn scale_f32(ptr: u32, n: u32, k: f32) {
    let Some(mut r) = snif_abi::f32_region(ptr as usize, n as usize) else {
        // Contract violation: trap before any write. The host sees {:error, _}.
        core::arch::wasm32::unreachable()
    };
    snif_logic::scale_f32(r.as_mut_slice(), k);
}

// ── Scalar NIFs mirroring the Zig Snif surface ────────────────────────────

/// Fibonacci. Traps (wasm `unreachable`) when the result does not fit in i64
/// (n >= 93), as the checked arithmetic did before `fib` returned an Option.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn fibonacci(n: i32) -> i64 {
    match snif_logic::fib(n) {
        Some(v) => v,
        None => core::arch::wasm32::unreachable(),
    }
}

/// Add two signed integers.
///
/// # Panics
///
/// An overflowing sum panics and traps the guest.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn checked_add(a: i32, b: i32) -> i32 {
    match snif_logic::checked_add(a, b) {
        Some(v) => v,
        None => panic!("checked_add overflow"),
    }
}

/// Exercise the guest panic handler.
///
/// # Panics
///
/// Always panics to test host isolation.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn crash_panic() -> i32 {
    panic!("deliberate SNIF crash: isolation test")
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn crash_overflow() -> i32 {
    // runtime value via black_box so the overflow is a RUNTIME trap, not a
    // const-eval compile error (mirrors safe_nif.zig's runtime_max trick).
    let m = core::hint::black_box(i32::MAX);
    m + 1
}

#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn still_alive() -> i32 {
    42
}

// ── ABI model check (compile time) ──────────────────────────────────────────
// Every export above must have the wasm signature the verified Idris2 model
// lists for its name (ABI/Foreign.idr, ABI/BufferAbi.idr). The restated type
// must also be the export's real type, so neither side can drift silently.
// A mismatch fails `cargo build`. See snif_abi::sig for what this does and does
// not cover (it checks Rust source types; the built .wasm is checked apart).
snif_abi::assert_export!(snif_alloc: extern "C" fn(u32) -> u32);
snif_abi::assert_export!(snif_dealloc: extern "C" fn(u32, u32));
snif_abi::assert_export!(sum_f32: extern "C" fn(u32, u32) -> f32);
snif_abi::assert_export!(scale_f32: extern "C" fn(u32, u32, f32));
snif_abi::assert_export!(fibonacci: extern "C" fn(i32) -> i64);
snif_abi::assert_export!(checked_add: extern "C" fn(i32, i32) -> i32);
snif_abi::assert_export!(crash_panic: extern "C" fn() -> i32);
snif_abi::assert_export!(crash_overflow: extern "C" fn() -> i32);
snif_abi::assert_export!(still_alive: extern "C" fn() -> i32);
