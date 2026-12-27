<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000033
parent: 0195b1a0-5e1f-8000-8000-000000000030
position: 2
kind: page
tags:
  - developers
  - rust
  - howto
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Writing a Rust guest

The canonical Rust guest is the Cargo workspace in `rust/`. Decision record: `docs/decisions/0005-rust-wasm32-guest-and-verifier.adoc` (ADR 0005). The one-crate tree `rust-guest/` is a standalone experiment and is not loaded by anything.

## Not rustler

A Rust NIF built with rustler runs natively inside the BEAM and is not sandboxed. That defeats the point of a SNIF. CI bans the rustler stack with `cargo-deny`.

## Target

`wasm32-unknown-unknown`. It produces a self-contained module with zero imports. `wasm32-wasip1` would add a WASI import surface that the host would then have to refuse. CI asserts the built guest has zero imports.

## The release profile is the safety switch

In `rust/Cargo.toml` `[profile.release]`:

| Setting | Effect |
|---|---|
| `overflow-checks = true` | arithmetic overflow traps instead of wrapping |
| `panic = "abort"` + a panic handler that executes `unreachable` | a panic becomes a WebAssembly trap, never an unwind |
| `debug-assertions = true` | `debug_assert!` stays in the artifact |

Building without these is the Rust equivalent of shipping Zig ReleaseFast.

## The three crates

| Crate | Unsafe policy | Holds |
|---|---|---|
| `snif-logic` | `#![forbid(unsafe_code)]` | all arithmetic: `fib`, `checked_add`, `sum_f32`, `scale_f32`. No exports, no raw memory. This is what Creusot, Verus and Kani verify. |
| `snif-abi` | `#![deny(unsafe_code)]`, `#[allow]` on three items | the block registry (`Registry<N>`, `MAX_LIVE = 64`, 8-byte alignment), typed `F32Region`, `host_alloc`, `host_dealloc`, `f32_region`, and the checked bump arithmetic `bump_next`. Kani checks it (RUST-2). |
| `demo-guest` | `#![no_std]`, `#![deny(unsafe_code)]` | the `cdylib`: `#[unsafe(no_mangle)] pub extern "C" fn` exports that delegate to the other two crates; the panic handler; a 1 MiB bump `GlobalAlloc` that never frees. |

Why `deny` and not `forbid` in `demo-guest`: rustc classifies `#[no_mangle]` under the `unsafe_code` lint, so a crate-wide `forbid` makes exporting impossible. Each export carries a per-item `#[allow(unsafe_code)]` for the attribute only.

## Adding an export

1. Put the logic in `snif-logic`, as a safe function returning `Option` when it can fail:
   ```rust
   pub fn checked_add(a: i32, b: i32) -> Option<i32> { a.checked_add(b) }
   ```
2. Write its specification for the verifiers, gated by `cfg` so one source serves all of them: Creusot attributes under `#[cfg_attr(creusot, ensures(...))]`, Verus under `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`. Add a Kani harness under `#[cfg(kani)]` where a bounded check adds something (floats, for example). See [[Rust-Verification]].
3. Export it from `demo-guest`, turning `None` into a trap:
   ```rust
   #[allow(unsafe_code)]
   #[unsafe(no_mangle)]
   pub extern "C" fn checked_add(a: i32, b: i32) -> i32 {
       match snif_logic::checked_add(a, b) {
           Some(v) => v,
           None => panic!("checked_add overflow"),
       }
   }
   ```
4. Add it to `SnifDemo.RustGuest.exports/0`.
5. Build: `just build-rust-guest`.
6. Test it in `demo/test/snif_rust_guest_test.exs`.
7. Update `verification/proofs/idris2/ABI/RustDemo.idr` and its signature equivalence proof. Run `just abi-conformance` to compare the compiled guest against the model. The standalone example uses `RustStandalone.idr`.

## Buffer exports

Never dereference a raw `(ptr, len)`. Ask `snif_abi::f32_region(ptr, n)` for a region and trap if it says no:

```rust
pub extern "C" fn sum_f32(ptr: u32, n: u32) -> f32 {
    let Some(mut r) = snif_abi::f32_region(ptr as usize, n as usize) else {
        core::arch::wasm32::unreachable()
    };
    snif_logic::sum_f32(r.as_mut_slice())
}
```

The region is the only way to get a slice. See [[Buffer-ABI]].

## Running the verifiers

- Kani: `cd rust && cargo kani -p snif-logic && cargo kani -p snif-abi` (also in CI).
- Creusot and Verus: run locally; see [[Reproducing-Proofs]].
