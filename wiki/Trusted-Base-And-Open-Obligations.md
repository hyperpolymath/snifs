<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000045
parent: 0195b1a0-5e1f-8000-8000-000000000040
position: 4
kind: page
tags:
  - theorists
  - tcb
  - open
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Trusted base and open obligations

## What the guarantees rely on

| Assumption | Where it appears | Status |
|---|---|---|
| Wasmtime satisfies `FaithfulRuntime`: steps never get stuck, a trap leaves the host alive, return and timeout handlers preserve liveness, the only secret-to-reason channel is `redact` | hypothesis of SEC-1 and MODEL-1r | **open** (SEC-1-TCB) |
| The model's `Alive` is the BEAM's real notion of a schedulable process | `FaithfulRuntime.Alive` | trusted; `PartialAlive` only shows it is not vacuous |
| f32 values round-trip through 4 bytes | `F32Codec`, hypothesis of ABI-6 | trusted |
| Allocators keep live blocks disjoint | `Disjoint`, obligation of ABI-6 | Rust: bounded (RUST-2); Zig: tested |
| The Elixir host implements the model's `call` | — | tested, not proven |
| The guest code implements `region` (Zig `lend`, Rust `f32_region`) | — | Rust: bounded (RUST-2); Zig: tested |
| The Wasmex NIF (native code in the BEAM) is correct | — | trusted; built from pinned source |
| Compilers: rustc, Zig, Cranelift | — | trusted |
| The checkers: Agda, Idris2, Lean, Creusot/Why3 and solvers, Verus/Z3, Kani/CBMC | — | trusted; receipts record versions |

## The four open rows

### SEC-1-TCB: `wasmtime ⊨ FaithfulRuntime`

The plan is to discharge it against WasmCert-Coq in Rocq. Owner ruling (2026-12-01): **not critical for v1**. v1 states the trust boundary in the theorem's type, `(rt : FaithfulRuntime)`, so the assumption is visible to every reader. Even after v2, a gap would remain between the WasmCert specification and Wasmtime's compiled code.

### ABI-6-REF: refinement to the estate region rule

Half done (see [[ABI-Proofs]]). Open: read/write agreement, and a mechanical check of the transcription that is now checked by inspection.

### ABI-7b signature receipts

The gate includes six `burble_fft` exports and both Rust guests. The ledger still needs receipts for the extended signature checks. The FFT implementation's ownership and numerical behaviour remain unproved.

### RUST-2r: the allocator itself

The `unsafe impl GlobalAlloc` bump allocator in `demo-guest` (only its arithmetic, `bump_next`, is in RUST-2), and any model check of the wasm32 build rather than the 64-bit host build.

## Promising routes

These are directions, not commitments:

- **SEC-1-TCB.** Two routes, complementary: (a) a Rocq proof that the WasmCert-Coq semantics satisfies `FaithfulRuntime`, then a reconciled statement (this would also raise the theory rows' correspondence beyond `AGDA-VERIFIED`); (b) differential testing of Wasmtime against the WasmCert reference interpreter on the guests' own modules, which shrinks the spec-to-code gap empirically.
- **F32Codec.** Kani can prove the encode/decode round-trip for every finite f32 and the NaN classes, which would turn the hypothesis into a checked fact about the code.
- **ABI-6-REF.** Port `GuestRegion.agda`'s definitions mechanically, or state the refinement in Agda against the draft directly, to remove the inspection step.
- **RUST-2r.** Kani with a wasm32 target model, or a Verus proof of the bump allocator using `bump_next`'s existing specification.
