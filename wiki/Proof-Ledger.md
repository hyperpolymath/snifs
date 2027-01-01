<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000041
parent: 0195b1a0-5e1f-8000-8000-000000000040
position: 0
kind: page
tags:
  - theorists
  - ledger
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# The proof ledger

`PROOF-STATUS.adoc` is the single place that says what is proven. It follows the estate's PROOF-POLICY. Each row has:

| Column | Meaning |
|---|---|
| ID | stable name, for example `SEC-1` |
| Statement | what the checked statement says, quoting the theorem where possible |
| Checker (domain) | tool and version; theory or engineering |
| Status | one of the tokens below |
| Correspondence | theory rows only: which systems agree on the statement |
| PWG | theory rows only: Proof Witness Grade |
| Receipt | the file under `verification/receipts/` holding the checker's output |

## Status tokens

| Token | Meaning |
|---|---|
| `proven` | a checker accepted it, and a receipt exists. "(bounded)" marks a bounded model check; "(conditional on X)" marks an explicit hypothesis. |
| `proven-with-postulates` | accepted, but relying on postulates or axioms beyond the stated ones |
| `tested-only` | supported by tests, not a proof |
| `argued` | an argument in prose, not machine-checked |
| `open` | not done |

## Census

The 27 rows in `PROOF-STATUS.adoc` include the ABI-7b receipt dated 2027-01-01.

| Token | Rows |
|---|---|
| `proven` | 22 |
| `proven-with-postulates` | 0 |
| `tested-only` | 2 (ABI-C, GAP-1b) |
| `argued` | 0 |
| `open` | 3 (SEC-1-TCB, ABI-6-REF, RUST-2r) |
| **Total** | **27** |

Receipts for the 22 proven rows: 12 in `R/` (`2026-11-30`), 4 in `R1/` (Rust-1), 1 in `R2/` (Rust-2), 1 in `M/` (MODEL-1r), 2 in `G/` (gates), 1 in `B/` (ABI-6) and 1 in `2027-01-01-abi-7b/`.

## All rows

| Row | Statement (short) | Checker | Status |
|---|---|---|---|
| ABI-1 | address and pointer facts (`checkAddrOutOfBounds`, `safePtrNeverNull`, `regionLengthBounded`) | Idris2 | proven |
| ABI-2 | value-type sizes 4 or 8, natural alignment, padding facts | Idris2 | proven |
| ABI-3 | per-platform pointer and integer sizes; `WasmMaxPages * WasmPageSize = 4294967296` | Idris2 | proven |
| ABI-4 | the 8 `safe_nif` spec records have the stated types and arities | Idris2 | proven |
| ABI-5 | each of the 8 records is `ScalarABICompliant` | Idris2 | proven |
| ABI-7a | the 7 `buffer_abi` spec records have the stated types (3 void) | Idris2 | proven |
| TP-1 | well-formedness of `WasmTrapKind`, `SNIFCallResult`, `CompilationMode` | Idris2 | proven |
| TP-2 | 17 Lean theorems: functor and monad laws for `SNIFResult`, build-mode safety, value sizes | Lean 4 | proven |
| DOM-1 | `dichotomy`, `no-reflect`, `deniable-upto-redaction`, `perfect-deniable` | Agda (theory) | proven |
| SEC-1 | `Model.isolation` | Agda (theory) | proven, conditional on `rt` |
| MODEL-1r | `alloc-failure-traps`, `alloc-failure-not-ok`, `buffer-isolation` | Agda (theory) | proven, conditional on `rt` |
| KANI-1 | `checked_add` exact or `None` for all `i32` pairs | Kani | proven |
| KANI-2 | `sum_f32` of the empty slice is `0.0` | Kani | proven |
| KANI-3 | `sum_f32` is the bit-exact IEEE left fold, lengths 0–3, finite inputs | Kani | proven (bounded) |
| KANI-4 | `scale_f32` elements are bit-exact IEEE products, lengths 0–3, finite inputs | Kani | proven (bounded) |
| RUST-1a | `fib` and `checked_add` functionally correct; float kernels panic-free | Creusot | proven |
| RUST-1b | same integer statements; float kernels as chains of `add_ensures`/`mul_ensures` | Verus | proven |
| RUST-2 | `snif-abi` regions: five harnesses, bounded | Kani | proven (bounded) |
| GATE-1a | the gate comparator `conforms` is exactly the conformance relation | Creusot | proven |
| GATE-1b | same statement | Verus | proven |
| ABI-6 | byte-level region contract | Idris2 | proven, conditional on `F32Codec` |
| ABI-C | spec records agree with compiled Zig and Rust exports | gate run | tested-only |
| GAP-1b | metamorphic tests of scalar kernels | ExUnit | tested-only |
| SEC-1-TCB | `wasmtime ⊨ FaithfulRuntime` | Rocq (WasmCert-Coq) | open |
| ABI-6-REF | `Region.idr` refines the estate guest-region rule | Idris2 | open (half done) |
| ABI-7b | signature lists for `burble_fft` and both Rust guests | Idris2 | proven |
| RUST-2r | the `GlobalAlloc` bump allocator itself; the wasm32 build | Kani | open |

## Theory-row grades

All 3 theory rows (DOM-1, SEC-1, MODEL-1r) are `AGDA-VERIFIED` and `PWG-3`.

- **Correspondence.** `AGDA-VERIFIED` means checked in Agda only. No row is `COQ-CHECKED`, `LEAN-CHECKED` or `RECONCILED`, because no Rocq or Lean statement of these results exists.
- **PWG-3** needs the Agda proof accepted under the policy's invocation, with the receipt recording the Agda version, standard-library pin, flags and import cone. The receipts record Agda 2.6.3, no standard library (`--no-libraries`; the cone is `Agda.Builtin.*` plus `SnifVerdict`), exit 0 under `--safe --without-K --cubical-compatible`, and no postulates.
- **PWG-2i / PWG-2ii** would need a reconciled Rocq or Lean leg. **PWG-1** would need per-commit receipts from a containerised checker. Neither exists yet.

## Reading a row honestly

- A *bounded* result says nothing beyond its bounds.
- A *conditional* result is exactly as strong as its hypothesis.
- TP-2's `beam_always_survives` says only `r.isOk = true ∨ r.isTrap = true` for a two-constructor type. Despite its name it says nothing about the BEAM. The ledger says so in the row.
- `verification/proofs/coq/TypeSafety.v` and `verification/proofs/tlaplus/StateMachine.tla` have no ledger rows and support no claim.
