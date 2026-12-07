<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000046
parent: 0195b1a0-5e1f-7000-8000-000000000040
position: 5
kind: page
tags:
  - theorists
  - reproduce
  - howto
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Reproducing the proofs

Each receipt directory under `verification/receipts/` has a `README.adoc` with the base commit, tool versions and invocation. The commands below are the ones the receipts record.

## Agda (DOM-1, SEC-1, MODEL-1r)

Agda 2.6.3, no standard library.

```bash
just proof-check-agda-snif
# or directly:
agda -i verification/proofs/agda --safe --without-K --no-libraries verification/proofs/agda/SnifVerdict.agda
agda -i verification/proofs/agda --safe --without-K --no-libraries verification/proofs/agda/SnifIsolation.agda
```

The PWG-3 receipts also record `--cubical-compatible`.

## Idris2 (ABI-1 to ABI-7a, TP-1, ABI-6)

Idris2 0.8.0. CI builds it from commit `15a3e4e70843f7a34100f6470c04b791330788df` with Chez Scheme.

```bash
just proof-check-idris2
# or one file, from a clean build directory:
idris2 --check --source-dir verification/proofs/idris2 verification/proofs/idris2/ABI/Region.idr
```

## Lean 4 (TP-2)

Lean `v4.24.0` via `elan`.

```bash
just proof-check-lean4
```

## Unsound-construct scan

```bash
just proof-scan-dangerous
```

## Kani (KANI-1 to KANI-4, RUST-2)

Kani 0.68.0 with CBMC 6.11.0.

```bash
cargo install --locked kani-verifier && cargo kani setup
cd rust
cargo kani -p snif-logic
cargo kani -p snif-abi
```

## Creusot (RUST-1a, GATE-1a)

`cargo-creusot` 0.15.0 built from source (tag `v0.15.0`), Rust nightly-2026-08-03, Why3 1.8.2 with `why3find`, and the solvers Alt-Ergo 2.6.4, Z3 4.16.0, CVC4 1.8 and CVC5 1.1.2.

```bash
(cd rust/verify/creusot && cargo creusot)          # snif-logic
(cd rust/verify/creusot-gates && cargo creusot)    # gate comparator
```

`rust/verify/creusot/src/lib.rs` includes `rust/crates/snif-logic/src/lib.rs` verbatim via `#[path]`, so the proved file is the shipped file.

## Verus (RUST-1b, GATE-1b)

Verus `release/rolling/0.2026.11.05.387adf6` built from source, with Z3 4.16.0 built from tag `z3-4.16.0` (the version that Verus release requires).

```bash
cd rust
verus --crate-type=lib crates/snif-logic/src/lib.rs     # 9 verified, 0 errors
verus --crate-type=lib crates/snif-gates/src/compare.rs # 16 verified, 0 errors
```

## ABI conformance (ABI-C)

```bash
just abi-conformance
```

## All of the typecheckable proofs at once

```bash
just proof-check-all     # Idris2 + Lean 4 + Agda + scan
```

## Making a new receipt

1. Record the base commit, every tool version and the exact invocation.
2. Save the checker's full output.
3. Add a negative control: a planted error the checker must reject.
4. Update the ledger row and the census, counting rows against the total.
5. Never record a check as passed unless it ran in that session.
