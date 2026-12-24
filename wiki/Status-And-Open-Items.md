<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000003
parent: 0195b1a0-5e1f-8000-8000-000000000001
position: 91
kind: page
tags:
  - reference
  - status
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Status and open items

Last updated: 2026-12-24. This page records facts with dates. When it disagrees with `PROOF-STATUS.adoc` or `CHANGELOG.adoc` on `main`, those files win.

## Release

- Tagged releases: `v1.0.0`, `v1.0.1`.
- Release 1.1.0: dated 2026-12-07 in `CHANGELOG.adoc`, `CITATION.cff` and `.zenodo.json` (#145, merged). **Not yet tagged.** Tags here are admin-only and must be signed (`Immutable-Tags` ruleset), so the owner pushes `v1.1.0`; that runs `.github/workflows/release.yml`. The commit the date describes, `578f1d7`, still pins Wasmtime 51.0.0; `main` pins 51.0.1. The owner decided on 2026-12-24 to tag `578f1d7` and follow it with `v1.1.1` on `1db33e0` (dated 2026-12-24, #158 and #159, also not yet tagged), because the 51.0.0 host has known advisories: see `docs/handover/2026-12-24.adoc`.
- Both papers were updated for 1.1.0 and have no pending markers.

## Proof census

Denominator: the 27 rows of `PROOF-STATUS.adoc` on `main`.

| Status | Rows |
|---|---|
| `proven` | 21 |
| `proven-with-postulates` | 0 |
| `tested-only` | 2 |
| `argued` | 0 |
| `open` | 4 |
| **Total** | **27** |

Of the 21 proven rows, 3 are bounded model checks (KANI-3, KANI-4, RUST-2) and 2 are conditional on stated assumptions (SEC-1 and MODEL-1r on `FaithfulRuntime`; ABI-6 on `F32Codec`). The 3 theory rows (DOM-1, SEC-1, MODEL-1r) are `AGDA-VERIFIED` and `PWG-3`.

The open rows:

| Row | What is missing |
|---|---|
| SEC-1-TCB | A proof that Wasmtime satisfies `FaithfulRuntime`. Not critical for v1 by owner ruling (2026-12-01); planned against WasmCert-Coq in v2. |
| ABI-6-REF | Half done. `regionRefinesValid` is proved against a transcribed copy of the estate's abstract region rule; the transcription is checked by inspection only, and read/write agreement is still open. |
| ABI-7b | Idris2 spec records for `burble_fft` (5 exports) and both Rust guests. |
| RUST-2r | The `unsafe impl GlobalAlloc` bump allocator itself, and any model check of the wasm32 build. |

Details: [[Proof-Ledger]] and [[Trusted-Base-And-Open-Obligations]].

## Tests

58 ExUnit tests on `main`, run by the E2E workflow on x86-64 and ARM. See [[Testing]].

## Open owner decisions (2026-12-08)

From the Zig/CBMC experiment and the Wasmtime 51.0.1 bump. Evidence and detail: `docs/handover/2026-12-08.adoc`.

- Read the Wasmtime 51.0.1 release notes (ADR 0006 pins the version on purpose).
- Map the bounded, tested Zig result to a PROOF-POLICY section 5 token. No ledger row moved to `proven`.
- Decide whether `verification/cbmc-zig/exhaustive.sh` goes into CI. `run.sh` (CBMC) stays out until CBMC has an upstream-verified digest.
- Not done: CBMC harnesses for `snif_dealloc`, `scale_f32` and cross-block disjointness; the wasm32 CBMC mode has never been run.
- `.zenodo.json` and the papers now say Wasmtime 51.0.1; revert them if a released version should keep saying 51.0.0.

## Known documentation gaps

Found while writing this wiki. They are listed so they can be fixed in the repository; none of them changes a proof or a test.

- `docs/architecture/THREAT-MODEL.adoc` is an unfilled estate template (placeholders such as `{{PROJECT_NAME}}`). The real threat discussion is in ADR 0006, the README's honesty section and the papers. See [[Security-And-Advisories]].
- `QUICKSTART-DEV.adoc` says `just abi-conformance` needs Julia. The recipe now runs the Rust gate crate (`cargo run -p snif-gates --bin abi-conformance`); Julia is no longer needed for it.
- `QUICKSTART-MAINTAINER.adoc` says `just changelog` writes `CHANGELOG.md`; the changelog is `CHANGELOG.adoc`. `just release-tag` also stages `CHANGELOG.md`.
- The `SnifDemo.RustGuest` module doc says the Zig `checked_add` wraps on overflow. The Zig guest now traps on overflow (`@addWithOverflow` then `unreachable`).
- `Snif`'s module doc says isolation is "tested by 11 ExUnit cases"; the suite now has 58 tests.
- The README says "10 proofs" and links `CHANGELOG.md`.
