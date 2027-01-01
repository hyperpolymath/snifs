<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000031
parent: 0195b1a0-5e1f-8000-8000-000000000030
position: 0
kind: page
tags:
  - developers
  - reference
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Repository map

```
snifs/
├── demo/                      Mix project: the host and the ExUnit suites
│   ├── lib/snif_demo/snif.ex      Snif behaviour + Snif.call/4
│   ├── lib/snif_demo/pool.ex      Snif.Pool
│   ├── lib/snif_demo/worker.ex    Snif.Worker
│   ├── lib/snif_demo/safe_nif.ex  Zig guest wrapper (pooled)
│   ├── lib/snif_demo/rust_guest.ex Rust guest wrapper, buffer ABI
│   ├── lib/snif_demo/loader.ex    old per-call path
│   ├── lib/snif_demo/burble_fft.ex FFT guest wrapper (per-call path)
│   ├── lib/snif_demo/application.ex starts the SafeNif pool
│   └── test/                  ExUnit guest and host tests
├── zig/src/
│   ├── safe_nif.zig           scalar kernels and the crash demos
│   ├── buffer_abi.zig         buffer ABI v1: allocator, block table, region check
│   └── burble_fft.zig         FFT guest
├── zig/buffer_abi_build.sh    builds buffer_abi in both modes
├── rust/                      Cargo workspace (canonical Rust guest)
│   └── crates/
│       ├── snif-logic/        #![forbid(unsafe_code)]: all arithmetic; Creusot, Verus, Kani
│       ├── snif-abi/          the only unsafe code: registry, regions, bump arithmetic; Kani
│       ├── demo-guest/        the cdylib: exports only, delegates to the other two
│       └── snif-gates/        CI gates: abi-conformance, assert-safer
├── rust-guest/                standalone one-crate experiment; not loaded by anything
├── priv/                      built Zig guests (safe_nif_ReleaseSafe.wasm, …)
├── verification/
│   ├── proofs/idris2/         Types.idr, ABI/{Pointers,Layout,Platform,Foreign,Compliance,BufferAbi,Region}.idr
│   ├── proofs/agda/           SnifVerdict.agda, SnifIsolation.agda, Properties.agda
│   ├── proofs/lean4/          ApiTypes.lean
│   ├── proofs/coq/            TypeSafety.v (template scaffold; no ledger row)
│   ├── proofs/tlaplus/        StateMachine.tla (no ledger row)
│   └── receipts/              checker outputs, one directory per run
├── benches/                   evaluation harness (snif_eval.sh)
├── docs/
│   ├── decisions/             ADRs (0005 Rust guest, 0006 host runtime)
│   ├── whitepapers/           academic and industry papers, build receipt
│   └── architecture/          threat-model template
├── PROOF-STATUS.adoc          the proof ledger
├── PROOF-NEEDS.adoc           proof work still wanted
├── CHANGELOG.adoc, CITATION.cff, .zenodo.json
├── Justfile                   all recipes
└── 0-AI-MANIFEST.a2ml         entry point for AI agents
```


## Receipt directories

| Directory | Contents |
|---|---|
| `2026-11-30/` (R) | Idris2, Lean, Agda, Kani, scan |
| `2026-11-30-rust-1/` (R1) | Creusot, Verus, Kani f32, controls |
| `2026-11-30-rust-2/` (R2) | Kani for `snif-abi` |
| `2026-12-01-a4/` | allocation-failure verdict on the host |
| `2026-12-01-abi-6/` (B) | Idris2 region proofs, the Zig probe |
| `2026-12-01-gates/` (G) | gate crate: Creusot, Verus, real run, mutants, controls |
| `2026-12-01-model-1r/` (M) | Agda allocation-failure model |
| `2026-12-01-zig-region/` | Zig region-check regression |
