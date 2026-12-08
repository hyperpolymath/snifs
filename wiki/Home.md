<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000001
parent: null
position: 0
kind: page
tags:
  - index
  - overview
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# SNIFs: Safer Native Implemented Functions

SNIFs give the BEAM (Erlang and Elixir) a way to call native code without risking the node. A SNIF keeps the calling style of a NIF: you call a function and get a result. The native code is compiled to WebAssembly and runs under Wasmtime inside the node. A fault in that code comes back as `{:error, reason}`. The caller keeps running, and so does the node.

This wiki explains SNIFs for four audiences. Pick the section that matches what you are doing.

| Section | Read it if you want to… |
|---|---|
| [[For-Users]] | call a SNIF from Elixir, understand what you get back, and know what SNIFs cannot do |
| [[For-Platform-Maintainers]] | run, build, release and secure the host runtime, the pool and CI |
| [[For-Developers]] | write a new guest in Zig or Rust, change the host, or add tests and gates |
| [[For-Theorists]] | read what is proven, under which assumptions, with which checker, and what is still open |

Two pages serve every section:

- [[Glossary]]: the terms used across the wiki, defined once.
- [[Status-And-Open-Items]]: the release, the proof census and the known gaps, with dates.

## The idea in one diagram

```
 BEAM process ──Snif.call/4──▶ Snif.Pool ──▶ Snif.Worker
                                               │  compiled once: Wasmex.Module
                                               │  per call: fresh Instance + fuel + timeout
                                               ▼
                                     Wasmtime 51.0.1 (Cranelift, no WASI)
                                               │
                                     guest .wasm (Zig or Rust, ReleaseSafe)
                                               │
                 ◀── {:ok, values} | {:error, {:trap | :fuel_exhausted | :timeout | …, _}}
```

A normal NIF runs native code in the VM's own address space, so an out-of-bounds read, a panic or an overflow can kill the whole VM, and supervisors never get to act. In a SNIF, WebAssembly confines the guest to its own linear memory and turns faults into *traps*, which the host catches and returns as data.

## What kind of claim each fact is

The project separates three kinds of claim and the wiki keeps them apart:

- **Proven**: checked by a proof tool, with the tool's output kept as a receipt. See [[Proof-Ledger]].
- **Tested**: shown by tests that run in CI. See [[Testing]].
- **Trusted**: assumed, not proven. The biggest one is that Wasmtime implements WebAssembly faithfully. See [[Trusted-Base-And-Open-Obligations]].

If a page says something is proven, it names the ledger row.

## Where things live

- Repository: <https://github.com/hyperpolymath/snifs>
- Proof ledger: `PROOF-STATUS.adoc` in the repository root.
- Papers: `docs/whitepapers/academic/snif.tex` (academic) and `docs/whitepapers/industry/snif-industry.tex` (industry). The academic paper is on Zenodo, DOI 10.5281/zenodo.19680824.
- Decisions: `docs/decisions/` (ADR 0005 for the Rust guest, ADR 0006 for the host runtime).

## About this wiki

This wiki is a BerryWiki notebook. Each page starts with a hidden metadata block (id, parent, position, tags). The parent links form the tree shown in the sidebar. Licence for the prose: CC-BY-SA-4.0. Code in the repository is MPL-2.0.
