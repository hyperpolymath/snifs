<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000025
parent: 0195b1a0-5e1f-8000-8000-000000000020
position: 4
kind: page
tags:
  - maintainers
  - security
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Security and advisories

## What SNIFs protect

The asset is the BEAM node: its memory, its schedulers and every process on it. The threat is native code that faults or misbehaves, by bug or by malice. A SNIF guest is treated as untrusted code.

## Layers of defence

| Layer | Defends against | Evidence |
|---|---|---|
| WebAssembly memory confinement | guest reading or writing BEAM memory | Wasmtime (trusted); isolation proven in a model (SEC-1) assuming a faithful runtime |
| Traps turned into errors | faults killing the caller | tests on both architectures; SEC-1 in the model |
| No WASI, zero imports | guest reaching files, network, clocks, randomness | host built without WASI (CI dependency check, 2 host tests); Rust guest checked for zero imports in CI |
| Export whitelist | calling unintended exports | `{:no_such_export, _}`; pool test |
| Fresh instance per call | data leaking between calls | pool test "no-shared-state" |
| Fuel and wall-clock timeout | runaway guests, denial of service | tests; fuel set per call |
| Store memory cap | memory exhaustion | `memory_limit_bytes/0` |
| Guest region checks | wrong answers from bad array ranges | ABI-6 (Idris2), RUST-2 (Kani), Zig regression tests |
| Pinned, audited Wasmtime | known sandbox escapes | `cargo audit` and dependency-tree check in CI (ADR 0006) |

## Advisories already handled

- **GHSA-xx5w-cvp6-jv83** (Winch, aarch64, sandbox escape). Winch is not built.
- **GHSA-jhxm-h53p-jm7w** (Cranelift aarch64 heap access miscompile, sandbox escape). Fixed in Wasmtime 42.0.2; the host now pins 51.0.2.
- **RUSTSEC-2026-0633, -0634, -0636, -0637, -0638, -0639, -0640, -0641, -0642, -0643, -0645, -0646 and -0648** (13 Wasmtime advisories, one high at 7.5, published 2026-12-04) and **RUSTSEC-2026-0649, -0650** (`serde_json`). All fixed by Wasmtime 51.0.1 and `serde_json` 1.0.157; the `cargo audit` gate caught them. See the 2026-12-07 amendment to ADR 0006.
- [RUSTSEC-2026-0691](https://rustsec.org/advisories/RUSTSEC-2026-0691.html), [RUSTSEC-2026-0692](https://rustsec.org/advisories/RUSTSEC-2026-0692.html) and [RUSTSEC-2026-0693](https://rustsec.org/advisories/RUSTSEC-2026-0693.html) affect the previously locked version 51.0.1. Wasmtime 51.0.2 covers all three. The version audit is independent of whether each affected feature is enabled.

## What is trusted, not proven

- That Wasmtime implements WebAssembly faithfully. This is the `FaithfulRuntime` hypothesis; discharging it is ledger row SEC-1-TCB (open). Even a WasmCert proof would leave a gap between the specification and Wasmtime's compiled code.
- The Wasmex NIF itself: it is ordinary native code in the BEAM.
- The Rust and Zig compilers that produce the guests.
- That f32 values round-trip through their 4-byte encoding (`F32Codec`).

More in [[Trusted-Base-And-Open-Obligations]].

## Threat-model document

`docs/architecture/THREAT-MODEL.adoc` is still the unfilled estate STRIDE template. Until it is filled in, the sources for the SNIF threat model are ADR 0006, the honesty section of the README, this page and the papers. Filling it in is tracked on [[Status-And-Open-Items]].

## Reporting a vulnerability

Follow `SECURITY.md` in the repository: report privately to the contact listed there, not in a public issue. The policy promises an initial assessment within 7 days and a fix or mitigation within 90 days.

## Handling security findings

- Security findings from scanners and reviewers stay open for the owner to decide. Do not dismiss them.
- Never weaken a gate, ruleset or workflow permission to get a change through.
- Dependencies are pinned by hash; `just deps-audit` and `just sbom` run before each release.
