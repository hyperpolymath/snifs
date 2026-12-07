<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000024
parent: 0195b1a0-5e1f-7000-8000-000000000020
position: 3
kind: page
tags:
  - maintainers
  - ci
  - gates
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# CI and gates

Workflows live in `.github/workflows/`. Actions are pinned by commit SHA. This page lists what each SNIF-specific workflow does, then the estate-wide ones.

## SNIF workflows

### E2E + Aspect + Bench (`e2e.yml`)

Runs on pushes and pull requests that touch the guests or the host, and on demand. Matrix: `ubuntu-24.04` and `ubuntu-24.04-arm`.

1. Install Zig 0.15.1 and `just`.
2. Build both Zig guests in both modes, then check the outputs exist.
3. Build the Rust guest.
4. Install Erlang/Elixir.
5. Build, audit and test the pinned host: lock check, `cargo audit`, dependency-tree check (Cranelift present; no WASI or Winch), NIF build, lockfile unchanged, `mix test --trace`. See [[Host-Runtime]].

This is where the 58 ExUnit tests run.

### Proof Gate (`proofs.yml`)

- **`proofs` job** (`ubuntu-26.04`): installs Agda, Chez Scheme, `elan` with Lean `v4.24.0`, and builds Idris2 from a pinned commit (`15a3e4e7…`). Then it typechecks every proof and scans for unsound constructs (`believe_me`, `assert_total`, `postulate`, `sorry`, `Admitted`, `unsafeCoerce`, `Obj.magic`). Comments are stripped first, so a comment saying "no postulates" does not trip the scan.
- **`abi-conformance` job**: tests the gate crate (parity cases and planted-violation controls), builds the guests, and checks the compiled exports against the Idris2 model.

### Rust SNIF guest verify (`rust-guest-verify.yml`)

Runs on changes under `rust/`. Fail-closed.

1. Rust toolchain and the `wasm32-unknown-unknown` target.
2. Build the guest with the release profile (the ReleaseSafe equivalent).
3. Validate the wasm and assert it has **zero imports**: a self-contained sandbox.
4. Clippy, pedantic, warnings as errors.
5. Supply chain: `cargo-deny`, which bans the rustler stack. A Rust NIF via rustler is native and unsandboxed, which defeats the point (ADR 0005).
6. Kani: `cargo kani -p snif-logic` and `cargo kani -p snif-abi`.

Creusot and Verus do not run in CI. Their results come from local runs, with receipts committed under `verification/receipts/`. See [[Reproducing-Proofs]].

### Release (`release.yml`)

Runs when a `v*` tag is pushed. Creates the GitHub release with the academic PDF. See [[Building-And-Release]].

## The gate crate

`rust/crates/snif-gates` holds two binaries:

- **`abi-conformance`**: validates each compiled module, reads its exports with `wasmparser`, and checks them against the model. Passes only if model names are unique, export names are unique, every spec has an export with the same name, parameter types and result types, and every export is in the model. Ledger row ABI-C (tested-only, 15 specs pass and a planted drift fails); the comparator itself is proven in Creusot (GATE-1a) and Verus (GATE-1b).
- **`assert-safer`**: checks the evaluation output from `just eval`.

## Estate-wide workflows

| Workflow | Purpose |
|---|---|
| `governance.yml` | estate governance checks, including no new A2ML files |
| `static-analysis-gate.yml` | static analysis |
| `codeql.yml` | CodeQL security analysis |
| `secret-scanner.yml` | secret scanning (gitleaks) |
| `scorecard.yml`, `openssf-compliance.yml` | OpenSSF Scorecard and compliance |
| `hypatia-scan.yml` | Hypatia security scan |
| `dogfood-gate.yml` | checks estate artefacts such as the root `Containerfile` |
| `mirror.yml`, `instant-sync.yml` | mirroring to other forges |
| `pages.yml` | GitHub Pages site |
| `labels.yml`, `label-triage.yml`, `rhodibot.yml`, `push-email-notify.yml`, `boj-build.yml` | housekeeping and estate automation |

## Rules for working with CI

- Re-run a failed job at most once. If it fails again, investigate.
- Never skip, disable or quarantine a test to get green.
- Agents never post commit statuses and never edit or bypass rulesets.
- Report results as counts against a total, and say plainly when something did not run.
