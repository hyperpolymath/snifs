<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000021
parent: 0195b1a0-5e1f-8000-8000-000000000020
position: 0
kind: page
tags:
  - maintainers
  - runtime
  - security
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Host runtime

The host is the BEAM side of a SNIF: the Elixir modules `Snif`, `Snif.Pool` and `Snif.Worker`, plus the Wasmex NIF that embeds Wasmtime. This page covers the runtime half. Decision record: `docs/decisions/0006-snif-host-runtime-patched-wasmtime.adoc` (ADR 0006).

## Why the project owns its runtime

A SNIF is worth having only if the sandbox holds. The sandbox is only as strong as the Wasmtime it runs in. When ADR 0006 was written (2026-06-25), stock Wasmex 0.14.0 bundled Wasmtime 39.0.1, which was inside the vulnerable range of two critical aarch64 sandbox-escape advisories:

- **GHSA-xx5w-cvp6-jv83**: Winch backend on aarch64, sandbox-escaping memory access.
- **GHSA-jhxm-h53p-jm7w**: miscompiled guest heap access on aarch64 Cranelift.

Upstream Wasmex had no release with a patched Wasmtime, and it shipped a precompiled NIF, so the vulnerable runtime was baked into a downloaded binary. Upgrading Wasmex was not a fix.

## The configuration

| Property | Setting | Where it is enforced |
|---|---|---|
| Wasmtime version | 51.0.1 | the fork's `Cargo.toml` and `Cargo.lock` |
| Wasmex source | `hyperpolymath/wasmex`, branch `snif-wasmtime-patched` | `demo/mix.exs`; exact commit in `demo/mix.lock` |
| Build | from source (`force_build: true`); no precompiled NIF | `demo/mix.exs` |
| Compiler | Cranelift only; Wasmtime default features off; no Winch | the fork; checked in CI |
| System interface | no WASI, no HTTP crates, no WASI linker bindings | the fork; checked in CI and by tests |
| Fuel | `consume_fuel: true` on every engine | `Snif.Worker` |
| Memory | Store memory cap from the guest's `memory_limit_bytes/0` | `Snif.Worker` |

At the time of writing, `demo/mix.lock` pins the fork at commit `48fdd078170464a417cedb3746b613593d515df0`.

## How CI checks it

The E2E workflow (`.github/workflows/e2e.yml`, step "Build, audit and test the pinned SNIF host") runs, on both `ubuntu-24.04` and `ubuntu-24.04-arm`:

1. `mix deps.get --check-locked`: the fork must match the lock.
2. `cargo audit` on the fork's `native/wasmex/Cargo.lock`: no RustSec advisory may apply.
3. `cargo tree` on the host: Cranelift must be present, and the build fails if `wasmtime-wasi*`, `wasi-common`, `wasmtime-internal-winch` or `winch-codegen` appear.
4. Builds the NIF, then `git diff --exit-code` on the lockfile: the build must not change the audited lock.
5. `mix test --trace`: the full demo, metamorphic, pool, buffer, Rust-guest and host suites.

Two tests in `demo/test/snif_host_test.exs` check the no-WASI property directly: "the host rejects WASI store creation" and "a core module cannot resolve WASI imports".

## Consequences

- You need a Rust toolchain and a native linker to build the host. There is no precompiled fast path.
- The fork tracks upstream Wasmex except for the Wasmtime bump and the feature cuts.
- Moving the pin is a deliberate act; see [[Upgrading-Wasmtime]].
