<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000026
parent: 0195b1a0-5e1f-7000-8000-000000000020
position: 5
kind: page
tags:
  - maintainers
  - runtime
  - howto
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Upgrading Wasmtime

The Wasmtime version is part of the security boundary, so an upgrade is a deliberate change with its own pull request. This is the procedure ADR 0006 implies.

## When to upgrade

- A RustSec or GitHub advisory affects the pinned version (`cargo audit` in the E2E job will fail).
- A Wasmtime feature you need appears in a newer release.
- Routine maintenance, with no advisory pressure.

## Steps

1. **Read the advisories.** Check the Wasmtime security advisories and RustSec for the target version. Note anything affecting Cranelift, aarch64 or the pooling allocator.
2. **Update the fork.** In `hyperpolymath/wasmex`, branch `snif-wasmtime-patched`, bump `wasmtime` in `native/wasmex/Cargo.toml`. Keep default features off and select Cranelift explicitly. Do not add WASI, HTTP or Winch crates. Update `native/wasmex/Cargo.lock`.
3. **Check the API.** Wasmtime changes its embedding API between major versions. Fix the Rust NIF code in the fork and run its own tests.
4. **Move the lock here.** In this repository, `cd demo && mix deps.update wasmex`, so `demo/mix.lock` records the new fork commit.
5. **Run the host audit locally**, as CI does:
   ```bash
   cd demo
   mix deps.get --check-locked
   host=deps/wasmex/native/wasmex
   cargo audit --file "$host/Cargo.lock"
   cargo tree --locked --manifest-path "$host/Cargo.toml" -e normal,build --prefix none \
     | grep -E '^(wasmtime-wasi[^ ]*|wasi-common|wasmtime-internal-winch|winch-codegen) v' \
     && echo "DISALLOWED DEPENDENCY" || echo "dependency tree ok"
   MIX_ENV=test mix deps.compile
   mix test --trace
   ```
6. **Update the documents** that name the version: ADR 0006 (or a new ADR that supersedes it), the README, both papers, and [[Host-Runtime]].
7. **Open a draft pull request.** CI must pass on both x86-64 and ARM.

## Things to watch

- **Fuel semantics.** Fuel cost per instruction can change between versions. Re-check that `fuel_per_call` budgets still fit the guests, and that runaway-guest tests still end in `{:fuel_exhausted, _}`, not `{:timeout, _}`.
- **Trap text.** Wasmtime trap messages change. Callers should match on tags, but `Snif.Worker` classifies fuel exhaustion by looking for "fuel" in the text. If that text changes, fuel exhaustion would be reported as a plain `{:trap, _}`.
- **Store limits.** Check the default instance limit stays above `max_instantiations`.
