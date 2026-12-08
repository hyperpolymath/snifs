<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000026
parent: 0195b1a0-5e1f-8000-8000-000000000020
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

## Worked example: 51.0.0 to 51.0.1 (2026-12-07)

Thirteen Wasmtime advisories and two `serde_json` advisories made `cargo audit` fail the E2E job. What it took, and what to repeat:

- **The pin is in the fork, not in this repository.** `demo/mix.lock` names a fork commit; the `wasmtime` version is in the fork's `native/wasmex/Cargo.toml` (`=51.0.0`, exact). So a bump is a fork pull request (`wasmtime =51.0.1`, `cargo update -p wasmtime --precise 51.0.1`, then the other advisory crates), then a pull request here that re-pins `demo/mix.lock` and updates the documents. Merge the fork first; pin the merge commit on the target branch, not the pull-request branch commit (check the two trees are equal).
- **Run the audit before and after** on the fork's `Cargo.lock` (same `cargo-audit` version as CI) and keep both outputs: 15 vulnerabilities and one yanked crate before, none after.
- **List advisory IDs one by one**, never as a range: a range silently includes advisories that do not apply.
- **Check where a document cites a test receipt next to the version.** A receipt taken with the old pin is not evidence about the new one; say so.
- **A first CI failure may be infrastructure.** The x86-64 job failed once at the `just` install step (HTTP 403), before reaching the pin; one re-run passed. Look at the failing step before acting on the code.
- **Not checked then:** the source difference between the two Wasmtime versions. Read the release notes; ADR 0006 pins the version on purpose.

See the 2026-12-07 amendment in ADR 0006 and `docs/handover/2026-12-08.adoc`.
