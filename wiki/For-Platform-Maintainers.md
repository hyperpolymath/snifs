<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000020
parent: 0195b1a0-5e1f-8000-8000-000000000001
position: 2
kind: page
tags:
  - section
  - maintainers
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For platform maintainers

This section is for people who run, build, release and secure SNIFs: the host runtime, the pool, CI and the release process.

Pages:

1. [[Host-Runtime]]: the pinned Wasmex fork and Wasmtime configuration.
2. [[Pool-Operations]]: sizing, fuel, memory, Store recycling and failure handling.
3. [[Building-And-Release]]: building from source, the pre-release gate and cutting a release.
4. [[CI-And-Gates]]: every workflow and what it proves or tests.
5. [[Security-And-Advisories]]: the threat picture, advisories and reporting.
6. [[Upgrading-Wasmtime]]: how to move the pin safely.

## Operating principles

- **The sandbox is only as strong as the runtime.** Wasmtime is pinned and audited; never let a dependency update pull in an unaudited runtime.
- **Ship ReleaseSafe guests only.** ReleaseFast exists in this repository only as a negative control.
- **Gates run for real.** Proof recipes fail when a checker is missing; they never skip.
- **Report counts against a total.** For proofs and tests, state *n of N*, never a percentage, and never claim a check passed unless it ran.
