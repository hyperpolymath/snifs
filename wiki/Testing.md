<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000035
parent: 0195b1a0-5e1f-8000-8000-000000000030
position: 4
kind: page
tags:
  - developers
  - testing
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Testing

All host tests are ExUnit tests in `demo/test/`. CI runs them on x86-64 and ARM (see [[CI-And-Gates]]).

## Running

```bash
just test-demo                 # builds every guest, then mix test
cd demo && mix test            # if the guests are already built
cd demo && mix test test/snif_pool_test.exs
```

## The suites

| File | Tests | What it checks |
|---|---|---|
| `snif_demo_test.exs` | 11 | Per-call path. fibonacci works; the BEAM survives each crash mode (oob, unreachable, panic, overflow, divide by zero); ReleaseFast negative controls: out-of-bounds silently reads the canary `0x0BADF00D`, while `unreachable` and `@panic` still trap; five traps in a row. |
| `snif_metamorphic_test.exs` | 9 | Laws instead of fixed answers: Fibonacci base cases, recurrence and monotonicity for n up to 40, i64 width; `checked_add` commutativity, identity, associativity, the overflow boundary, and an exact-or-error oracle over a boundary family. Deterministic inputs; no property-test library. Ledger row GAP-1b. |
| `snif_pool_test.exs` | 6 | Pool: same results as the loader; isolation; no shared state; whitelist; Store recycling past 256; concurrency. |
| `snif_buffer_abi_test.exs` | 22 | 11 cases × {ReleaseSafe, ReleaseFast}: honoured request, empty request, past-block, unaligned, freed, never-allocated, mismatched free, allocator refuses instead of overflowing, no overlap, reset, survival. |
| `snif_rust_guest_test.exs` | 4 | Rust guest buffer sum, empty buffer, `alloc_failed` verdict, pool survives allocation failure. |
| `snif_host_test.exs` | 2 | Host rejects WASI store creation; a core module cannot resolve WASI imports. |
| `burble_fft_test.exs` | 9 | Known vectors, complex round trip, minimum and maximum sizes, host input and pointer validation, guest traps, recovery and wrong-module rejection. |
| **Total** | **63** | |

## Writing a good SNIF test

- **Always check survival.** After provoking a trap, call `still_alive` and expect `{:ok, [42]}`.
- **Match on tags, not text.** `{:error, {:trap, _}}`, not the Wasmtime message.
- **Use negative controls.** If a test claims a check prevents something, show the unchecked build (ReleaseFast) or a planted fault does the wrong thing. The buffer tests run in both modes for this reason.
- **Prefer laws to examples** for numeric kernels: recurrences, identities, symmetry, monotonicity.
- **Keep inputs deterministic.** The suites avoid random generation, so a failure always reproduces.

## Beyond ExUnit

| Check | Command | Kind |
|---|---|---|
| Rust logic and ABI | `cargo kani -p snif-logic`, `cargo kani -p snif-abi` | bounded model checking |
| Gate crate | `cargo test -p snif-gates` | parity cases and planted-violation controls |
| Export conformance | `just abi-conformance` | compiled exports vs model |
| Proofs | `just proof-check-all` | typechecking |
| Zig region contract, exhaustive tests | `verification/cbmc-zig/exhaustive.sh` (needs `zig`, `node`) | exhaustive over a stated domain, host and wasm32 width, with mutants |
| Zig region contract, CBMC | `verification/cbmc-zig/run.sh` (needs `zig`, CBMC 6.11.0) | bounded model checking of the emitted C, with probes and mutants; not in CI |

Evidence rules: report counts against a total ("63 of 63 passed"), never percentages, and never say a check passed unless it ran. A run in a session without the toolchain is "not run", not "passed".
