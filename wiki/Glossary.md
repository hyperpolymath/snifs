<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000002
parent: 0195b1a0-5e1f-7000-8000-000000000001
position: 90
kind: page
tags:
  - reference
  - glossary
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Glossary

Terms are listed alphabetically. Each entry says where the term is used.

**ABI conformance gate.** The check that the hand-written Idris2 spec records agree with the exports of the compiled Zig guests. Run with `just abi-conformance`. It is implemented in the `snif-gates` crate. Ledger row ABI-C. See [[CI-And-Gates]].

**`alloc_failed`.** The error `{:error, {:alloc_failed, bytes}}`. It means the guest's `snif_alloc` returned 0 for a non-empty request, so no kernel ran. Proven to be its own outcome in the model (MODEL-1r). See [[Buffers-And-Arrays]].

**Block.** A live allocation in a guest's block table: a base address, a length, a live flag and a lent flag. The Zig buffer guest keeps up to 64 blocks. See [[Buffer-ABI]].

**Buffer ABI.** The calling convention for arrays: the host asks the guest for memory with `snif_alloc`, writes bytes, calls a kernel with `(ptr, len)`, reads results back and frees with `snif_dealloc`. See [[Buffer-ABI]].

**Census.** A count of ledger rows by status, always reported against the total (the denominator), never as a percentage. See [[Proof-Ledger]].

**Compile once, instantiate per call.** The pool's lifecycle. Compiling a module is expensive and happens once per worker. Instantiating is cheap and happens before every call, so every call starts from a clean guest.

**Cranelift.** Wasmtime's optimising compiler. The SNIF host enables only Cranelift; the Winch compiler is not built (ADR 0006).

**FaithfulRuntime.** The Agda record that states what the proofs assume about the runtime. It is a hypothesis in the theorem's type, not a postulate. Discharging it against Wasmtime is ledger row SEC-1-TCB, which is open. See [[Isolation-Model]].

**F32Codec.** The assumption that encoding an f32 to 4 bytes and decoding it gives the value back. ABI-6 is proven conditional on it. See [[ABI-Proofs]].

**Fuel.** Wasmtime's instruction budget. Each call gets `fuel_per_call()` units. When fuel runs out the guest traps and the host returns `{:error, {:fuel_exhausted, _}}`.

**Guest.** The WebAssembly module that does the work. Today there are Zig guests (`safe_nif`, `buffer_abi`, `burble_fft`) and one Rust guest (`demo-guest`).

**Host.** The BEAM side: `Snif`, `Snif.Pool`, `Snif.Worker`, and the Wasmex NIF that embeds Wasmtime.

**Lent.** A block is lent while a kernel holds a region over it. A lent block cannot be lent again or freed.

**Ledger.** `PROOF-STATUS.adoc`: one row per checked statement, with checker, status and receipt.

**PWG.** Proof Witness Grade, a grade for theory rows defined by the estate proof policy. All 3 theory rows are PWG-3. See [[Proof-Ledger]].

**Receipt.** The saved output of a checker run, stored under `verification/receipts/`. A row is only `proven` if it has one.

**Region.** A typed view of `n` f32 values at address `addr`, granted only over a live, unlocked block that contains all `4n` bytes, with `addr` 4-aligned. See [[ABI-Proofs]].

**ReleaseSafe.** The Zig build mode that keeps safety checks. SNIF guests must ship in ReleaseSafe. ReleaseFast is built only as a negative control in tests.

**SNIF.** Safer Native Implemented Function. A NIF-style interface whose native code runs in a WebAssembly sandbox.

**Store recycling.** A Wasmex Store never frees instances created in it. Each worker drops and rebuilds its Store after `max_instantiations` calls (default 256).

**TCB.** Trusted computing base: what the guarantees rely on without proof. See [[Trusted-Base-And-Open-Obligations]].

**Trap.** A WebAssembly fault (out-of-bounds access, `unreachable`, integer divide by zero, fuel exhaustion). Wasmtime stops the guest and reports it; the host returns `{:error, _}`.

**Wasmex.** The Elixir library that embeds Wasmtime. SNIFs use a fork, `hyperpolymath/wasmex@snif-wasmtime-patched`, built from source.

**Whitelist.** The list a guest module returns from `exports/0`. The pool refuses calls to any name not in it, with `{:error, {:no_such_export, name}}`.
