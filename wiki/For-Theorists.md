<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000040
parent: 0195b1a0-5e1f-8000-8000-000000000001
position: 4
kind: page
tags:
  - section
  - theorists
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For theorists

This section is for readers who want to know exactly what is proven about SNIFs, in which system, under which hypotheses, and what is still open. Every claim here names a row of the proof ledger, `PROOF-STATUS.adoc`.

Pages:

1. [[Proof-Ledger]]: the ledger's structure, status tokens, grades and census.
2. [[Isolation-Model]]: the Agda model of a SNIF call and the isolation theorem (SEC-1), verdicts (DOM-1) and allocation failure (MODEL-1r).
3. [[ABI-Proofs]]: Idris2 facts about the ABI, the byte-level region contract (ABI-6) and its refinement (ABI-6-REF).
4. [[Rust-Verification]]: Creusot, Verus and Kani results for the Rust guest and the gate crate.
5. [[Trusted-Base-And-Open-Obligations]]: what is assumed, and the four open rows.
6. [[Reproducing-Proofs]]: exact tool versions and commands.

## The shape of the argument

1. **Model level (Agda).** A SNIF call, over an abstract runtime that satisfies `FaithfulRuntime`, always ends in `ok` or `trap`, the host stays alive, and a trap carries no guest value. The runtime is a hypothesis in the theorem's type, not a postulate.
2. **Interface level (Idris2).** The guests' export signatures are specified, and a gate checks the compiled modules against the specification. Arrays obey a byte-level region contract.
3. **Kernel level (Rust).** The Rust guest's integer kernels are proven correct deductively; its float kernels are proven panic-free, and bit-exact IEEE results are model-checked on bounded inputs. Its unsafe memory code is model-checked on bounded configurations.
4. **The gap.** Nothing yet proves that Wasmtime satisfies `FaithfulRuntime` (SEC-1-TCB). Tests on two architectures support it; they do not prove it.

## Domains

The ledger tags each checker by domain. *Theory* rows (Agda) carry correspondence and proof-witness grades from the estate proof policy. *Engineering* rows (Idris2, Lean, Kani, Creusot, Verus) are proofs about the code or its specification and carry `n/a` in those columns.
