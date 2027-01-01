<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000043
parent: 0195b1a0-5e1f-8000-8000-000000000040
position: 2
kind: page
tags:
  - theorists
  - idris2
  - abi
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# ABI proofs (Idris2 and Lean)

Files include `verification/proofs/idris2/Types.idr`, the modules under `verification/proofs/idris2/ABI/` and `verification/proofs/lean4/ApiTypes.lean`. Idris2 is the policy home for ABI facts.

## Signature facts (ABI-1 to ABI-5, ABI-7a, TP-1)

- **ABI-1** (`Pointers.idr`): address facts, for example `checkAddrOutOfBounds : checkAddr n n = Nothing`, `safePtrNeverNull : So (sp.ptr /= 0)`, `regionLengthBounded : LTE r.length memSize`.
- **ABI-2** (`Layout.idr`): every `WasmValType` has size 4 or 8, is naturally aligned, and has size at least 4; padding and field-alignment facts.
- **ABI-3** (`Platform.idr`): `zigUsizeIs4OnWasm`, `sizeTEqPtrSize`, and `WasmMaxPages * WasmPageSize = 4294967296`.
- **ABI-4** (`Foreign.idr`): the 8 hand-written `safe_nif` records, for example `MkWasmFuncSpec "fibonacci" [I32] I64`, have the stated types and arities, and there are 8.
- **ABI-5** (`Compliance.idr`): each record is `ScalarABICompliant`.
- **ABI-7a** (`BufferAbi.idr`): the 7 `buffer_abi` records, for example `MkWasmSig "snif_alloc" [I32] [I32]`, have the stated types (3 return nothing), and there are 7.
- **TP-1** (`Types.idr`): well-formedness of `WasmTrapKind`, `SNIFCallResult` and `CompilationMode`.

These are facts about the *records*. **ABI-C** compares linked guests with 21 Zig and 13 Rust records. The gate tests swap the Rust binaries and substitute the scalar guest for the FFT guest to check that mismatches fail.

**TP-2** (Lean, 17 theorems) covers functor and monad laws for `SNIFResult`, that ReleaseSafe and Debug are safe modes and ReleaseFast and ReleaseSmall are not, value sizes, and the export count. 14 theorems use `propext`; 3 use no axioms.

## ABI-6: the region contract

`ABI/Region.idr` states, at the level of bytes, when a kernel may touch memory. This was the owner's chosen formulation (option C).

### Objects

- `Mem` is byte-addressed memory with `writeByte`, `writeBytes`, `readBytes`.
- A `Block` has a base and a length. `Inside b s e` says `[s, e)` lies in `b`.
- `region : (tbl, locks : List Block) -> (addr, count : Nat) -> Maybe (Region tbl locks)`. A `Region` exists only over a block in the table that is not in `locks` (not lent), that contains the whole range `[addr, addr + 4·count)`, with `addr` 4-aligned.
- `WellFormed ms tbl`: every block lies below memory size `ms`.

### Theorems

| Name | Statement |
|---|---|
| `regionInBounds` | under `WellFormed ms tbl`, every byte a region touches is inside its block and inside memory |
| `regionRoundTrip` | reading a region after writing values to it gives the values back |
| `regionFrame` | writing a region changes no byte outside its block |
| `refuseUnaligned` | no region for an unaligned address |
| `refuseOutside` | no region for a range no block contains |
| `noRegionAfterFree` | no region over a freed block |
| `noRegionOverLocked` | no region over a lent block |

The refusals are about *making* a region. In the guests a refused region is a trap; a refused allocation is a value (0).

### Hypotheses

- **`F32Codec`** is a record hypothesis: encoding an f32 to 4 bytes and decoding gives it back. ABI-6 is `proven (conditional on F32Codec)`. It is trusted, like `FaithfulRuntime`, not postulated.
- **`Disjoint`** (`BlocksDisjoint`) is an *allocator obligation* (owner ruling 2026-12-01): live blocks do not overlap. The theorems that need it take it as an argument; the allocators must establish it. For Rust, RUST-2 checks it on bounded configurations; for Zig, tests check it ("a later allocation never overlaps a live block").

### Connection to the code

`zig/src/buffer_abi.zig`'s `lend` function and Rust's `snif_abi::f32_region` implement `region`. The correspondence is by construction and by test, not by proof.

## ABI-6-REF: refinement (open, half done)

The estate is drafting an abstract guest-region rule (standards#1733, `docs/proposals/guest-region/GuestRegion.agda`). Done: `regionRefinesValid` proves every `Region` satisfies the abstract `valid tbl ⟨addr, 4n⟩`, against a transcribed copy of `inside` and `valid`. The transcription was checked **by inspection** against `GuestRegion.agda` at `d9716281`, not mechanically, so the correspondence is BRIDGE-PENDING. `Disjoint` and the cross-block frame match the draft's `WellFormed` and `frame-blocks` in intent, also by inspection. Open: read/write agreement. Re-check if #1733 changes those lines.

## ABI-7b signature proofs

`RustDemo.idr` and `RustStandalone.idr` relate the 13 Rust signatures to the Zig records. `BurbleFFT.idr` models six FFT guest functions. The checks and three deliberately mismatched controls are recorded in `verification/receipts/2027-01-01-abi-7b/`.

The FFT guest owns a 32 KiB scratch buffer. `fft_buffer_ptr()` returns its byte address. The host writes pairs of little-endian f32 values (real then imaginary) and calls `fft(ptr, n)` or `ifft(ptr, n)` in place. The count is in complex samples and must be a power of two from 1 to 4096. The host reads back exactly `8 * n` bytes before discarding the instance. Each transform gets a fresh instance.

The Idris2 records describe the wasm32 function types. Buffer ownership, address checks, encoding, numerical accuracy and implementation correspondence remain separate obligations.
