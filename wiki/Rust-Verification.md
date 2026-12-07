<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000044
parent: 0195b1a0-5e1f-8000-8000-000000000040
position: 3
kind: page
tags:
  - theorists
  - rust
  - creusot
  - verus
  - kani
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Rust verification

Three verifiers check the Rust code, each for what it does best. The specifications live in the shipped source, gated by `cfg`, so the file the verifiers prove is the file that is built.

| Tool | Kind | Version | Covers |
|---|---|---|---|
| Creusot | deductive (Why3: Alt-Ergo, Z3, CVC4, CVC5) | 0.15.0 / Why3 1.8.2 | RUST-1a, GATE-1a |
| Verus | deductive (Z3) | 0.2026.11.05 / Z3 4.16.0 | RUST-1b, GATE-1b |
| Kani | bounded model checking (CBMC) | 0.68.0 / CBMC 6.11.0 | KANI-1 to KANI-4, RUST-2 |

## `snif-logic` (safe Rust)

### Integers: proven correct for all inputs

- `fib(index: i32) -> Option<i64>` is `Some(0)` for `index <= 0`, otherwise `Some` of the `index`-th Fibonacci number, or `None` exactly when that exceeds `i64::MAX`. The specification `spec_fib` is a mathematical (unbounded) function; the loop carries invariants `previous = spec_fib(i - 1)` and `current = spec_fib(i)` and a decreasing variant. Lemmas `lemma_fib_nonneg` and `lemma_fib_mono` support the overflow argument.
- `checked_add(a, b)` is `Some(a + b)` exactly when the mathematical sum fits in `i32`, else `None`.

Both proven in Creusot (RUST-1a) and in Verus (RUST-1b): two independent deductive tools agreeing on the same statements. Kani separately proves the `checked_add` statement exhaustively over `i32` (KANI-1).

### Floats: what can and cannot be said

Deductive tools have weak support for IEEE floats, so the float results are split:

| Claim | Tool | Row | Strength |
|---|---|---|---|
| `sum_f32` and `scale_f32` cannot panic; `scale_f32` keeps the length | Creusot | RUST-1a | all inputs. Pearlite has no f32 operators, so no f32 value is stated |
| `sum_f32` is a left-to-right chain of f32 additions from `0.0`; each `scale_f32` element is one f32 multiplication by `k` | Verus | RUST-1b | all inputs, but through vstd's *uninterpreted* `add_ensures` / `mul_ensures` relations: the structure is proved, the arithmetic is not interpreted |
| `sum_f32` of the empty slice is `0.0` | Kani | KANI-2 | exact |
| `sum_f32` is bit-equal to the IEEE left fold from `0.0` | Kani | KANI-3 | bounded: lengths 0 to 3, finite values |
| each `scale_f32` element is bit-equal to the IEEE product; others unchanged | Kani | KANI-4 | bounded: lengths 0 to 3, finite inputs and `k` |

The honest summary: integer kernels are proven correct; float kernels are proven panic-free and structurally right, and bit-exact on small inputs only.

## `snif-abi` (unsafe Rust): RUST-2

Five Kani harnesses over the typed region design:

| Harness | Property |
|---|---|
| `region_accesses_stay_inside_a_live_block` | every region access is inside one live block |
| `region_is_exclusive_and_pins_the_block` | a region is exclusive and its block cannot be freed meanwhile |
| `freed_or_mismatched_blocks` | no region over a freed block; a mismatched free is ignored |
| `alloc_alignment_and_capacity` | blocks are 8-aligned and disjoint; a full table refuses another |
| `bump_steps_are_aligned_bounded_and_disjoint` | the bump arithmetic is aligned, bounded and never overlaps |

Bounds: `Registry<2>` (production uses 64), blocks of at most 16 bytes, regions of at most 4 values, on a 64-bit host build. Proven within those bounds; open beyond them and for the wasm32 build (RUST-2r).

## The gate comparator: GATE-1a and GATE-1b

`conforms(m, x)` in `rust/crates/snif-gates/src/compare.rs` returns true exactly when model names and export names are each unique, every spec has a decoded export with equal name, parameter types and result types, and every export name is in the model. Proven in both Creusot (via `rust/verify/creusot-gates`) and Verus (16 verified, 0 errors). The receipts also record negative controls and a mutation run (`G/mutants.txt`).

## Why three tools

- Two deductive tools on the same statement guard against a bug in either tool's encoding.
- Kani reaches IEEE bit-level behaviour and unsafe pointer code that the deductive tools handle poorly, at the price of bounds.
- Each receipt records negative controls: a deliberately wrong specification or planted bug, to show the tool can fail.
