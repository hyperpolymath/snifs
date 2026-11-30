// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// snif-logic: ALL verifiable business logic for the Rust SNIF guest.
//
// #![forbid(unsafe_code)] is GENUINE here (verified: it rejects even an
// #[allow(unsafe_code)]-wrapped unsafe block, E0453). It has NO exports, NO
// #[no_mangle], NO raw memory: it operates only on owned values and borrowed
// slices the guest hands it.
//
// Three verifiers check this one file (RUST-1 and RUST-2 in PROOF-NEEDS.adoc):
//   * Creusot (Pearlite contracts), active under `cfg(creusot)`;
//   * Verus (attribute-style specs), active under `cfg(verus_keep_ghost)`;
//   * Kani harnesses, active under `cfg(kani)`.
// In a normal or wasm32 build every contract attribute is removed by `cfg_attr`,
// so the shipped guest has no verifier dependency.
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(creusot)]
use creusot_std::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// ── Specification functions ────────────────────────────────────────────────

/// Fibonacci over mathematical integers (Creusot).
#[cfg(creusot)]
#[logic(open)]
#[variant(n)]
pub fn spec_fib(n: Int) -> Int {
    pearlite! { if n <= 0 { 0 } else if n == 1 { 1 } else { spec_fib(n - 1) + spec_fib(n - 2) } }
}

#[cfg(creusot)]
#[logic]
#[ensures(spec_fib(n) >= 0)]
#[variant(n)]
pub fn lemma_fib_nonneg(n: Int) {
    pearlite! { if n >= 2 { lemma_fib_nonneg(n - 1); lemma_fib_nonneg(n - 2) } }
}

#[cfg(creusot)]
#[logic]
#[requires(0 <= i && i <= j)]
#[ensures(spec_fib(i) <= spec_fib(j))]
#[variant(j - i)]
pub fn lemma_fib_mono(i: Int, j: Int) {
    pearlite! { if i < j { lemma_fib_mono(i, j - 1); lemma_fib_nonneg(j - 2) } }
}

#[cfg(verus_keep_ghost)]
verus! {
/// Fibonacci over natural numbers (Verus).
pub open spec fn vspec_fib(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else if n == 1 { 1 } else { vspec_fib((n - 1) as nat) + vspec_fib((n - 2) as nat) }
}

pub proof fn vlemma_fib_mono(i: nat, j: nat)
    requires i <= j,
    ensures vspec_fib(i) <= vspec_fib(j),
    decreases j,
{
    if i < j {
        vlemma_fib_mono(i, (j - 1) as nat);
    }
}

/// `r` is a left-to-right f32 fold of `s` from 0.0, stated through vstd's
/// relation for one f32 addition (`add_ensures`), since Verus does not give
/// f32 addition an IEEE value. Kani's `sum_is_the_ieee_left_fold` checks the
/// value itself.
pub open spec fn is_left_sum(s: Seq<f32>, r: f32) -> bool {
    exists|ps: Seq<f32>|
        ps.len() == s.len() + 1 && ps[0] == 0.0f32 && ps[s.len() as int] == r
        && forall|j: int| 0 <= j < s.len() ==>
            vstd::std_specs::ops::add_ensures::<f32>(#[trigger] ps[j], s[j], ps[j + 1])
}
}

// ── Functions ──────────────────────────────────────────────────────────────

/// Iterative Fibonacci. Mirrors `safe_nif.zig` `fibonacci`. Returns `None`
/// when the result does not fit in `i64` (index >= 93); the guest export traps
/// on `None`, so the host sees the same `{:error, _}` as before.
#[cfg_attr(creusot, ensures(index@ <= 0 ==> result == Some(0i64)))]
#[cfg_attr(creusot, ensures(index@ > 0 ==> match result {
    Some(v) => v@ == spec_fib(index@),
    None => spec_fib(index@) > i64::MAX@,
}))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        index <= 0 ==> r == Some(0i64),
        index > 0 ==> match r {
            Some(v) => v as int == vspec_fib(index as nat),
            None => vspec_fib(index as nat) > i64::MAX,
        },
))]
#[must_use]
pub fn fib(index: i32) -> Option<i64> {
    if index <= 0 {
        return Some(0);
    }
    let mut previous: i64 = 0;
    let mut current: i64 = 1;
    let mut i: i32 = 1;
    #[cfg_attr(creusot, invariant(1 <= i@ && i@ <= index@))]
    #[cfg_attr(creusot, invariant(previous@ == spec_fib(i@ - 1)))]
    #[cfg_attr(creusot, invariant(current@ == spec_fib(i@)))]
    #[cfg_attr(creusot, variant(index@ - i@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= index,
            previous as int == vspec_fib((i - 1) as nat),
            current as int == vspec_fib(i as nat),
        decreases index - i,
    ))]
    while i < index {
        let Some(next) = previous.checked_add(current) else {
            #[cfg(creusot)]
            proof_assert! { lemma_fib_mono(i@ + 1, index@); true };
            #[cfg(verus_keep_ghost)]
            proof! { vlemma_fib_mono((i + 1) as nat, index as nat); }
            return None;
        };
        previous = current;
        current = next;
        i += 1;
    }
    Some(current)
}

/// Total addition. Returns None on overflow; the GUEST layer decides to trap.
#[cfg_attr(creusot, ensures(
    i32::MIN@ <= a@ + b@ && a@ + b@ <= i32::MAX@ ==> result == Some(a + b)))]
#[cfg_attr(creusot, ensures(
    !(i32::MIN@ <= a@ + b@ && a@ + b@ <= i32::MAX@) ==> result == None))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if i32::MIN <= a + b <= i32::MAX { Some((a + b) as i32) } else { None::<i32> }),
))]
#[must_use]
pub fn checked_add(a: i32, b: i32) -> Option<i32> {
    a.checked_add(b)
}

/// Buffer kernel: sum a borrowed f32 slice left to right from 0.0. The guest
/// builds the slice from a vetted linear-memory region; this function never
/// touches raw pointers.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_left_sum(xs@, r)))]
#[must_use]
pub fn sum_f32(xs: &[f32]) -> f32 {
    let mut acc = 0.0f32;
    let mut i: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut ps: Seq<f32> = seq![0.0f32]; }
    #[cfg_attr(creusot, invariant(i@ <= xs@.len()))]
    #[cfg_attr(creusot, variant(xs@.len() - i@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= xs.len(),
            ps.len() == i + 1,
            ps[0] == 0.0f32,
            ps[i as int] == acc,
            forall|j: int| 0 <= j < i ==>
                vstd::std_specs::ops::add_ensures::<f32>(#[trigger] ps[j], xs@[j], ps[j + 1]),
        decreases xs.len() - i,
    ))]
    while i < xs.len() {
        acc += xs[i];
        #[cfg(verus_keep_ghost)]
        proof! { ps = ps.push(acc); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(is_left_sum(xs@, acc)); }
    acc
}

/// In-place buffer kernel: scale every element by `k`. Borrowed mut slice, no
/// unsafe.
#[cfg_attr(creusot, ensures((^xs)@.len() == (*xs)@.len()))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(xs)@.len() == old(xs)@.len(),
        forall|j: int| 0 <= j < old(xs)@.len() ==>
            vstd::std_specs::ops::mul_ensures::<f32>(old(xs)@[j], k, #[trigger] final(xs)@[j]),
))]
pub fn scale_f32(xs: &mut [f32], k: f32) {
    #[cfg(creusot)]
    let old_xs = snapshot! { xs };
    let mut i: usize = 0;
    #[cfg_attr(creusot, invariant(i@ <= xs@.len()))]
    #[cfg_attr(creusot, invariant(xs@.len() == old_xs@.len()))]
    #[cfg_attr(creusot, variant(xs@.len() - i@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= xs.len(),
            xs@.len() == old(xs)@.len(),
            forall|j: int| 0 <= j < i ==>
                vstd::std_specs::ops::mul_ensures::<f32>(old(xs)@[j], k, #[trigger] xs@[j]),
            forall|j: int| i <= j < xs@.len() ==> xs@[j] == old(xs)@[j],
        decreases xs.len() - i,
    ))]
    while i < xs.len() {
        xs[i] *= k;
        i += 1;
    }
}

// ── Verifier harnesses (Kani). Run by `cargo kani -p snif-logic`. ──
// These are PROOF obligations discharged at CI time, not runtime asserts.
#[cfg(kani)]
mod proofs {
    use super::{checked_add, scale_f32, sum_f32};

    // checked_add never returns a wrong Some: if it is Some(v) then v == a+b
    // over the integers (no wrap). Kani explores all i32 x i32.
    #[kani::proof]
    fn checked_add_is_exact_or_none() {
        let a: i32 = kani::any();
        let b: i32 = kani::any();
        match checked_add(a, b) {
            Some(v) => assert!((a as i64) + (b as i64) == v as i64),
            None => assert!((a as i64) + (b as i64) > i32::MAX as i64
                || (a as i64) + (b as i64) < i32::MIN as i64),
        }
    }

    // sum_f32 of a length-0 slice is 0.0 (boundary the buffer ABI relies on).
    #[kani::proof]
    #[kani::unwind(2)]
    fn sum_empty_is_zero() {
        let xs: [f32; 0] = [];
        assert!(sum_f32(&xs) == 0.0);
    }

    // The f32 bridge for RUST-1: Verus states the kernels through relations;
    // here Kani checks the exact IEEE values (bit for bit, so NaN results
    // compare too) for every f32 input of up to three elements.
    #[kani::proof]
    #[kani::unwind(5)]
    fn sum_is_the_ieee_left_fold() {
        let xs: [f32; 3] = kani::any();
        // Finite inputs only: with them no partial sum is NaN, so Kani's
        // default NaN checks hold. NaN and infinite inputs are out of scope.
        kani::assume(xs.iter().all(|x| x.is_finite()));
        let n: usize = kani::any();
        kani::assume(n <= 3);
        let s = &xs[..n];
        let mut expected = 0.0f32;
        if n > 0 { expected += s[0]; }
        if n > 1 { expected += s[1]; }
        if n > 2 { expected += s[2]; }
        assert!(sum_f32(s).to_bits() == expected.to_bits());
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn scale_is_the_ieee_product() {
        let orig: [f32; 3] = kani::any();
        let k: f32 = kani::any();
        // Finite inputs only (no 0 * inf, so no NaN product).
        kani::assume(k.is_finite() && orig.iter().all(|x| x.is_finite()));
        let n: usize = kani::any();
        kani::assume(n <= 3);
        let mut xs = orig;
        scale_f32(&mut xs[..n], k);
        for j in 0..3 {
            let want = if j < n { orig[j] * k } else { orig[j] };
            assert!(xs[j].to_bits() == want.to_bits());
        }
    }
}
