// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// The pure comparison at the heart of the ABI conformance gate. No I/O and no
// dependencies. Creusot (cfg(creusot)) and Verus (cfg(verus_keep_ghost)) check
// that `conforms` returns true exactly when the model and the exports agree:
// names are unique on both sides, every spec is matched by a decoded export
// with the same name, parameter types and result types, and every export is
// named in the model. In a normal build every contract is removed by cfg.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(creusot)]
use creusot_std::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Verus reasons only about types declared inside `verus!`. This declares the
// data types once: inside `verus!` under Verus, as plain Rust otherwise.
macro_rules! data_types {
    ($($item:item)*) => {
        #[cfg(verus_keep_ghost)]
        verus! { $($item)* }
        $(#[cfg(not(verus_keep_ghost))] $item)*
    };
}

data_types! {
    /// One verified-model entry: the export name and its wasm value-type codes.
    pub struct Spec {
        pub name: Vec<u8>,
        pub params: Vec<u8>,
        pub results: Vec<u8>,
    }

    /// One export of the built module. `decoded` is false when its signature
    /// could not be read, or when it is not a function. Such an export never
    /// matches a spec.
    pub struct Export {
        pub name: Vec<u8>,
        pub decoded: bool,
        pub params: Vec<u8>,
        pub results: Vec<u8>,
    }
}

// ── Specifications (Creusot) ──────────────────────────────────────────────

#[cfg(creusot)]
#[logic(open)]
pub fn c_matches(s: Spec, e: Export) -> bool {
    pearlite! { e.decoded && e.name@ == s.name@ && e.params@ == s.params@ && e.results@ == s.results@ }
}

#[cfg(creusot)]
#[logic(open)]
pub fn c_specs_unique(m: Seq<Spec>) -> bool {
    pearlite! { forall<a: Int, b: Int> 0 <= a && a < b && b < m.len() ==> m[a].name@ != m[b].name@ }
}

#[cfg(creusot)]
#[logic(open)]
pub fn c_exports_unique(x: Seq<Export>) -> bool {
    pearlite! { forall<a: Int, b: Int> 0 <= a && a < b && b < x.len() ==> x[a].name@ != x[b].name@ }
}

#[cfg(creusot)]
#[logic(open)]
pub fn c_has_match(s: Spec, x: Seq<Export>) -> bool {
    pearlite! { exists<j: Int> 0 <= j && j < x.len() && c_matches(s, x[j]) }
}

#[cfg(creusot)]
#[logic(open)]
pub fn c_named(m: Seq<Spec>, e: Export) -> bool {
    pearlite! { exists<i: Int> 0 <= i && i < m.len() && m[i].name@ == e.name@ }
}

#[cfg(creusot)]
#[logic(open)]
pub fn c_conforms(m: Seq<Spec>, x: Seq<Export>) -> bool {
    pearlite! {
        c_specs_unique(m) && c_exports_unique(x)
        && (forall<i: Int> 0 <= i && i < m.len() ==> c_has_match(m[i], x))
        && (forall<j: Int> 0 <= j && j < x.len() ==> c_named(m, x[j]))
    }
}

// ── Specifications (Verus) ────────────────────────────────────────────────

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn v_matches(s: Spec, e: Export) -> bool {
    e.decoded && e.name@ == s.name@ && e.params@ == s.params@ && e.results@ == s.results@
}

pub open spec fn v_specs_unique(m: Seq<Spec>) -> bool {
    forall|a: int, b: int| 0 <= a < b < m.len() ==> #[trigger] m[a].name@ != #[trigger] m[b].name@
}

pub open spec fn v_exports_unique(x: Seq<Export>) -> bool {
    forall|a: int, b: int| 0 <= a < b < x.len() ==> #[trigger] x[a].name@ != #[trigger] x[b].name@
}

pub open spec fn v_has_match(s: Spec, x: Seq<Export>) -> bool {
    exists|j: int| 0 <= j < x.len() && v_matches(s, #[trigger] x[j])
}

pub open spec fn v_named(m: Seq<Spec>, e: Export) -> bool {
    exists|i: int| 0 <= i < m.len() && (#[trigger] m[i]).name@ == e.name@
}

pub open spec fn v_conforms(m: Seq<Spec>, x: Seq<Export>) -> bool {
    v_specs_unique(m) && v_exports_unique(x)
    && (forall|i: int| 0 <= i < m.len() ==> v_has_match(#[trigger] m[i], x))
    && (forall|j: int| 0 <= j < x.len() ==> v_named(m, #[trigger] x[j]))
}
}

// ── Functions ─────────────────────────────────────────────────────────────

/// Byte-sequence equality.
#[cfg_attr(creusot, ensures(result == (a@ == b@)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (a@ == b@)))]
// `&Vec` rather than `&[u8]`: Creusot 0.15 has no contract for `Vec::as_slice`,
// and both verifiers specify indexing and `len` on `Vec` directly.
#[allow(clippy::ptr_arg)]
#[must_use]
pub fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(creusot, invariant(i@ <= a@.len()))]
    #[cfg_attr(creusot, invariant(forall<k: Int> 0 <= k && k < i@ ==> a@[k] == b@[k]))]
    #[cfg_attr(creusot, variant(a@.len() - i@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a.len() == b.len(),
            i <= a.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(a@ =~= b@); }
    true
}

/// `e` is a decoded export with `s`'s name and types.
#[cfg_attr(creusot, ensures(result == c_matches(*s, *e)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == v_matches(*s, *e)))]
#[must_use]
pub fn matches(s: &Spec, e: &Export) -> bool {
    e.decoded
        && bytes_eq(&e.name, &s.name)
        && bytes_eq(&e.params, &s.params)
        && bytes_eq(&e.results, &s.results)
}

/// No two specs share a name.
#[cfg_attr(creusot, ensures(result == c_specs_unique(m@)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == v_specs_unique(m@)))]
#[must_use]
pub fn specs_unique(m: &[Spec]) -> bool {
    let mut a: usize = 0;
    #[cfg_attr(creusot, invariant(a@ <= m@.len()))]
    #[cfg_attr(creusot, invariant(forall<p: Int, q: Int> 0 <= p && p < a@ && p < q && q < m@.len() ==> m@[p].name@ != m@[q].name@))]
    #[cfg_attr(creusot, variant(m@.len() - a@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= m.len(),
            forall|p: int, q: int| 0 <= p < a && p < q < m.len() ==> #[trigger] m@[p].name@ != #[trigger] m@[q].name@,
        decreases m.len() - a,
    ))]
    while a < m.len() {
        let mut b: usize = a + 1;
        #[cfg_attr(creusot, invariant(a@ < b@ && b@ <= m@.len()))]
        #[cfg_attr(creusot, invariant(forall<q: Int> a@ < q && q < b@ ==> m@[a@].name@ != m@[q].name@))]
        #[cfg_attr(creusot, variant(m@.len() - b@))]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a < m.len(),
                a < b <= m.len(),
                forall|p: int, q: int| 0 <= p < a && p < q < m.len() ==> #[trigger] m@[p].name@ != #[trigger] m@[q].name@,
                forall|q: int| a < q < b ==> m@[a as int].name@ != #[trigger] m@[q].name@,
            decreases m.len() - b,
        ))]
        while b < m.len() {
            if bytes_eq(&m[a].name, &m[b].name) {
                return false;
            }
            b += 1;
        }
        a += 1;
    }
    true
}

/// No two exports share a name.
#[cfg_attr(creusot, ensures(result == c_exports_unique(x@)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == v_exports_unique(x@)))]
#[must_use]
pub fn exports_unique(x: &[Export]) -> bool {
    let mut a: usize = 0;
    #[cfg_attr(creusot, invariant(a@ <= x@.len()))]
    #[cfg_attr(creusot, invariant(forall<p: Int, q: Int> 0 <= p && p < a@ && p < q && q < x@.len() ==> x@[p].name@ != x@[q].name@))]
    #[cfg_attr(creusot, variant(x@.len() - a@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= x.len(),
            forall|p: int, q: int| 0 <= p < a && p < q < x.len() ==> #[trigger] x@[p].name@ != #[trigger] x@[q].name@,
        decreases x.len() - a,
    ))]
    while a < x.len() {
        let mut b: usize = a + 1;
        #[cfg_attr(creusot, invariant(a@ < b@ && b@ <= x@.len()))]
        #[cfg_attr(creusot, invariant(forall<q: Int> a@ < q && q < b@ ==> x@[a@].name@ != x@[q].name@))]
        #[cfg_attr(creusot, variant(x@.len() - b@))]
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a < x.len(),
                a < b <= x.len(),
                forall|p: int, q: int| 0 <= p < a && p < q < x.len() ==> #[trigger] x@[p].name@ != #[trigger] x@[q].name@,
                forall|q: int| a < q < b ==> x@[a as int].name@ != #[trigger] x@[q].name@,
            decreases x.len() - b,
        ))]
        while b < x.len() {
            if bytes_eq(&x[a].name, &x[b].name) {
                return false;
            }
            b += 1;
        }
        a += 1;
    }
    true
}

/// Some export matches `s`.
#[cfg_attr(creusot, ensures(result == c_has_match(*s, x@)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == v_has_match(*s, x@)))]
#[must_use]
pub fn has_match(s: &Spec, x: &[Export]) -> bool {
    let mut j: usize = 0;
    #[cfg_attr(creusot, invariant(j@ <= x@.len()))]
    #[cfg_attr(creusot, invariant(forall<q: Int> 0 <= q && q < j@ ==> !c_matches(*s, x@[q])))]
    #[cfg_attr(creusot, variant(x@.len() - j@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= x.len(),
            forall|q: int| 0 <= q < j ==> !v_matches(*s, #[trigger] x@[q]),
        decreases x.len() - j,
    ))]
    while j < x.len() {
        if matches(s, &x[j]) {
            return true;
        }
        j += 1;
    }
    false
}

/// Some spec has `e`'s name.
#[cfg_attr(creusot, ensures(result == c_named(m@, *e)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == v_named(m@, *e)))]
#[must_use]
pub fn named(m: &[Spec], e: &Export) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(creusot, invariant(i@ <= m@.len()))]
    #[cfg_attr(creusot, invariant(forall<p: Int> 0 <= p && p < i@ ==> m@[p].name@ != e.name@))]
    #[cfg_attr(creusot, variant(m@.len() - i@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= m.len(),
            forall|p: int| 0 <= p < i ==> (#[trigger] m@[p]).name@ != e.name@,
        decreases m.len() - i,
    ))]
    while i < m.len() {
        if bytes_eq(&m[i].name, &e.name) {
            return true;
        }
        i += 1;
    }
    false
}

/// True exactly when the built exports conform to the model.
#[cfg_attr(creusot, ensures(result == c_conforms(m@, x@)))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == v_conforms(m@, x@)))]
#[must_use]
pub fn conforms(m: &[Spec], x: &[Export]) -> bool {
    if !specs_unique(m) || !exports_unique(x) {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(creusot, invariant(i@ <= m@.len()))]
    #[cfg_attr(creusot, invariant(forall<p: Int> 0 <= p && p < i@ ==> c_has_match(m@[p], x@)))]
    #[cfg_attr(creusot, variant(m@.len() - i@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= m.len(),
            v_specs_unique(m@),
            v_exports_unique(x@),
            forall|p: int| 0 <= p < i ==> v_has_match(#[trigger] m@[p], x@),
        decreases m.len() - i,
    ))]
    while i < m.len() {
        if !has_match(&m[i], x) {
            return false;
        }
        i += 1;
    }
    let mut j: usize = 0;
    #[cfg_attr(creusot, invariant(j@ <= x@.len()))]
    #[cfg_attr(creusot, invariant(forall<p: Int> 0 <= p && p < m@.len() ==> c_has_match(m@[p], x@)))]
    #[cfg_attr(creusot, invariant(forall<q: Int> 0 <= q && q < j@ ==> c_named(m@, x@[q])))]
    #[cfg_attr(creusot, variant(x@.len() - j@))]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= x.len(),
            v_specs_unique(m@),
            v_exports_unique(x@),
            forall|p: int| 0 <= p < m.len() ==> v_has_match(#[trigger] m@[p], x@),
            forall|q: int| 0 <= q < j ==> v_named(m@, #[trigger] x@[q]),
        decreases x.len() - j,
    ))]
    while j < x.len() {
        if !named(m, &x[j]) {
            return false;
        }
        j += 1;
    }
    true
}
