// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
//! Compile-time check that every guest export has the wasm signature the ABI
//! model says it has (experiment E1, Rust/Creusot scope, option A).
//!
//! The model is `verification/proofs/idris2/ABI/{Foreign,BufferAbi}.idr`. This
//! module holds a transcription of it ([`MODEL`]) and a trait that maps a Rust
//! `extern "C" fn` pointer type to its wasm parameter and result types. The
//! [`assert_export!`] macro then checks, at compile time, two things:
//!
//! 1. the restated pointer type is exactly the type of the real export (the
//!    compiler checks the coercion), and
//! 2. that type lowers to the parameters and results the model lists for that
//!    export name.
//!
//! A drifted export therefore fails `cargo build`, with no solver and no
//! wasm tooling involved.
//!
//! Limits, stated plainly:
//!
//! * This checks the *Rust source types*. The lowering from those types to the
//!   final `.wasm` is done by rustc and LLVM and is trusted here; the built
//!   binary is checked separately (experiment E4).
//! * [`MODEL`] is transcribed by hand for now. Experiment E2 replaces it with
//!   data emitted by the Idris model itself.
//! * `usize`, `isize`, pointers, `bool` and the small integers are
//!   deliberately **not** accepted: their wasm type depends on the target or
//!   on the C ABI's widening rules, and an export should say `u32` or `i32`
//!   outright.
//!
//! # Examples
//!
//! A matching export compiles:
//!
//! ```
//! extern "C" fn sum_f32(_ptr: u32, _n: u32) -> f32 { 0.0 }
//! snif_abi::assert_export!(sum_f32: extern "C" fn(u32, u32) -> f32);
//! ```
//!
//! # Negative controls
//!
//! Each of these must be refused by the compiler (`compile_fail`).
//!
//! A parameter whose wasm type differs from the model (`n` is `i32` in the
//! model, here `i64`):
//!
//! ```compile_fail
//! extern "C" fn checked_add(_a: i32, _b: i64) -> i32 { 0 }
//! snif_abi::assert_export!(checked_add: extern "C" fn(i32, i64) -> i32);
//! ```
//!
//! A wrong result type:
//!
//! ```compile_fail
//! extern "C" fn fibonacci(_n: i32) -> i32 { 0 }
//! snif_abi::assert_export!(fibonacci: extern "C" fn(i32) -> i32);
//! ```
//!
//! A void export that returns a value:
//!
//! ```compile_fail
//! extern "C" fn snif_dealloc(_ptr: u32, _len: u32) -> u32 { 0 }
//! snif_abi::assert_export!(snif_dealloc: extern "C" fn(u32, u32) -> u32);
//! ```
//!
//! A missing parameter:
//!
//! ```compile_fail
//! extern "C" fn scale_f32(_ptr: u32, _n: u32) {}
//! snif_abi::assert_export!(scale_f32: extern "C" fn(u32, u32));
//! ```
//!
//! An export name the model does not list:
//!
//! ```compile_fail
//! extern "C" fn not_in_the_model() -> i32 { 0 }
//! snif_abi::assert_export!(not_in_the_model: extern "C" fn() -> i32);
//! ```
//!
//! A restated type that is not the real type of the function (the second
//! check, the coercion):
//!
//! ```compile_fail
//! extern "C" fn still_alive(_x: u32) -> i32 { 42 }
//! snif_abi::assert_export!(still_alive: extern "C" fn() -> i32);
//! ```
//!
//! A type with a target-dependent wasm width (`usize`):
//!
//! ```compile_fail
//! extern "C" fn snif_alloc(_len: usize) -> u32 { 0 }
//! snif_abi::assert_export!(snif_alloc: extern "C" fn(usize) -> u32);
//! ```

/// A wasm value type, as the Idris model's `WasmValType` names them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Val {
    I32,
    I64,
    F32,
    F64,
}

/// A Rust type with one fixed wasm value type at an `extern "C"` boundary.
pub trait WasmVal {
    /// The wasm value type this Rust type lowers to.
    const VAL: Val;
}

impl WasmVal for u32 {
    const VAL: Val = Val::I32;
}
impl WasmVal for i32 {
    const VAL: Val = Val::I32;
}
impl WasmVal for u64 {
    const VAL: Val = Val::I64;
}
impl WasmVal for i64 {
    const VAL: Val = Val::I64;
}
impl WasmVal for f32 {
    const VAL: Val = Val::F32;
}
impl WasmVal for f64 {
    const VAL: Val = Val::F64;
}

/// A Rust return type: either nothing (a void export) or one [`WasmVal`].
pub trait WasmRet {
    /// The wasm result types, `[]` for a void return.
    const RESULTS: &'static [Val];
}

impl WasmRet for () {
    const RESULTS: &'static [Val] = &[];
}

macro_rules! ret_one {
    ($($t:ty),*) => {$(
        impl WasmRet for $t {
            const RESULTS: &'static [Val] = &[<$t as WasmVal>::VAL];
        }
    )*};
}
ret_one!(u32, i32, u64, i64, f32, f64);

/// An `extern "C"` function pointer type whose wasm signature is known.
pub trait Export {
    /// The wasm parameter types, in order.
    const PARAMS: &'static [Val];
    /// The wasm result types, `[]` for void.
    const RESULTS: &'static [Val];
}

macro_rules! impl_export {
    ($($a:ident),*) => {
        impl<R: WasmRet $(, $a: WasmVal)*> Export for extern "C" fn($($a),*) -> R {
            const PARAMS: &'static [Val] = &[$(<$a as WasmVal>::VAL),*];
            const RESULTS: &'static [Val] = <R as WasmRet>::RESULTS;
        }
    };
}
impl_export!();
impl_export!(A);
impl_export!(A, B);
impl_export!(A, B, C);
impl_export!(A, B, C, D);

/// One export in the ABI model: its name, wasm parameter types and result types.
pub struct Spec {
    /// Export name.
    pub name: &'static str,
    /// Wasm parameter types.
    pub params: &'static [Val],
    /// Wasm result types, `[]` for void.
    pub results: &'static [Val],
}

use Val::{F32, I32, I64};

/// The ABI model, transcribed from `ABI/Foreign.idr` (the `safe_nif` guest) and
/// `ABI/BufferAbi.idr` (the `buffer_abi` guest). `still_alive` is in both and
/// they agree. The Rust guest does not export every name yet; the check only
/// covers the exports that exist.
pub const MODEL: &[Spec] = &[
    // BufferAbi.idr
    Spec {
        name: "snif_alloc",
        params: &[I32],
        results: &[I32],
    },
    Spec {
        name: "snif_dealloc",
        params: &[I32, I32],
        results: &[],
    },
    Spec {
        name: "snif_reset",
        params: &[],
        results: &[],
    },
    Spec {
        name: "sum_f32",
        params: &[I32, I32],
        results: &[F32],
    },
    Spec {
        name: "scale_f32",
        params: &[I32, I32, F32],
        results: &[],
    },
    Spec {
        name: "still_alive",
        params: &[],
        results: &[I32],
    },
    Spec {
        name: "crash_oob_buffer",
        params: &[I32, I32],
        results: &[F32],
    },
    // Foreign.idr
    Spec {
        name: "fibonacci",
        params: &[I32],
        results: &[I64],
    },
    Spec {
        name: "checked_add",
        params: &[I32, I32],
        results: &[I32],
    },
    Spec {
        name: "crash_oob",
        params: &[],
        results: &[I32],
    },
    Spec {
        name: "crash_unreachable",
        params: &[],
        results: &[I32],
    },
    Spec {
        name: "crash_panic",
        params: &[],
        results: &[I32],
    },
    Spec {
        name: "crash_overflow",
        params: &[],
        results: &[I32],
    },
    Spec {
        name: "crash_div_zero",
        params: &[],
        results: &[I32],
    },
];

const fn str_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

const fn vals_eq(a: &[Val], b: &[Val]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        // enum comparison by discriminant: `PartialEq` is not usable in const
        if a[i] as u8 != b[i] as u8 {
            return false;
        }
        i += 1;
    }
    true
}

/// Fail compilation unless `E` has the model's signature for the export `name`.
///
/// Use through [`assert_export!`]; called in a `const` context, a failed
/// assertion is a compile error.
///
/// # Panics
///
/// In a `const` context (so: at compile time) if `name` is not in [`MODEL`],
/// or if the parameters or results of `E` differ from the model's.
pub const fn assert_export<E: Export>(name: &str) {
    let mut i = 0;
    while i < MODEL.len() {
        if str_eq(MODEL[i].name, name) {
            assert!(
                vals_eq(MODEL[i].params, E::PARAMS),
                "export parameters differ from the ABI model"
            );
            assert!(
                vals_eq(MODEL[i].results, E::RESULTS),
                "export results differ from the ABI model"
            );
            return;
        }
        i += 1;
    }
    panic!("export name is not in the ABI model");
}

/// Check one export against the ABI model at compile time.
///
/// `assert_export!(name: extern "C" fn(u32, u32) -> f32);` fails the build
/// unless the function `name` has exactly that type and that type matches the
/// model's signature for `"name"`. See the [module docs](self).
#[macro_export]
macro_rules! assert_export {
    ($name:ident : $ty:ty) => {
        const _: () = {
            // 1. the restated type is the real type of the export
            let _: $ty = $name;
            // 2. that type is what the ABI model says
            $crate::sig::assert_export::<$ty>(stringify!($name));
        };
    };
}
