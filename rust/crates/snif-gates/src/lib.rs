// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Shared checks for the ABI conformance gate and the "Safer" eval assertions.
// Host-side CI tooling; see Cargo.toml.
#![forbid(unsafe_code)]

pub mod compare;
pub mod model;
pub mod report;
pub mod safer;
pub mod valtype;
pub mod wasm;
