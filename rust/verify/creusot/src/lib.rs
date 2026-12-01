// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Creusot checks the shipped snif-logic source, included verbatim.
#![no_std]
#![allow(unused_attributes)] // the included file's crate-level attributes

#[path = "../../../crates/snif-logic/src/lib.rs"]
pub mod snif_logic;
