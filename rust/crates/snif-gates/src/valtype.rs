// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Value types as their WebAssembly binary codes, the representation the
// verified comparison works on.

pub const I32: u8 = 0x7F;
pub const I64: u8 = 0x7E;
pub const F32: u8 = 0x7D;
pub const F64: u8 = 0x7C;

/// The Idris2 model's constructor name for a value type.
#[must_use]
pub fn from_model(t: &str) -> Option<u8> {
    match t {
        "I32" => Some(I32),
        "I64" => Some(I64),
        "F32" => Some(F32),
        "F64" => Some(F64),
        _ => None,
    }
}

/// The text-format name of a value-type code.
#[must_use]
pub fn name(code: u8) -> &'static str {
    match code {
        I32 => "i32",
        I64 => "i64",
        F32 => "f32",
        F64 => "f64",
        _ => "?",
    }
}

/// `(i32 i32)`-style rendering of a type list.
#[must_use]
pub fn render(codes: &[u8]) -> String {
    let words: Vec<&str> = codes.iter().map(|&c| name(c)).collect();
    format!("({})", words.join(" "))
}
