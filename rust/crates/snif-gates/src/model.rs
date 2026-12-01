// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Reads the ABI specs out of an Idris2 model file. A spec is a use of the
// record constructor:
//   single result : MkWasmFuncSpec "name" [I32, I32] I64
//   multi result  : MkWasmSig      "name" [I32, I32] [F32]   ([] = no result)
// Whitespace, including line breaks, may separate the parts, so a binding
// wrapped across lines still parses. Every `<ctor> "` in the file must parse;
// one that does not is an error, never skipped, because a skipped spec would
// let its export go unchecked.

use crate::compare::Spec;
use crate::valtype;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// `<ctor> "name" [params] Result`: exactly one result.
    Single,
    /// `<ctor> "name" [params] [results]`.
    Multi,
}

/// Parse every spec in `text`.
///
/// # Errors
///
/// A use of `ctor` that is not a well-formed spec, with its line number.
pub fn parse(text: &str, ctor: &str, fmt: Format) -> Result<Vec<Spec>, String> {
    let mut specs = Vec::new();
    let mut from = 0;
    while let Some(off) = text[from..].find(ctor) {
        let start = from + off;
        from = start + ctor.len();
        // Only a whole-word use: not part of a longer identifier.
        let before_ok = text[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '\''));
        let after = &text[from..];
        let after_ok = after
            .chars()
            .next()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '\''));
        if !before_ok || !after_ok {
            continue;
        }
        // The record declaration (`constructor MkWasmSig`) is not a spec.
        if text[..start].trim_end().ends_with("constructor") {
            continue;
        }
        let line = text[..start].matches('\n').count() + 1;
        let mut p = Parser { s: after, i: 0 };
        let spec = p
            .spec(fmt)
            .map_err(|e| format!("line {line}: `{ctor}` use not understood: {e}"))?;
        specs.push(spec);
    }
    Ok(specs)
}

struct Parser<'a> {
    s: &'a str,
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while let Some(c) = self.s[self.i..].chars().next() {
            if c.is_whitespace() {
                self.i += c.len_utf8();
            } else {
                break;
            }
        }
    }

    fn eat(&mut self, c: char) -> Result<(), String> {
        self.ws();
        if self.s[self.i..].starts_with(c) {
            self.i += c.len_utf8();
            Ok(())
        } else {
            Err(format!("expected `{c}`"))
        }
    }

    fn string(&mut self) -> Result<String, String> {
        self.eat('"')?;
        let rest = &self.s[self.i..];
        let end = rest.find('"').ok_or("unterminated string")?;
        let name = &rest[..end];
        if name.is_empty() || name.contains('\\') || name.contains('\n') {
            return Err(format!("unsupported export name {name:?}"));
        }
        self.i += end + 1;
        Ok(name.to_string())
    }

    fn ident(&mut self) -> Result<&str, String> {
        self.ws();
        let rest = &self.s[self.i..];
        let len = rest
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        if len == 0 {
            return Err("expected a value type".into());
        }
        self.i += len;
        Ok(&rest[..len])
    }

    fn ty(&mut self) -> Result<u8, String> {
        let t = self.ident()?;
        valtype::from_model(t).ok_or_else(|| format!("unknown value type `{t}`"))
    }

    fn list(&mut self) -> Result<Vec<u8>, String> {
        self.eat('[')?;
        let mut out = Vec::new();
        self.ws();
        if self.s[self.i..].starts_with(']') {
            self.i += 1;
            return Ok(out);
        }
        loop {
            out.push(self.ty()?);
            self.ws();
            if self.s[self.i..].starts_with(',') {
                self.i += 1;
            } else {
                self.eat(']')?;
                return Ok(out);
            }
        }
    }

    fn spec(&mut self, fmt: Format) -> Result<Spec, String> {
        let name = self.string()?;
        let params = self.list()?;
        let results = match fmt {
            Format::Single => vec![self.ty()?],
            Format::Multi => self.list()?,
        };
        Ok(Spec {
            name: name.into_bytes(),
            params,
            results,
        })
    }
}
