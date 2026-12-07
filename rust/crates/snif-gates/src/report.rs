// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// One guest's verdict. The pass/fail decision is `compare::conforms`, the
// verified function. The messages here only explain it; if they ever disagree
// with it, the guest fails (fail closed).

use crate::compare::{self, Export, Spec};
use crate::valtype::render;

pub struct Outcome {
    /// True only when the verified comparison passes and no failure was found.
    pub ok: bool,
    /// One line per conforming spec.
    pub passed: Vec<String>,
    /// One line per problem.
    pub failures: Vec<String>,
}

fn text(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

#[must_use]
pub fn check(model: &[Spec], exports: &[Export]) -> Outcome {
    let mut passed = Vec::new();
    let mut failures = Vec::new();

    for (i, s) in model.iter().enumerate() {
        if model[..i].iter().any(|t| t.name == s.name) {
            failures.push(format!(
                "{}: specified more than once in the model",
                text(&s.name)
            ));
        }
    }
    for (j, e) in exports.iter().enumerate() {
        if exports[..j].iter().any(|f| f.name == e.name) {
            failures.push(format!("{}: exported more than once", text(&e.name)));
        }
    }

    let mut sorted: Vec<&Spec> = model.iter().collect();
    sorted.sort_by(|a, b| a.name.cmp(&b.name));
    for s in sorted {
        let n = text(&s.name);
        match exports.iter().find(|e| e.name == s.name) {
            None => failures.push(format!(
                "{n}: in the verified model but NOT exported by the .wasm"
            )),
            Some(e) if !e.decoded => failures.push(format!(
                "{n}: exported, but not as a function with numeric parameter and result types"
            )),
            Some(e) if e.params != s.params => failures.push(format!(
                "{n}: PARAM drift — model {} vs wasm {}",
                render(&s.params),
                render(&e.params)
            )),
            Some(e) if e.results != s.results => failures.push(format!(
                "{n}: RESULT drift — model {} vs wasm {}",
                render(&s.results),
                render(&e.results)
            )),
            Some(_) => passed.push(format!(
                "{n}: {} -> {}",
                render(&s.params),
                render(&s.results)
            )),
        }
    }

    let mut extra: Vec<String> = exports
        .iter()
        .filter(|e| !model.iter().any(|s| s.name == e.name))
        .map(|e| {
            format!(
                "{}: exported by the .wasm but NOT in the verified ABI model",
                text(&e.name)
            )
        })
        .collect();
    extra.sort();
    failures.extend(extra);

    let verified = compare::conforms(model, exports);
    if verified == failures.is_empty() {
        Outcome {
            ok: verified,
            passed,
            failures,
        }
    } else {
        failures.push(format!(
            "internal: the verified comparison says {} but the diagnostics found {} problem(s)",
            if verified {
                "conforms"
            } else {
                "does not conform"
            },
            failures.len()
        ));
        Outcome {
            ok: false,
            passed,
            failures,
        }
    }
}
