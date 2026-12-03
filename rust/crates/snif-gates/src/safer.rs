// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// The discriminating assertions over benches/snif_eval.sh output (formerly
// benches/assert_safer.py, same checks and messages).
//
// The point of the SNIF evaluation is NOT that "everything passes". The "Safer"
// claim holds only if the SAME crash mode behaves DIFFERENTLY between
// ReleaseSafe and ReleaseFast: Safe must TRAP where Fast SILENTLY CORRUPTS
// (exit 0 with a wrong value). These checks fail if a mode collapses to "both
// pass", which would mean the anti-property was never exercised.
//
// Input values are compared as JSON strings, as the Python compared them to
// str literals: a number where "42" is expected does not pass.

use serde_json::Value;

enum Class {
    /// Safe traps; Fast does not trap and returns this exact value.
    Silent(&'static str),
    /// Both modes trap (unconditional UB, e.g. @panic).
    Always,
}

const EXPECT: [(&str, Class); 5] = [
    ("crash_oob", Class::Silent("195948557")), // 0x0BADF00D
    ("crash_overflow", Class::Silent("-2147483648")), // i32 wrap
    ("crash_div_zero", Class::Silent("0")),    // op elided
    ("crash_panic", Class::Always),            // @panic
    ("crash_unreachable", Class::Always),      // now traps
];

/// The checks' log (stderr lines) and the number of failed assertions.
pub struct Report {
    pub lines: Vec<String>,
    pub failures: usize,
}

impl Report {
    fn ok(&mut self, m: &str) {
        self.lines.push(format!("  ok: {m}"));
    }
    fn fail(&mut self, m: &str) {
        self.lines.push(format!("ASSERT-FAIL: {m}"));
        self.failures += 1;
    }
}

/// Python truthiness of a JSON value (None, false, 0, "", [], {} are false).
fn truthy(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(Value::Number(n)) => n.as_f64() != Some(0.0),
        Some(Value::String(s)) => !s.is_empty(),
        Some(Value::Array(a)) => !a.is_empty(),
        Some(Value::Object(o)) => !o.is_empty(),
    }
}

fn is_str(v: Option<&Value>, s: &str) -> bool {
    v.and_then(Value::as_str) == Some(s)
}

fn show(v: Option<&Value>) -> String {
    v.map_or_else(|| "None".to_string(), Value::to_string)
}

/// Run every assertion over the parsed eval output. Malformed input (no
/// `rows` array) is a failure, as it was an uncaught error in Python.
#[must_use]
pub fn check(data: &Value) -> Report {
    let mut r = Report {
        lines: vec!["== SNIF discriminating assertions ==".into()],
        failures: 0,
    };
    let Some(rows) = data.get("rows").and_then(Value::as_array) else {
        r.fail("input has no `rows` array");
        return r;
    };
    crashes(&mut r, rows);
    controls(&mut r, rows);
    guests(&mut r, rows);
    r.lines.push(String::new());
    r.lines.push(format!("{} assertion failure(s)", r.failures));
    r
}

/// (A) Crash-mode discrimination, and the anti-trivial check.
fn crashes(r: &mut Report, rows: &[Value]) {
    let by = |key: &str, val: &str| rows.iter().find(|x| is_str(x.get(key), val));
    // (A) crash-mode discrimination
    for (f, class) in &EXPECT {
        let Some(row) = by("fn", f) else {
            r.fail(&format!("{f}: no row produced"));
            continue;
        };
        let (st, ft) = (row.get("safe_trap"), row.get("fast_trap"));
        match class {
            Class::Silent(want) => {
                let fo = row.get("fast_out");
                if !is_str(st, "yes") {
                    r.fail(&format!(
                        "{f}: ReleaseSafe MUST trap, got trap={}",
                        show(st)
                    ));
                } else if !is_str(ft, "no") {
                    r.fail(&format!(
                        "{f}: ReleaseFast must NOT trap (silent corruption), got trap={}",
                        show(ft)
                    ));
                } else if !is_str(fo, want) {
                    r.fail(&format!(
                        "{f}: ReleaseFast wrong-value mismatch: expected {want}, got {}",
                        show(fo)
                    ));
                } else {
                    r.ok(&format!(
                        "{f}: DISCRIMINATED — Safe traps, Fast silently returns {want}"
                    ));
                }
            }
            Class::Always => {
                if is_str(st, "yes") && is_str(ft, "yes") {
                    r.ok(&format!("{f}: both modes trap (unconditional UB)"));
                } else {
                    r.fail(&format!(
                        "{f}: expected trap in BOTH modes, got safe={} fast={}",
                        show(st),
                        show(ft)
                    ));
                }
            }
        }
    }

    // Anti-trivial: at least one silent case must have run without a Fast trap.
    let silent_seen = EXPECT.iter().any(|(f, c)| {
        matches!(c, Class::Silent(_))
            && by("fn", f).is_some_and(|x| is_str(x.get("fast_trap"), "no"))
    });
    if silent_seen {
        r.ok("anti-trivial: at least one silent-corruption case was exercised");
    } else {
        r.fail("NO silent-corruption case was exercised — eval is vacuous");
    }
}

/// (B) The `still_alive` control and (C) the fuel liveness guard.
fn controls(r: &mut Report, rows: &[Value]) {
    let by = |key: &str, val: &str| rows.iter().find(|x| is_str(x.get(key), val));
    // (B) control: still_alive == 42 in both modes
    let ctl = by("fn", "still_alive");
    if ctl.is_some_and(|c| is_str(c.get("safe_out"), "42") && is_str(c.get("fast_out"), "42")) {
        r.ok("control still_alive()==42 in both modes (no false-trap)");
    } else {
        r.fail(&format!("control still_alive mismatch: {}", show(ctl)));
    }

    // (C) liveness guard: low fuel traps, high fuel completes
    let lv = by("kind", "liveness");
    if lv.is_some_and(|l| is_str(l.get("low_fuel_trap"), "yes") && truthy(l.get("high_fuel_out"))) {
        let out = lv.and_then(|l| l.get("high_fuel_out"));
        r.ok(&format!(
            "liveness: fuel guard traps a heavy guest at low fuel; completes at high fuel ({})",
            out.and_then(Value::as_str)
                .map_or_else(|| show(out), str::to_string)
        ));
    } else {
        r.fail(&format!("liveness guard not demonstrated: {}", show(lv)));
    }
}

/// (D) Rust guest parity and (E) buffer-case crash isolation.
fn guests(r: &mut Report, rows: &[Value]) {
    let by = |key: &str, val: &str| rows.iter().find(|x| is_str(x.get(key), val));
    // (D) Rust guest parity
    match by("kind", "rust_parity") {
        None => r.fail("no rust_parity row"),
        Some(rp) if truthy(rp.get("skipped")) => {
            r.ok(&format!(
                "rust_parity skipped ({}) — portable degrade, not a failure",
                plain(rp.get("skipped"))
            ));
        }
        Some(rp) => {
            if is_str(rp.get("buffer_abi_exports"), "yes") {
                r.ok("Rust guest exports the (ptr,len) buffer ABI the Zig slice-ABI cannot");
            } else {
                r.fail("Rust guest missing buffer-ABI exports");
            }
            if is_str(rp.get("crash_overflow_trap"), "yes")
                && is_str(rp.get("crash_panic_trap"), "yes")
            {
                r.ok("Rust scalar traps match Zig (crash_overflow, crash_panic both trap)");
            } else {
                r.fail(&format!("Rust scalar-trap parity broken: {rp}"));
            }
            if is_str(rp.get("fibonacci10"), "55") {
                r.ok("Rust fibonacci(10)==55 (functional parity)");
            } else {
                r.fail(&format!(
                    "Rust fibonacci parity broken: {}",
                    show(rp.get("fibonacci10"))
                ));
            }
        }
    }

    // (E) buffer-case crash isolation: an over-range (ptr,len) read MUST trap
    match by("kind", "buffer_isolation") {
        None => r.fail("no buffer_isolation row"),
        Some(bi) if truthy(bi.get("skipped")) => {
            r.ok(&format!(
                "buffer_isolation skipped ({}) — portable degrade, not a failure",
                plain(bi.get("skipped"))
            ));
        }
        Some(bi) if is_str(bi.get("trap"), "yes") => {
            r.ok("buffer case: over-range read traps (wasm memory bounds) — isolation holds for buffer NIFs");
        }
        Some(bi) => r.fail(&format!("buffer over-read did NOT trap: {bi}")),
    }
}

fn plain(v: Option<&Value>) -> String {
    v.and_then(Value::as_str)
        .map_or_else(|| show(v), str::to_string)
}
