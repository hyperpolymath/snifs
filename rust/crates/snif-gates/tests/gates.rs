// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Tests for the two gates. Three groups:
//   * model and wasm reading, including the hard cases #114 met when it read
//     `wasm-tools print` text: wrapped bindings, index-only exports, shared
//     `(type X)` entries, named params, imports shifting function indices;
//   * planted violations: each kind of drift, placed in an otherwise
//     conforming pair, must fail;
//   * assert-safer parity: four eval inputs with the outcome the Python script
//     gave them.
#![allow(clippy::too_many_lines)]

use serde_json::{Value, json};
use snif_gates::compare::{Export, Spec, conforms};
use snif_gates::model::{self, Format};
use snif_gates::{report, safer, valtype, wasm};
use std::fmt::Write as _;

const I32: u8 = valtype::I32;
const I64: u8 = valtype::I64;
const F32: u8 = valtype::F32;
const F64: u8 = valtype::F64;

fn spec(name: &str, params: &[u8], results: &[u8]) -> Spec {
    Spec {
        name: name.into(),
        params: params.to_vec(),
        results: results.to_vec(),
    }
}

fn export(name: &str, params: &[u8], results: &[u8]) -> Export {
    Export {
        name: name.into(),
        decoded: true,
        params: params.to_vec(),
        results: results.to_vec(),
    }
}

/// The repository root: `SNIF_REPO` if set (cargo-mutants runs a copy of the
/// workspace), else relative to this crate.
fn repo() -> std::path::PathBuf {
    std::env::var_os("SNIF_REPO").map_or_else(
        || std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../..")),
        std::path::PathBuf::from,
    )
}

fn module(wat: &str) -> Vec<Export> {
    wasm::exports(&wat::parse_str(wat).expect("test WAT")).expect("valid module")
}

// ── Model reading ──────────────────────────────────────────────────────────

#[test]
fn real_models_parse_completely() {
    let root = repo().join("verification/proofs/idris2/ABI");
    let foreign = std::fs::read_to_string(root.join("Foreign.idr")).unwrap();
    let buffer = std::fs::read_to_string(root.join("BufferAbi.idr")).unwrap();
    let f = model::parse(&foreign, "MkWasmFuncSpec", Format::Single).unwrap();
    let b = model::parse(&buffer, "MkWasmSig", Format::Multi).unwrap();
    assert_eq!(f.len(), 8);
    assert_eq!(b.len(), 7);
    for (file, count) in [
        ("BurbleFFT.idr", 6),
        ("RustDemo.idr", 9),
        ("RustStandalone.idr", 4),
    ] {
        let text = std::fs::read_to_string(root.join(file)).unwrap();
        let specs = model::parse(&text, "MkWasmSig", Format::Multi).unwrap();
        assert_eq!(specs.len(), count, "{file}");
    }
    let fib = f.iter().find(|s| s.name == b"fibonacci").unwrap();
    assert_eq!(
        (fib.params.as_slice(), fib.results.as_slice()),
        (&[I32][..], &[I64][..])
    );
    let reset = b.iter().find(|s| s.name == b"snif_reset").unwrap();
    assert!(reset.params.is_empty() && reset.results.is_empty());
}

#[test]
fn wrapped_bindings_parse() {
    let text = "specA = MkWasmSig\n    \"scale_f32\"\n    [ I32\n    , I32\n    , F32 ]\n    []\n";
    let m = model::parse(text, "MkWasmSig", Format::Multi).unwrap();
    assert_eq!(m.len(), 1);
    assert_eq!(
        (m[0].params.as_slice(), m[0].results.as_slice()),
        (&[I32, I32, F32][..], &[][..])
    );
}

#[test]
fn record_declaration_and_longer_identifiers_are_not_specs() {
    let text = "record WasmSig where\n  constructor MkWasmSig\n  funcName : String\n\
                x = MkWasmSigs \"no\" [] []\ny = MkWasmSig \"yes\" [] [I32]\n";
    let m = model::parse(text, "MkWasmSig", Format::Multi).unwrap();
    assert_eq!(m.len(), 1);
    assert_eq!(m[0].name, b"yes");
}

#[test]
fn a_spec_that_does_not_parse_is_an_error() {
    // Unknown type, missing bracket, missing result, and a use in prose.
    for bad in [
        "s = MkWasmFuncSpec \"f\" [I32] U8\n",
        "s = MkWasmFuncSpec \"f\" [I32 I32] I32\n",
        "s = MkWasmFuncSpec \"f\" [I32]\n",
        "-- MkWasmFuncSpec \"name\" [params] Ret is the shape\n",
    ] {
        let err = model::parse(bad, "MkWasmFuncSpec", Format::Single);
        assert!(err.is_err(), "accepted {bad:?}");
    }
    assert!(
        model::parse(
            "s = MkWasmFuncSpec \"f\" [I32] I32\n",
            "MkWasmFuncSpec",
            Format::Single
        )
        .is_ok()
    );
}

// ── Wasm reading ───────────────────────────────────────────────────────────

#[test]
fn exports_resolve_through_imports_and_shared_types() {
    // Two imports shift every defined function's index by 2. Two defined
    // functions share type 1; one is exported twice; params are named.
    let x = module(
        r#"(module
            (type (func (param i32) (result i32)))
            (type (func (param i32 i32) (result f32)))
            (import "env" "a" (func (type 0)))
            (import "env" "b" (func (type 0)))
            (func $sum (type 1) f32.const 0)
            (func $other (type 1) f32.const 1)
            (func (param $ptr i32) (param $len i32) (param $k f32))
            (memory (export "memory") 1)
            (export "sum_f32" (func $sum))
            (export "alias" (func $sum))
            (export "other" (func 3))
            (export "scale_f32" (func 4)))"#,
    );
    let names: Vec<&[u8]> = x.iter().map(|e| e.name.as_slice()).collect();
    assert_eq!(
        names,
        vec![&b"sum_f32"[..], b"alias", b"other", b"scale_f32"],
        "memory is skipped"
    );
    assert!(x.iter().all(|e| e.decoded));
    assert_eq!(
        (x[0].params.as_slice(), x[0].results.as_slice()),
        (&[I32, I32][..], &[F32][..])
    );
    assert_eq!(
        (x[3].params.as_slice(), x[3].results.as_slice()),
        (&[I32, I32, F32][..], &[][..])
    );
}

#[test]
fn an_exported_import_resolves_to_its_type() {
    let x = module(
        r#"(module (import "env" "f" (func (param i64) (result i64))) (export "f" (func 0)))"#,
    );
    assert_eq!(
        (x[0].params.as_slice(), x[0].results.as_slice()),
        (&[I64][..], &[I64][..])
    );
}

#[test]
fn non_numeric_and_non_function_exports_are_undecoded() {
    let x = module(
        r#"(module
            (func (export "vec") (param v128))
            (func (export "ref") (result funcref) ref.null func)
            (global (export "g") i32 (i32.const 0))
            (memory (export "mem") 1)
            (table (export "t") 1 funcref))"#,
    );
    assert_eq!(x.len(), 5, "only a memory named \"memory\" is skipped");
    assert!(x.iter().all(|e| !e.decoded));
}

#[test]
fn an_invalid_module_is_an_error() {
    assert!(
        wasm::exports(b"\0asm\x01\0\0\0\x07").is_err(),
        "truncated section"
    );
    assert!(wasm::exports(b"not wasm").is_err());
    // Well-formed binary that fails validation: i32.add on an empty stack.
    let bad = wat::parse_str("(module (func (result i32) i32.add))").unwrap();
    assert!(wasm::exports(&bad).is_err());
}

// ── Comparator: planted violations ─────────────────────────────────────────

fn good() -> (Vec<Spec>, Vec<Export>) {
    (
        vec![
            spec("sum_f32", &[I32, I32], &[F32]),
            spec("snif_reset", &[], &[]),
            spec("fib", &[I32], &[I64]),
        ],
        vec![
            export("fib", &[I32], &[I64]),
            export("sum_f32", &[I32, I32], &[F32]),
            export("snif_reset", &[], &[]),
        ],
    )
}

fn verdict(m: &[Spec], x: &[Export]) -> bool {
    let out = report::check(m, x);
    // The messages and the verified decision must agree.
    assert_eq!(out.ok, conforms(m, x));
    assert_eq!(out.ok, out.failures.is_empty(), "{:?}", out.failures);
    // The diagnostics never disagree with the verified decision.
    assert!(
        !out.failures.iter().any(|f| f.starts_with("internal:")),
        "{:?}",
        out.failures
    );
    out.ok
}

#[test]
fn a_conforming_pair_passes_in_any_order() {
    let (m, mut x) = good();
    assert!(verdict(&m, &x));
    x.reverse();
    assert!(verdict(&m, &x));
    assert!(
        verdict(&[], &[]),
        "an empty model with no exports conforms; the binary rejects an empty model"
    );
}

#[test]
fn every_planted_violation_fails() {
    type Plant = fn(&mut Vec<Spec>, &mut Vec<Export>);
    let plants: [(Plant, &str); 10] = [
        (
            |_, x| x.retain(|e| e.name != b"fib"),
            "fib: in the verified model but NOT exported by the .wasm",
        ),
        (
            |_, x| x.push(export("debug_dump", &[], &[])),
            "debug_dump: exported by the .wasm but NOT in the verified ABI model",
        ),
        (
            |_, x| x[1].params = vec![I32],
            "sum_f32: PARAM drift — model (i32 i32) vs wasm (i32)",
        ),
        (
            |_, x| x[1].params = vec![I32, I64],
            "sum_f32: PARAM drift — model (i32 i32) vs wasm (i32 i64)",
        ),
        (
            |_, x| x[0].results = vec![F64],
            "fib: RESULT drift — model (i64) vs wasm (f64)",
        ),
        (
            |_, x| x[2].results = vec![I32],
            "snif_reset: RESULT drift — model () vs wasm (i32)",
        ),
        (
            |_, x| x[0].decoded = false,
            "fib: exported, but not as a function with numeric parameter and result types",
        ),
        (
            |m, _| m.push(spec("fib", &[I32], &[I64])),
            "fib: specified more than once in the model",
        ),
        (
            |_, x| x.push(export("fib", &[I32], &[I64])),
            "fib: exported more than once",
        ),
        (
            |_, x| x[0].name = b"fic".to_vec(),
            "fic: exported by the .wasm but NOT in the verified ABI model",
        ),
    ];
    for (plant, message) in plants {
        let (mut m, mut x) = good();
        plant(&mut m, &mut x);
        assert!(!verdict(&m, &x), "planted violation passed: {message}");
        let out = report::check(&m, &x);
        assert!(
            out.failures.iter().any(|f| f == message),
            "want {message:?}, got {:?}",
            out.failures
        );
    }
}

#[test]
fn passing_specs_are_listed() {
    let (m, x) = good();
    let out = report::check(&m, &x);
    assert_eq!(
        out.passed,
        vec![
            "fib: (i32) -> (i64)",
            "snif_reset: () -> ()",
            "sum_f32: (i32 i32) -> (f32)"
        ]
    );
}

#[test]
fn an_undecoded_export_fails_even_when_unmodelled() {
    let (m, mut x) = good();
    x.push(Export {
        name: b"g".to_vec(),
        decoded: false,
        params: vec![],
        results: vec![],
    });
    assert!(!verdict(&m, &x));
}

// ── assert-safer parity (four eval inputs) ─────────────────────────────────

fn crash(f: &str, st: &str, ft: &str, fo: &str) -> Value {
    json!({"kind":"crash","fn":f,"expect":"x","safe_trap":st,"safe_exit":1,"safe_out":"","fast_trap":ft,"fast_exit":0,"fast_out":fo})
}

/// A full eval output on which every assertion holds.
fn passing_eval() -> Value {
    json!({"schema":"snif-eval/1","rows":[
        crash("crash_oob","yes","no","195948557"),
        crash("crash_overflow","yes","no","-2147483648"),
        crash("crash_div_zero","yes","no","0"),
        crash("crash_panic","yes","yes",""),
        crash("crash_unreachable","yes","yes",""),
        {"kind":"meta","silent_corruption_cases_observed":3,"anti_trivial_ok":true},
        {"kind":"control","fn":"still_alive","safe_out":"42","fast_out":"42","expect":"42"},
        {"kind":"liveness","guard":"fuel","low_fuel_trap":"yes","high_fuel_out":"6765"},
        {"kind":"overhead","case":"wasmtime_percall_fib20","error":"hyperfine or jq not available"},
        {"kind":"rust_parity","buffer_abi_exports":"yes","crash_overflow_trap":"yes","crash_panic_trap":"yes","fibonacci10":"55"},
        {"kind":"buffer_isolation","trap":"yes","probe":"sum_f32(ptr=1e9,len=4)"}
    ]})
}

fn rows_mut(v: &mut Value) -> &mut Vec<Value> {
    v["rows"].as_array_mut().unwrap()
}

#[test]
fn parity_1_full_pass() {
    let r = safer::check(&passing_eval());
    assert_eq!(r.failures, 0, "{:#?}", r.lines);
    assert_eq!(r.lines.last().unwrap(), "0 assertion failure(s)");
}

#[test]
fn parity_2_skipped_rows_degrade_without_failing() {
    let mut v = passing_eval();
    let rows = rows_mut(&mut v);
    rows[9] = json!({"kind":"rust_parity","skipped":"rust wasm32 toolchain/artifact unavailable"});
    rows[10] = json!({"kind":"buffer_isolation","skipped":"buffer_abi.zig artifact unavailable"});
    let r = safer::check(&v);
    assert_eq!(r.failures, 0, "{:#?}", r.lines);
    assert!(r.lines.iter().any(|l| l.contains("rust_parity skipped (rust wasm32 toolchain/artifact unavailable)")));
}

#[test]
fn parity_3_vacuous_eval_fails() {
    // Fast traps everywhere: nothing discriminates and no silent case was seen.
    let mut v = passing_eval();
    for row in rows_mut(&mut v).iter_mut().take(3) {
        row["fast_trap"] = json!("yes");
    }
    let r = safer::check(&v);
    assert_eq!(r.failures, 4, "{:#?}", r.lines);
    assert!(
        r.lines
            .iter()
            .any(|l| l == "ASSERT-FAIL: NO silent-corruption case was exercised — eval is vacuous")
    );
}

#[test]
fn parity_4_wrong_values_and_missing_rows_fail() {
    let mut v = passing_eval();
    let rows = rows_mut(&mut v);
    rows[0]["fast_out"] = json!("0"); // wrong silent value
    rows[6]["fast_out"] = json!(42); // a number, not the string "42"
    rows[7]["low_fuel_trap"] = json!("no"); // liveness not shown
    rows.remove(10); // no buffer_isolation row
    let r = safer::check(&v);
    assert_eq!(r.failures, 4, "{:#?}", r.lines);
    for want in [
        "ASSERT-FAIL: crash_oob: ReleaseFast wrong-value mismatch: expected 195948557, got \"0\"",
        "ASSERT-FAIL: no buffer_isolation row",
    ] {
        assert!(
            r.lines.iter().any(|l| l == want),
            "missing {want:?} in {:#?}",
            r.lines
        );
    }
}

#[test]
fn malformed_input_fails() {
    assert_eq!(safer::check(&json!({"no_rows": []})).failures, 1);
    assert!(safer::check(&json!({"rows": []})).failures > 0);
}

// ── The binaries' exit codes ───────────────────────────────────────────────

fn run(bin: &str, args: &[&str], stdin: &str) -> i32 {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let mut child = Command::new(bin)
        .args(args)
        .current_dir(repo())
        .env("SNIF_REPO", repo())
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(stdin.as_bytes())
        .unwrap();
    child.wait().unwrap().code().unwrap()
}

#[test]
fn assert_safer_exit_codes() {
    let bin = env!("CARGO_BIN_EXE_assert-safer");
    assert_eq!(run(bin, &[], &passing_eval().to_string()), 0);
    let mut bad = passing_eval();
    rows_mut(&mut bad)[3]["fast_trap"] = json!("no");
    assert_eq!(run(bin, &[], &bad.to_string()), 1);
    assert_eq!(run(bin, &[], "not json"), 1);
    assert_eq!(run(bin, &[], ""), 1);
}

#[test]
fn abi_conformance_exit_codes() {
    let bin = env!("CARGO_BIN_EXE_abi-conformance");
    let dir = std::env::temp_dir().join(format!("snif-gates-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Checked against the safe_nif model (8 specs): a module with one of them.
    let partial = dir.join("partial.wasm");
    std::fs::write(
        &partial,
        wat::parse_str(r#"(module (func (export "still_alive") (result i32) i32.const 42))"#)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(run(bin, &[partial.to_str().unwrap()], ""), 1);
    let missing = dir.join("missing.wasm");
    assert_eq!(run(bin, &[missing.to_str().unwrap()], ""), 1);
    assert_eq!(run(bin, &["a", "b"], ""), 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

// ── More model-reading edges ───────────────────────────────────────────────

#[test]
fn only_whole_word_constructor_uses_count() {
    // Prefixed or suffixed identifiers (letters, `_`, `'`) are other names.
    let text = "a = xMkWasmSig \"p\" [] []\nb = MkWasmSig_x \"q\" [] []\nc = MkWasmSig' \"r\" [] []\n\
                d = _MkWasmSig \"s\" [] []\ne = MkWasmSig \"ok\" [F64] [F64]\n";
    let m = model::parse(text, "MkWasmSig", Format::Multi).unwrap();
    assert_eq!(m.len(), 1);
    assert_eq!(
        (m[0].name.as_slice(), m[0].params.as_slice()),
        (&b"ok"[..], &[F64][..])
    );
}

#[test]
fn errors_name_the_line_and_reject_odd_names() {
    let text = "-- header\n\nok = MkWasmSig \"a\" [] []\nbad = MkWasmSig \"b\" [X] []\n";
    let err = model::parse(text, "MkWasmSig", Format::Multi)
        .err()
        .unwrap();
    assert!(err.starts_with("line 4: "), "{err}");
    for name in ["", "a\\\"b", "a\nb"] {
        let t = format!("s = MkWasmSig \"{name}\" [] []\n");
        assert!(
            model::parse(&t, "MkWasmSig", Format::Multi).is_err(),
            "accepted name {name:?}"
        );
    }
}

#[test]
fn f64_round_trips_through_wasm() {
    let x = module(r#"(module (func (export "h") (param f64 i64) (result f64) local.get 0))"#);
    assert_eq!(
        (x[0].params.as_slice(), x[0].results.as_slice()),
        (&[F64, I64][..], &[F64][..])
    );
    assert_eq!(valtype::render(&[I32, I64, F32, F64]), "(i32 i64 f32 f64)");
    assert_eq!(valtype::name(0x40), "?");
}

// ── More assert-safer cases (Python truthiness, each check's failure) ──────

#[test]
fn python_truthiness_of_high_fuel_out() {
    for (value, holds) in [
        (json!("6765"), true),
        (json!(6765), true),
        (json!(true), true),
        (json!([1]), true),
        (json!({"a": 1}), true),
        (json!(""), false),
        (json!(0), false),
        (json!(0.0), false),
        (json!(false), false),
        (json!([]), false),
        (json!({}), false),
        (Value::Null, false),
    ] {
        let mut v = passing_eval();
        rows_mut(&mut v)[7]["high_fuel_out"] = value.clone();
        assert_eq!(
            safer::check(&v).failures == 0,
            holds,
            "high_fuel_out = {value}"
        );
    }
    let mut v = passing_eval();
    rows_mut(&mut v)[7]
        .as_object_mut()
        .unwrap()
        .remove("high_fuel_out");
    assert_eq!(safer::check(&v).failures, 1);
}

#[test]
fn an_empty_skip_reason_is_not_a_skip() {
    // `skipped: ""` is falsy in Python, so the row is checked as a real one.
    let mut v = passing_eval();
    rows_mut(&mut v)[9] = json!({"kind":"rust_parity","skipped":""});
    rows_mut(&mut v)[10] = json!({"kind":"buffer_isolation","skipped":""});
    assert_eq!(safer::check(&v).failures, 4);
}

#[test]
fn each_parity_and_isolation_check_can_fail() {
    for (row, key, value) in [
        (9, "buffer_abi_exports", "no"),
        (9, "crash_overflow_trap", "no"),
        (9, "crash_panic_trap", "no"),
        (9, "fibonacci10", "54"),
        (10, "trap", "no"),
        (3, "safe_trap", "no"),
        (0, "safe_trap", "no"),
        (6, "safe_out", "41"),
    ] {
        let mut v = passing_eval();
        rows_mut(&mut v)[row][key] = json!(value);
        assert_eq!(safer::check(&v).failures, 1, "{key} = {value} in row {row}");
    }
}

// ── The abi-conformance binary end to end, without Zig ─────────────────────

/// A module exporting exactly `specs`, each body `unreachable`.
fn module_for(specs: &[Spec]) -> Vec<u8> {
    let mut wat = String::from("(module (memory (export \"memory\") 1)");
    for s in specs {
        let ty = |c: &[u8]| {
            c.iter()
                .map(|&t| valtype::name(t))
                .collect::<Vec<_>>()
                .join(" ")
        };
        write!(
            wat,
            " (func (export \"{}\") (param {}) (result {}) unreachable)",
            String::from_utf8_lossy(&s.name),
            ty(&s.params),
            ty(&s.results)
        )
        .unwrap();
    }
    wat.push(')');
    wat::parse_str(&wat).unwrap()
}

#[test]
fn guest_envelope_rejects_imports_and_unexpected_globals() {
    use wasm::Toolchain::{Rust, Zig};
    let inspect =
        |wat: &str, toolchain| wasm::guest_exports(&wat::parse_str(wat).unwrap(), toolchain);
    let memory = r#"(memory (export "memory") 1)"#;
    let globals = r#"(global (export "__heap_base") i32 (i32.const 1))
                      (global (export "__data_end") i32 (i32.const 1))"#;
    let module = format!("(module {memory} {globals})");
    assert!(inspect(&module, Rust).unwrap().is_empty());
    assert!(inspect(&module, Zig).unwrap().iter().all(|e| !e.decoded));
    for bad in [
        module.replace("i32 (i32.const", "(mut i32) (i32.const"),
        module.replace("i32", "i64"),
        module.replace(memory, ""),
        module.replace(memory, r#"(memory (export "memory") 1 1 shared)"#),
        format!(r#"(module (import "host" "read" (func)) {memory})"#),
    ] {
        assert!(inspect(&bad, Rust).is_err(), "accepted {bad}");
    }
    let extra = module.replace("__heap_base", "unexpected");
    assert!(!inspect(&extra, Rust).unwrap()[0].decoded);
}

/// A scratch repository with the real models and wasm built to match them.
fn scratch_repo(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("snif-gates-{tag}-{}", std::process::id()));
    let abi = dir.join("verification/proofs/idris2/ABI");
    std::fs::create_dir_all(&abi).unwrap();
    for (file, ctor, fmt, out) in [
        (
            "Foreign.idr",
            "MkWasmFuncSpec",
            Format::Single,
            "priv/safe_nif_ReleaseSafe.wasm",
        ),
        (
            "BufferAbi.idr",
            "MkWasmSig",
            Format::Multi,
            "zig/buffer_abi_build/buffer_abi_ReleaseSafe.wasm",
        ),
        (
            "BurbleFFT.idr",
            "MkWasmSig",
            Format::Multi,
            "priv/burble_fft_ReleaseSafe.wasm",
        ),
        (
            "RustDemo.idr",
            "MkWasmSig",
            Format::Multi,
            "rust/target/wasm32-unknown-unknown/release/demo_guest.wasm",
        ),
        (
            "RustStandalone.idr",
            "MkWasmSig",
            Format::Multi,
            "rust-guest/target/wasm32-unknown-unknown/release/rust_guest.wasm",
        ),
    ] {
        std::fs::create_dir_all(dir.join(out).parent().unwrap()).unwrap();
        let text =
            std::fs::read_to_string(repo().join("verification/proofs/idris2/ABI").join(file))
                .unwrap();
        std::fs::write(abi.join(file), &text).unwrap();
        let specs = model::parse(&text, ctor, fmt).unwrap();
        std::fs::write(dir.join(out), module_for(&specs)).unwrap();
    }
    dir
}

fn run_in(dir: &std::path::Path, args: &[&str]) -> (i32, String) {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_abi-conformance"))
        .args(args)
        .env("SNIF_REPO", dir)
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8(out.stdout).unwrap(),
    )
}

#[test]
fn abi_conformance_end_to_end() {
    let dir = scratch_repo("e2e");
    let (code, out) = run_in(&dir, &[]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains(
            "PASS: all 5 guest(s) conform (34 ABI specs verified against built artifacts)"
        ),
        "{out}"
    );

    // One path is matched to its own guest: the buffer module passes against
    // the buffer model, and would fail against safe_nif's.
    let buffer = dir.join("zig/buffer_abi_build/buffer_abi_ReleaseSafe.wasm");
    let (code, out) = run_in(&dir, &[buffer.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("[buffer_abi]"), "{out}");
    let copy = dir.join("elsewhere.wasm");
    std::fs::copy(&buffer, &copy).unwrap();
    assert_eq!(
        run_in(&dir, &[copy.to_str().unwrap()]).0,
        1,
        "an unknown path is checked against safe_nif"
    );

    // A scalar demo guest in the FFT slot must fail, even with a liveness probe.
    let fft = dir.join("priv/burble_fft_ReleaseSafe.wasm");
    let original = std::fs::read(&fft).unwrap();
    std::fs::copy(dir.join("priv/safe_nif_ReleaseSafe.wasm"), &fft).unwrap();
    assert_eq!(run_in(&dir, &[]).0, 1);
    std::fs::write(fft, original).unwrap();

    // The two Rust binaries have different export sets, even though both use rust-lld.
    let demo = dir.join("rust/target/wasm32-unknown-unknown/release/demo_guest.wasm");
    let standalone = dir.join("rust-guest/target/wasm32-unknown-unknown/release/rust_guest.wasm");
    let original = std::fs::read(&demo).unwrap();
    std::fs::copy(&standalone, &demo).unwrap();
    assert_eq!(run_in(&dir, &[]).0, 1);
    std::fs::write(demo, original).unwrap();

    // Drift in one guest fails the whole run.
    std::fs::write(
        dir.join("priv/safe_nif_ReleaseSafe.wasm"),
        module_for(&[spec("still_alive", &[], &[I32])]),
    )
    .unwrap();
    assert_eq!(run_in(&dir, &[]).0, 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn abi_conformance_needs_the_repository() {
    let dir = std::env::temp_dir().join(format!("snif-gates-empty-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    assert_eq!(run_in(&dir, &[]).0, 1);
    std::fs::remove_dir_all(&dir).unwrap();
}
