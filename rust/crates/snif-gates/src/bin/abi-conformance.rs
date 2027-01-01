// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// abi-conformance — gap-1 (interface) drift gate, MULTI-GUEST.
//
// The Idris2 proofs verify a MODEL of each guest's ABI. This gate checks that
// the model matches the ACTUAL built artifact: for each guest it reads the
// specs from the Idris2 source and the exports and signatures from the built
// .wasm, and fails if they differ in any way: a missing export, an extra
// export, a different parameter or result type, an undecodable signature, an
// unparsed spec, or a duplicate name.
//
// Scope: the INTERFACE only (names and types), not behaviour (GAP-1b).
//
// Usage (from the repository root, or with SNIF_REPO set to it):
//   abi-conformance            check every guest in the manifest
//   abi-conformance PATH.wasm  check one wasm (matched to a guest by path,
//                              else against the safe_nif model)
// Exit 0 = every checked artifact conforms; 1 = anything else.

use snif_gates::{model, report, wasm};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

struct Guest {
    name: &'static str,
    wasm: &'static str,
    model: &'static str,
    ctor: &'static str,
    fmt: model::Format,
    toolchain: wasm::Toolchain,
}

const GUESTS: [Guest; 5] = [
    Guest {
        name: "safe_nif",
        wasm: "priv/safe_nif_ReleaseSafe.wasm",
        model: "verification/proofs/idris2/ABI/Foreign.idr",
        ctor: "MkWasmFuncSpec",
        fmt: model::Format::Single,
        toolchain: wasm::Toolchain::Zig,
    },
    Guest {
        name: "buffer_abi",
        wasm: "zig/buffer_abi_build/buffer_abi_ReleaseSafe.wasm",
        model: "verification/proofs/idris2/ABI/BufferAbi.idr",
        ctor: "MkWasmSig",
        fmt: model::Format::Multi,
        toolchain: wasm::Toolchain::Zig,
    },
    Guest {
        name: "burble_fft",
        wasm: "priv/burble_fft_ReleaseSafe.wasm",
        model: "verification/proofs/idris2/ABI/BurbleFFT.idr",
        ctor: "MkWasmSig",
        fmt: model::Format::Multi,
        toolchain: wasm::Toolchain::Zig,
    },
    Guest {
        name: "demo_guest",
        wasm: "rust/target/wasm32-unknown-unknown/release/demo_guest.wasm",
        model: "verification/proofs/idris2/ABI/RustDemo.idr",
        ctor: "MkWasmSig",
        fmt: model::Format::Multi,
        toolchain: wasm::Toolchain::Rust,
    },
    Guest {
        name: "rust_guest",
        wasm: "rust-guest/target/wasm32-unknown-unknown/release/rust_guest.wasm",
        model: "verification/proofs/idris2/ABI/RustStandalone.idr",
        ctor: "MkWasmSig",
        fmt: model::Format::Multi,
        toolchain: wasm::Toolchain::Rust,
    },
];

fn check(repo: &Path, g: &Guest, wasm_path: &Path) -> Result<usize, ()> {
    let model_path = repo.join(g.model);
    let fatal = |m: String| {
        eprintln!("FATAL [{}]: {m}", g.name);
    };
    let bytes = std::fs::read(wasm_path).map_err(|e| {
        fatal(format!(
            "wasm not readable: {} ({e}) (run `just abi-conformance` to rebuild all guests)",
            wasm_path.display()
        ));
    })?;
    let text = std::fs::read_to_string(&model_path).map_err(|e| {
        fatal(format!(
            "model not readable: {} ({e})",
            model_path.display()
        ));
    })?;
    let specs =
        model::parse(&text, g.ctor, g.fmt).map_err(|e| fatal(format!("{}: {e}", g.model)))?;
    if specs.is_empty() {
        fatal(format!("no specs found in {}", g.model));
        return Err(());
    }
    let exports = wasm::guest_exports(&bytes, g.toolchain)
        .map_err(|e| fatal(format!("{}: {e}", wasm_path.display())))?;

    println!(
        "== ABI conformance [{}]: {} vs {} ({} specs) ==",
        g.name,
        wasm_path.display(),
        g.model,
        specs.len()
    );
    let out = report::check(&specs, &exports);
    for p in &out.passed {
        println!("  ok   {p}");
    }
    if out.ok {
        println!(
            "PASS [{}]: all {} verified ABI specs conform, no other functions\n",
            g.name,
            specs.len()
        );
        Ok(specs.len())
    } else {
        eprintln!(
            "\nDRIFT [{}] — the built artifact does not match the verified ABI model:",
            g.name
        );
        for f in &out.failures {
            eprintln!("  FAIL {f}");
        }
        eprintln!(
            "{} conformance failure(s) for {}\n",
            out.failures.len(),
            g.name
        );
        Err(())
    }
}

fn main() -> ExitCode {
    let repo = std::env::var_os("SNIF_REPO").map_or_else(|| PathBuf::from("."), PathBuf::from);
    if !repo.join("verification/proofs/idris2/ABI").is_dir() {
        eprintln!("FATAL: run from the repository root, or set SNIF_REPO to it");
        return ExitCode::FAILURE;
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [one] = args.as_slice() {
        let target = PathBuf::from(one);
        let canon = |p: &Path| std::fs::canonicalize(p).ok();
        let g = GUESTS
            .iter()
            .find(|g| {
                canon(&repo.join(g.wasm)).is_some() && canon(&repo.join(g.wasm)) == canon(&target)
            })
            .unwrap_or(&GUESTS[0]);
        return if check(&repo, g, &target).is_ok() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    if !args.is_empty() {
        eprintln!("usage: abi-conformance [PATH.wasm]");
        return ExitCode::FAILURE;
    }
    let mut ok = true;
    let mut total = 0;
    for g in &GUESTS {
        match check(&repo, g, &repo.join(g.wasm)) {
            Ok(n) => total += n,
            Err(()) => ok = false,
        }
    }
    if ok {
        println!(
            "PASS: all {} guest(s) conform ({total} ABI specs verified against built artifacts)",
            GUESTS.len()
        );
        ExitCode::SUCCESS
    } else {
        eprintln!("FAIL: at least one guest drifted from its verified ABI model");
        ExitCode::FAILURE
    }
}
