// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// assert-safer — the discriminating assertions over snif_eval.sh output.
// Usage:  benches/snif_eval.sh | assert-safer
// Exit 0 = all assertions hold; 1 = an assertion failed or the input is not
// the eval's JSON.

use std::io::Read;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut input = String::new();
    if let Err(e) = std::io::stdin().read_to_string(&mut input) {
        eprintln!("ASSERT-FAIL: cannot read stdin: {e}");
        return ExitCode::FAILURE;
    }
    let data: serde_json::Value = match serde_json::from_str(&input) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ASSERT-FAIL: stdin is not JSON: {e}");
            return ExitCode::FAILURE;
        }
    };
    let report = snif_gates::safer::check(&data);
    for line in &report.lines {
        eprintln!("{line}");
    }
    if report.failures == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
