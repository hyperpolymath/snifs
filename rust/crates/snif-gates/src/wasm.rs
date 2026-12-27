// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// Reads the exports of a built .wasm and their signatures, straight from the
// binary. The module is validated first, and function signatures come from
// the validator's own type information (function index -> type), so imports,
// index-only exports and shared or reused type entries all resolve the same
// way. Fail closed: an export whose signature is not plain numeric values, or
// that is not a function, is reported undecoded and can never match a spec.
// Guest checks recognise the exported memory and the Rust linker's two
// immutable wasm32 address globals. Other non-function exports fail.

use crate::compare::Export;
use crate::valtype;
use wasmparser::{ExternalKind, Parser, Payload, ValType, Validator};

fn code(t: ValType) -> Option<u8> {
    match t {
        ValType::I32 => Some(valtype::I32),
        ValType::I64 => Some(valtype::I64),
        ValType::F32 => Some(valtype::F32),
        ValType::F64 => Some(valtype::F64),
        _ => None,
    }
}

/// Every export of `bytes` except the "memory" memory, in file order.
///
/// # Errors
///
/// The bytes are not a valid wasm module, or a section cannot be read.
pub fn exports(bytes: &[u8]) -> Result<Vec<Export>, String> {
    inspect(bytes, None)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Toolchain {
    Zig,
    Rust,
}

/// Check the freestanding wasm32 envelope as well as the function exports.
///
/// # Errors
///
/// Reject invalid modules, host imports, or missing/unusable linear memory.
pub fn guest_exports(bytes: &[u8], toolchain: Toolchain) -> Result<Vec<Export>, String> {
    inspect(bytes, Some(toolchain))
}

fn inspect(bytes: &[u8], guest: Option<Toolchain>) -> Result<Vec<Export>, String> {
    let types = Validator::new()
        .validate_all(bytes)
        .map_err(|e| format!("not a valid wasm module: {e}"))?;
    let types = types.as_ref();
    let mut out = Vec::new();
    let mut has_memory = false;
    for payload in Parser::new(0).parse_all(bytes) {
        let payload = payload.map_err(|e| format!("cannot read wasm: {e}"))?;
        if let Payload::ImportSection(imports) = &payload
            && guest.is_some()
            && imports.count() != 0
        {
            return Err("freestanding guests cannot import from the host".into());
        }
        let Payload::ExportSection(reader) = payload else {
            continue;
        };
        for export in reader {
            let export = export.map_err(|e| format!("cannot read export: {e}"))?;
            let name = export.name.as_bytes().to_vec();
            match export.kind {
                ExternalKind::Memory if export.name == "memory" => {
                    let memory = types.memory_at(export.index);
                    has_memory = !memory.memory64 && !memory.shared;
                }
                // rust-lld emits two address constants alongside the functions.
                // Keep mutable, non-i32 and unknown globals visible as failures.
                ExternalKind::Global
                    if guest == Some(Toolchain::Rust)
                        && matches!(export.name, "__data_end" | "__heap_base") =>
                {
                    let global = types.global_at(export.index);
                    if global.mutable || global.shared || global.content_type != ValType::I32 {
                        return Err(format!("invalid Rust linker global {}", export.name));
                    }
                }
                ExternalKind::Func => {
                    let id = types.core_function_at(export.index);
                    let sub = &types[id];
                    let sig = match &sub.composite_type.inner {
                        wasmparser::CompositeInnerType::Func(f) => {
                            let params: Option<Vec<u8>> =
                                f.params().iter().map(|&t| code(t)).collect();
                            let results: Option<Vec<u8>> =
                                f.results().iter().map(|&t| code(t)).collect();
                            params.zip(results)
                        }
                        _ => None,
                    };
                    out.push(match sig {
                        Some((params, results)) => Export {
                            name,
                            decoded: true,
                            params,
                            results,
                        },
                        None => Export {
                            name,
                            decoded: false,
                            params: Vec::new(),
                            results: Vec::new(),
                        },
                    });
                }
                _ => out.push(Export {
                    name,
                    decoded: false,
                    params: Vec::new(),
                    results: Vec::new(),
                }),
            }
        }
    }
    if guest.is_some() && !has_memory {
        return Err("guest must export an unshared wasm32 memory named memory".into());
    }
    Ok(out)
}
