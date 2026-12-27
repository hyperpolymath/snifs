-- SPDX-License-Identifier: MPL-2.0
-- View a single-result Zig signature in the buffer ABI's list-of-results form.
module ABI.RustSignatures

import ABI.Layout
import ABI.BufferAbi
import ABI.Foreign

%default total

public export
scalarSignature : WasmFuncSpec -> WasmSig
scalarSignature (MkWasmFuncSpec name args result) = MkWasmSig name args [result]

public export
renamed : String -> WasmSig -> WasmSig
renamed name (MkWasmSig _ args results) = MkWasmSig name args results
