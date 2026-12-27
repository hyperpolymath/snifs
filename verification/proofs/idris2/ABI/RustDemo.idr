-- SPDX-License-Identifier: MPL-2.0
-- The demo cdylib uses the Zig scalar and buffer calling conventions.
-- Equality here concerns WebAssembly signatures, including void returns.
-- Pointer ownership, numeric behaviour and compiler lowering are separate.
module ABI.RustDemo

import ABI.Layout
import ABI.BufferAbi
import ABI.Foreign
import ABI.RustSignatures

%default total

public export
demoExports : List WasmSig
demoExports =
  [ MkWasmSig "snif_alloc" [I32] [I32]
  , MkWasmSig "snif_dealloc" [I32, I32] []
  , MkWasmSig "sum_f32" [I32, I32] [F32]
  , MkWasmSig "scale_f32" [I32, I32, F32] []
  , MkWasmSig "fibonacci" [I32] [I64]
  , MkWasmSig "checked_add" [I32, I32] [I32]
  , MkWasmSig "crash_panic" [] [I32]
  , MkWasmSig "crash_overflow" [] [I32]
  , MkWasmSig "still_alive" [] [I32]
  ]

export
demoMatchesZig :
  RustDemo.demoExports =
    [ BufferAbi.specSnifAlloc, BufferAbi.specSnifDealloc
    , BufferAbi.specSumF32, BufferAbi.specScaleF32
    , scalarSignature Foreign.specFibonacci, scalarSignature Foreign.specCheckedAdd
    , scalarSignature Foreign.specCrashPanic, scalarSignature Foreign.specCrashOverflow
    , scalarSignature Foreign.specStillAlive
    ]
demoMatchesZig = Refl
