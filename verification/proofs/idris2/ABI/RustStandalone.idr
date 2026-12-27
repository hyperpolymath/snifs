-- SPDX-License-Identifier: MPL-2.0
-- The single-crate experiment exposes four functions and no deallocator.
module ABI.RustStandalone

import ABI.Layout
import ABI.BufferAbi
import ABI.Foreign
import ABI.RustSignatures

%default total

public export
standaloneExports : List WasmSig
standaloneExports =
  [ MkWasmSig "checked_add_i32" [I32, I32] [I32]
  , MkWasmSig "snif_alloc" [I32] [I32]
  , MkWasmSig "sum_f32" [I32, I32] [F32]
  , MkWasmSig "still_alive" [] [I32]
  ]

export
standaloneMatchesZig :
  RustStandalone.standaloneExports =
    [ renamed "checked_add_i32" (scalarSignature Foreign.specCheckedAdd)
    , BufferAbi.specSnifAlloc, BufferAbi.specSumF32, BufferAbi.specStillAlive
    ]
standaloneMatchesZig = Refl
