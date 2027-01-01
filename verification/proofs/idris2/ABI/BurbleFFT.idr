-- SPDX-License-Identifier: MPL-2.0
-- ABI-7b. Function signatures only. The wasm32 address and complex count
-- both lower to I32. These records say nothing about the actual addresses,
-- buffer contents, instance lifetime or numerical behaviour.
module ABI.BurbleFFT

import ABI.Layout
import ABI.BufferAbi
import Data.List

%default total

public export
fftExports : List WasmSig
fftExports =
  [ MkWasmSig "fft_buffer_ptr" [] [I32]
  , MkWasmSig "fft" [I32, I32] []
  , MkWasmSig "ifft" [I32, I32] []
  , MkWasmSig "crash_oob_fft" [] [I32]
  , MkWasmSig "still_alive" [] [I32]
  , MkWasmSig "test_constant" [] [F32]
  ]

export
fftExportCount : length BurbleFFT.fftExports = 6
fftExportCount = Refl

export
fftParameters :
  map WasmSig.paramTypes BurbleFFT.fftExports =
    [[], [I32, I32], [I32, I32], [], [], []]
fftParameters = Refl

export
fftResults :
  map WasmSig.resultTypes BurbleFFT.fftExports =
    [[I32], [], [], [I32], [I32], [F32]]
fftResults = Refl

export
fftNames :
  map WasmSig.funcName BurbleFFT.fftExports =
    ["fft_buffer_ptr", "fft", "ifft", "crash_oob_fft", "still_alive", "test_constant"]
fftNames = Refl
