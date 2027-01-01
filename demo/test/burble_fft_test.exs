# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
defmodule BurbleFFTTest do
  use ExUnit.Case, async: true
  alias SnifDemo.BurbleFFT

  @wasm Path.expand("../../priv/burble_fft_ReleaseSafe.wasm", __DIR__)

  defp assert_close(actual, expected) do
    assert length(actual) == length(expected)

    for {got, want} <- Enum.zip(actual, expected) do
      assert_in_delta got, want, 1.0e-5
    end
  end

  test "a shifted impulse fixes the forward sign and frequency order" do
    assert {:ok, bins} = BurbleFFT.fft(@wasm, [0, 0, 1, 0, 0, 0, 0, 0])
    assert_close(bins, [1, 0, 0, -1, -1, 0, 0, 1])
  end

  test "inverse scales a constant imaginary spectrum to one impulse" do
    assert {:ok, signal} = BurbleFFT.ifft(@wasm, [0, 2, 0, 2, 0, 2, 0, 2])
    assert_close(signal, [0, 2, 0, 0, 0, 0, 0, 0])
  end

  test "complex data round-trips through two fresh instances" do
    signal = [1.0, -2.5, 0, 1, 2, 3, -1, -1, 0.5, 0, 1, 0, 0, 0, -2, 4]
    assert {:ok, bins} = BurbleFFT.fft(@wasm, signal)
    assert {:ok, restored} = BurbleFFT.ifft(@wasm, bins)
    assert_close(restored, signal)
  end

  test "both ends of the supported range are usable" do
    assert {:ok, [2.0, -3.0]} = BurbleFFT.fft(@wasm, [2, -3])
    impulse = [1, 0 | List.duplicate(0, 8190)]
    assert {:ok, bins} = BurbleFFT.fft(@wasm, impulse)
    assert bins == List.flatten(List.duplicate([1.0, 0.0], 4096))
    assert {:ok, restored} = BurbleFFT.ifft(@wasm, bins)
    assert_close(restored, impulse)
  end

  test "host rejects bad lengths and samples before loading any module" do
    for fun <- [&BurbleFFT.fft/2, &BurbleFFT.ifft/2] do
      for input <- [[], [1], [0, 0, 1], List.duplicate(0, 6), List.duplicate(0, 16_384)] do
        assert {:error, :invalid_length} = fun.("missing.wasm", input)
      end

      assert {:error, :invalid_sample} = fun.("missing.wasm", [:oops, 0])
      assert {:error, :invalid_sample} = fun.("missing.wasm", [0, 1.0e40])
    end
  end

  @tag :tmp_dir
  test "host requires an aligned nonzero address with room for all 32 KiB", %{tmp_dir: dir} do
    path = Path.join(dir, "bad-pointer.wasm")

    for address <- [0, -4, 2, 32_772] do
      wat = """
      (module
        (memory (export "memory") 1)
        (func (export "fft_buffer_ptr") (result i32) i32.const #{address})
        (func (export "fft") (param i32 i32) unreachable))
      """

      {:ok, bytes} = Wasmex.Wat.to_wasm(wat)
      File.write!(path, bytes)
      assert {:error, :invalid_buffer} = BurbleFFT.fft(path, [1, 0])
    end
  end

  test "guest traps bad pointers and lengths before changing scratch data" do
    {:ok, pid} = Wasmex.start_link(%{bytes: File.read!(@wasm)})

    try do
      {:ok, store} = Wasmex.store(pid)
      {:ok, mem} = Wasmex.memory(pid)
      {:ok, [ptr]} = Wasmex.call_function(pid, "fft_buffer_ptr", [])
      assert ptr > 0 and rem(ptr, 4) == 0
      sentinel = <<1.0::float-32-little, -2.0::float-32-little>>
      :ok = Wasmex.Memory.write_binary(store, mem, ptr, sentinel)

      for fun <- ["fft", "ifft"],
          args <- [[0, 1], [ptr + 2, 1], [ptr + 4, 1], [ptr, 0], [ptr, 3], [ptr, 8192], [ptr, -1]] do
        assert {:error, _} = Wasmex.call_function(pid, fun, args)
        assert Wasmex.Memory.read_binary(store, mem, ptr, 8) == sentinel
        assert {:ok, [42]} = Wasmex.call_function(pid, "still_alive", [])
      end
    after
      GenServer.stop(pid, :normal)
    end
  end

  test "the FFT bounds trap is isolated and the next transform succeeds" do
    assert {:error, :crash_isolated, reason: _} = BurbleFFT.test_crash_isolation(@wasm)
    assert {:ok, [1.0, +0.0]} = BurbleFFT.fft(@wasm, [1, 0])
  end

  test "a different guest cannot pass as an isolated FFT crash" do
    wrong = Path.expand("../../priv/safe_nif_ReleaseSafe.wasm", __DIR__)
    assert {:error, :missing_crash_probe} = BurbleFFT.test_crash_isolation(wrong)
  end
end
