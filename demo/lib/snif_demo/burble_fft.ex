# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
defmodule SnifDemo.BurbleFFT do
  @moduledoc """
  Forward and inverse transforms on interleaved `[re0, im0, re1, im1, ...]`.
  Each call uses a fresh instance of the ReleaseSafe Burble guest. Supply
  a power of two from 1 through 4096 complex samples. Both directions
  return `{:ok, interleaved_floats}` or `{:error, reason}`.
  """

  @max_samples 4096
  @scratch_bytes 8 * @max_samples
  @max_f32 3.4028234663852886e38

  def fft(path, signal), do: transform(path, "fft", signal)
  def ifft(path, spectrum), do: transform(path, "ifft", spectrum)

  defp transform(path, fun, values)
       when is_list(values) and length(values) in 2..(2 * @max_samples)//1 and
              rem(length(values), 2) == 0 do
    n = div(length(values), 2)

    cond do
      Bitwise.band(n, n - 1) != 0 ->
        {:error, :invalid_length}

      not Enum.all?(values, &(is_number(&1) and abs(&1) <= @max_f32)) ->
        {:error, :invalid_sample}

      true ->
        input = for x <- values, into: <<>>, do: <<x::float-32-little>>
        with_guest(path, &run(&1, fun, input, n))
    end
  end

  defp transform(_, _, _), do: {:error, :invalid_length}

  defp with_guest(path, action) do
    with {:ok, bytes} <- File.read(path),
         {:ok, pid} <- Wasmex.start_link(%{bytes: bytes}) do
      try do
        action.(pid)
      after
        GenServer.stop(pid, :normal)
      end
    end
  end

  defp run(pid, fun, input, n) do
    with {:ok, store} <- Wasmex.store(pid),
         {:ok, mem} <- Wasmex.memory(pid),
         {:ok, [ptr]} <- Wasmex.call_function(pid, "fft_buffer_ptr", []),
         size when is_integer(size) <- Wasmex.Memory.size(store, mem),
         true <- is_integer(ptr) and ptr > 0 and rem(ptr, 4) == 0 and ptr + @scratch_bytes <= size,
         :ok <- Wasmex.Memory.write_binary(store, mem, ptr, input),
         {:ok, []} <- Wasmex.call_function(pid, fun, [ptr, n]),
         output when is_binary(output) <- Wasmex.Memory.read_binary(store, mem, ptr, 8 * n) do
      # BEAM float matches skip NaN and infinity. Reject any incomplete result.
      values = for <<x::float-32-little <- output>>, do: x

      if length(values) == 2 * n, do: {:ok, values}, else: {:error, :invalid_result}
    else
      {:error, _} = error -> error
      false -> {:error, :invalid_buffer}
      _ -> {:error, :invalid_guest}
    end
  end

  @doc "Exercise the guest's deliberate bounds trap, then probe the same instance."
  def test_crash_isolation(path) do
    with_guest(path, fn pid ->
      with true <- Wasmex.function_exists(pid, "crash_oob_fft"),
           {:error, reason} <- Wasmex.call_function(pid, "crash_oob_fft", []),
           {:ok, [42]} <- Wasmex.call_function(pid, "still_alive", []) do
        {:error, :crash_isolated, reason: reason}
      else
        false -> {:error, :missing_crash_probe}
        {:error, _} = error -> error
        _ -> {:error, :isolation_failed}
      end
    end)
  end
end
