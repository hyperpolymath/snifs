# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
defmodule SnifBufferAbiTest do
  @moduledoc """
  The Zig buffer guest (zig/src/buffer_abi.zig) against the ABI-6 region
  contract (verification/proofs/idris2/ABI/Region.idr): a (ptr,len) request is
  honoured only inside one live block, 4-aligned, not lent; anything else traps,
  in BOTH build modes.

  Regression test for the probe of 2026-12-01
  (verification/receipts/2026-12-01-abi-6/zig-probe.txt): before the fix the
  guest returned a neighbour's data past a block, stale data after free, and 0
  at a never-allocated address, instead of trapping.

  Runs the guest directly on Wasmex (Wasmtime), one fresh instance per test.
  Needs `zig/buffer_abi_build/buffer_abi_Release{Safe,Fast}.wasm`
  (`just build-buffer-abi`).
  """
  use ExUnit.Case, async: true

  @dir Path.join([__DIR__, "..", "..", "zig", "buffer_abi_build"])
  @arena_bytes 1_048_576
  @max_live 64

  defp start(mode) do
    path = Path.join(@dir, "buffer_abi_#{mode}.wasm")

    bytes =
      case File.read(path) do
        {:ok, b} -> b
        {:error, r} -> raise "missing #{path} (#{inspect(r)}) — run `just build-buffer-abi`"
      end

    {:ok, pid} = Wasmex.start_link(%{bytes: bytes})
    {:ok, store} = Wasmex.store(pid)
    {:ok, mem} = Wasmex.memory(pid)
    %{pid: pid, store: store, mem: mem}
  end

  defp call(g, fun, args), do: Wasmex.call_function(g.pid, fun, args)

  defp alloc(g, bytes) do
    {:ok, [ptr]} = call(g, "snif_alloc", [bytes])
    ptr
  end

  defp write(g, ptr, floats) do
    bin = for f <- floats, into: <<>>, do: <<f::float-32-little>>
    :ok = Wasmex.Memory.write_binary(g.store, g.mem, ptr, bin)
  end

  defp read(g, ptr, n) do
    bin = Wasmex.Memory.read_binary(g.store, g.mem, ptr, n * 4)
    for <<f::float-32-little <- bin>>, do: f
  end

  defp traps?(result), do: match?({:error, _}, result)

  for mode <- ["ReleaseSafe", "ReleaseFast"] do
    describe mode do
      test "a request inside one live block is honoured" do
        g = start(unquote(mode))
        a = alloc(g, 8)
        write(g, a, [1.0, 2.0])
        assert {:ok, [3.0]} = call(g, "sum_f32", [a, 2])
        assert {:ok, []} = call(g, "scale_f32", [a, 2, 10.0])
        assert read(g, a, 2) == [10.0, 20.0]
      end

      test "an empty request touches no memory" do
        g = start(unquote(mode))
        assert {:ok, [+0.0]} = call(g, "sum_f32", [0, 0])
        assert {:ok, []} = call(g, "scale_f32", [0, 0, 2.0])
      end

      test "a range past its block, into the neighbour, traps" do
        g = start(unquote(mode))
        a = alloc(g, 8)
        b = alloc(g, 8)
        write(g, a, [1.0, 2.0])
        write(g, b, [100.0, 200.0])
        n = div(b - a, 4) + 2
        assert traps?(call(g, "sum_f32", [a, n]))
        assert traps?(call(g, "scale_f32", [a, n, 0.0]))
        # The neighbour is untouched by the refused write.
        assert read(g, b, 2) == [100.0, 200.0]
      end

      test "an unaligned pointer traps" do
        g = start(unquote(mode))
        a = alloc(g, 8)
        assert traps?(call(g, "sum_f32", [a + 2, 1]))
      end

      test "a freed block traps, even when its bytes are not reclaimed" do
        g = start(unquote(mode))
        a = alloc(g, 8)
        b = alloc(g, 8)
        write(g, a, [1.0, 2.0])
        # a is not the most recent block: the arena cannot reclaim it, but the
        # table no longer lends it.
        :ok = elem(call(g, "snif_dealloc", [a, 8]), 0)
        assert traps?(call(g, "sum_f32", [a, 2]))
        :ok = elem(call(g, "snif_dealloc", [b, 8]), 0)
        assert traps?(call(g, "sum_f32", [b, 2]))
      end

      test "a never-allocated address traps" do
        g = start(unquote(mode))
        _ = alloc(g, 8)
        assert traps?(call(g, "sum_f32", [4, 1]))
        assert traps?(call(g, "sum_f32", [1_000_000_000, 4]))
      end

      test "a mismatched free is ignored" do
        g = start(unquote(mode))
        a = alloc(g, 8)
        write(g, a, [1.0, 2.0])
        {:ok, []} = call(g, "snif_dealloc", [a, 16])
        {:ok, []} = call(g, "snif_dealloc", [a + 4, 4])
        assert {:ok, [3.0]} = call(g, "sum_f32", [a, 2])
      end

      test "the allocator returns 0 instead of overflowing or overfilling" do
        g = start(unquote(mode))
        assert {:ok, [0]} = call(g, "snif_alloc", [0])
        assert {:ok, [0]} = call(g, "snif_alloc", [@arena_bytes + 1])
        # 0xFFFF_FFF0 as a wasm i32 (Wasmex takes i32 arguments signed).
        assert {:ok, [0]} = call(g, "snif_alloc", [-16])
        ptrs = for _ <- 1..@max_live, do: alloc(g, 4)
        assert Enum.all?(ptrs, &(&1 != 0))
        assert {:ok, [0]} = call(g, "snif_alloc", [4]), "the table is full"
        {:ok, []} = call(g, "snif_reset", [])
        assert alloc(g, 4) != 0
      end

      test "a later allocation never overlaps a live block" do
        g = start(unquote(mode))
        a = alloc(g, 16)
        b = alloc(g, 16)
        c = alloc(g, 16)
        write(g, b, [7.0, 8.0])
        # Free the most recent block, then the first one (at the arena start).
        {:ok, []} = call(g, "snif_dealloc", [c, 16])
        {:ok, []} = call(g, "snif_dealloc", [a, 16])
        d = alloc(g, 32)
        assert d >= b + 16 or d + 32 <= b, "new block #{d} overlaps live block #{b}"
        assert {:ok, []} = call(g, "scale_f32", [d, 8, 0.0])
        assert read(g, b, 2) == [7.0, 8.0]
      end

      test "reset forgets every block" do
        g = start(unquote(mode))
        a = alloc(g, 8)
        {:ok, []} = call(g, "snif_reset", [])
        assert traps?(call(g, "sum_f32", [a, 2]))
      end

      test "the guest survives every refused request" do
        g = start(unquote(mode))
        assert traps?(call(g, "sum_f32", [4, 1]))
        assert {:ok, [1]} = call(g, "still_alive", [])
      end
    end
  end
end
