# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
defmodule SnifRustGuestTest do
  @moduledoc """
  Host-side Buffer ABI tests for the Rust guest (`SnifDemo.RustGuest`).

  The load-bearing case is allocation failure (MODEL-1 residual, gap card A4):
  when `snif_alloc` returns 0 for a non-empty request, the host must report a
  distinct `{:error, {:alloc_failed, bytes}}`, never a value. Before this test
  existed, `sum_f32/2` returned the unmatched `{:ok, [0]}` from its `with`
  clause, which reads as "the sum is 0".

  Needs `rust/target/wasm32-unknown-unknown/release/demo_guest.wasm`
  (`just build-rust-guest`).
  """
  use ExUnit.Case, async: false

  alias SnifDemo.RustGuest

  # The guest's bump arena is 1 MiB (rust/crates/demo-guest/src/lib.rs), so a
  # request for more than 1 MiB of f32 data cannot be allocated.
  @arena_bytes 1_048_576

  setup_all do
    case RustGuest.wasm_bytes() do
      {:ok, _} ->
        :ok

      {:error, reason} ->
        raise "missing Rust guest wasm (#{inspect(reason)}) — run `just build-rust-guest` first"
    end

    case Process.whereis(Module.concat(Snif.Pool, RustGuest)) do
      nil -> start_supervised!({Snif.Pool, guest_mod: RustGuest})
      _pid -> :ok
    end

    :ok
  end

  test "sums a small buffer through snif_alloc and sum_f32" do
    assert {:ok, [sum]} = RustGuest.sum_f32([1.0, 2.0, 3.0, 4.0, 5.0])
    assert sum == 15.0
  end

  test "an empty buffer sums to zero without allocating" do
    assert {:ok, [sum]} = RustGuest.sum_f32([])
    # Strict: the old code returned the allocator's integer 0 here, and 0 == 0.0.
    assert sum === 0.0
  end

  test "allocation failure is an error verdict, not a sum of zero" do
    n = div(@arena_bytes, 4) + 1
    floats = List.duplicate(1.0, n)

    assert RustGuest.sum_f32(floats) == {:error, {:alloc_failed, n * 4}}
  end

  test "the pool survives an allocation failure" do
    n = div(@arena_bytes, 4) + 1
    assert {:error, {:alloc_failed, _}} = RustGuest.sum_f32(List.duplicate(1.0, n))
    assert {:ok, [6.0]} = RustGuest.sum_f32([1.0, 2.0, 3.0])
  end
end
