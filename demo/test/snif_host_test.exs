# SPDX-License-Identifier: MPL-2.0
defmodule SnifHostTest do
  use ExUnit.Case, async: true

  test "the host rejects WASI store creation" do
    assert {:error, :unsupported_in_snif_host} =
             Wasmex.Store.new_wasi(%Wasmex.Wasi.WasiOptions{})
  end

  test "a core module cannot resolve WASI imports" do
    wat = ~s|(module (import "wasi_snapshot_preview1" "proc_exit" (func (param i32))))|
    assert {:ok, bytes} = Wasmex.Wat.to_wasm(wat)
    assert {:ok, store} = Wasmex.Store.new()
    assert {:ok, module} = Wasmex.Module.compile(store, bytes)
    assert {:error, reason} = Wasmex.Instance.new(store, module, %{}, [])
    assert reason =~ "wasi_snapshot_preview1"
  end
end
