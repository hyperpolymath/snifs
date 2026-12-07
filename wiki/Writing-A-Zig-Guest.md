<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000032
parent: 0195b1a0-5e1f-8000-8000-000000000030
position: 1
kind: page
tags:
  - developers
  - zig
  - howto
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Writing a Zig guest

This walks through adding a scalar export to a Zig guest and making it callable from Elixir, using `zig/src/safe_nif.zig` as the model. For arrays, read [[Buffer-ABI]] as well.

## 1. Write the export

Exports take and return WebAssembly value types only: `i32`, `i64`, `f32`, `f64` (Zig `i32`, `i64`, `f32`, `f64`, and `usize` which is 32 bits on wasm32). Slices are not allowed as export parameters: the `wasm_mvp` calling convention rejects them.

```zig
/// Genuinely checked i32 addition: traps on overflow in every build mode.
export fn checked_add(a: i32, b: i32) i32 {
    const r = @addWithOverflow(a, b);
    if (r[1] != 0) unreachable; // overflow -> WASM unreachable -> trap
    return r[0];
}
```

Guidelines:

- **Prefer traps that hold in every mode.** `unreachable`, `@panic` and `@trap()` trap in ReleaseSafe and ReleaseFast. Ordinary overflow, out-of-bounds indexing and `@divExact` by zero trap only in ReleaseSafe.
- **No I/O, no imports.** The target is `wasm32-freestanding`; the host offers no imports and no WASI.
- **Globals are reset every call.** The pool re-instantiates per call, so a global you change is back to its initial value next call. Do not use globals as a cache.
- **Keep the surface small.** Every export needs a spec record and a whitelist entry.

## 2. Build it

Add an `--export=` flag for the new function to both builds in the `build-wasm` recipe in the `Justfile`:

```bash
zig build-exe zig/src/safe_nif.zig -target wasm32-freestanding -OReleaseSafe -fno-entry \
  --export=fibonacci --export=checked_add ... --export=my_new_fn \
  --name safe_nif_ReleaseSafe -femit-bin=priv/safe_nif_ReleaseSafe.wasm
```

Ship `-OReleaseSafe`. Build ReleaseFast only if a test needs the negative control.

## 3. Describe it in the model

Add a spec record to `verification/proofs/idris2/ABI/Foreign.idr`, with its doc comment, and add it to `allSnifExports`:

```idris
||| my_new_fn(a: i32) -> i32
public export
specMyNewFn : WasmFuncSpec
specMyNewFn = MkWasmFuncSpec "my_new_fn" [I32] I32
```

Then update the facts that count exports (for example `snifExportCount`) and the compliance proofs in `Compliance.idr`. `just proof-check-idris2` must pass.

`just abi-conformance` now checks that the compiled module exports exactly the specified functions, with the same parameter and result types. A missing or extra export fails the gate.

A new guest *file* needs an entry in the `GUESTS` table in `rust/crates/snif-gates/src/bin/abi-conformance.rs` (its name, wasm path, model file and record constructor).

## 4. Wrap it in Elixir

Implement the `Snif` behaviour:

```elixir
defmodule MyApp.MyGuest do
  @behaviour Snif

  @impl Snif
  def wasm_bytes, do: File.read(Path.expand("../../priv/my_guest_ReleaseSafe.wasm", __DIR__))

  @impl Snif
  def exports, do: [{"my_new_fn", 1}, {"still_alive", 0}]

  @impl Snif
  def fuel_per_call, do: 5_000_000

  @impl Snif
  def memory_limit_bytes, do: 16 * 1024 * 1024

  def my_new_fn(a) when is_integer(a), do: Snif.call(__MODULE__, "my_new_fn", [a])
end
```

Start a pool for it (see [[Calling-A-Guest]]) and call it.

## 5. Test it

Add ExUnit tests for the happy path, each trap, and the caller surviving afterwards (call `still_alive` after the trap). If the function has a mathematical law, add a metamorphic test. See [[Testing]].
