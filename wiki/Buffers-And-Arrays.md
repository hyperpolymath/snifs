<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000014
parent: 0195b1a0-5e1f-8000-8000-000000000010
position: 3
kind: page
tags:
  - users
  - api
  - buffers
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Buffers and arrays

WebAssembly exports can only take numbers. To pass a list of floats, the host copies it into the guest's linear memory and passes an address and a length. This is the *buffer ABI*. Developers will find the full contract in [[Buffer-ABI]]; this page covers what callers need.

## Using a ready-made wrapper

The Rust guest wrapper has one:

```elixir
SnifDemo.RustGuest.sum_f32([1.0, 2.0, 3.5])
#=> {:ok, [6.5]}

SnifDemo.RustGuest.sum_f32([])
#=> {:ok, [0.0]}     # no allocation; calls sum_f32(0, 0)
```

Inside, it runs one *transaction* on one fresh instance:

1. `snif_alloc(n * 4)`: ask the guest for memory;
2. write the floats as 32-bit little-endian values at that address;
3. `sum_f32(ptr, n)`: run the kernel;
4. `snif_dealloc(ptr, n * 4)`: free.

If step 1 returns 0 for a non-empty list, the result is `{:error, {:alloc_failed, bytes}}` and no kernel runs.

## Writing your own wrapper

Use `Snif.Pool.with_instance/3`. It checks out a worker, creates one fresh instance, grants one fuel budget, and runs your function with that instance and its Store. All calls inside share one linear memory, which is what a pointer needs to stay valid. Anything that raises or traps inside comes back as `{:error, _}`.

```elixir
Snif.Pool.with_instance(MyGuest, [], fn instance, store ->
  # call snif_alloc, write with Wasmex.Memory.write_binary/4,
  # call the kernel, read back, call snif_dealloc
  # must return {:ok, values} or {:error, reason}
end)
```

The function must return `{:ok, _}` or `{:error, _}`. Anything else is turned into `{:error, {:trap, _}}`.

## Floats

Values cross as IEEE 754 single precision (f32). Elixir floats are double precision, so each value is rounded on the way in. If you need exact doubles, this ABI is not the right tool yet.

## What the guest refuses

The Zig buffer guest traps, in every build mode, if a kernel is given a range that is not inside one live allocation: an unaligned address, a range that overflows, memory that was freed, memory that was never handed out, or a block another kernel is already using. A length of 0 is allowed and touches no memory.
