<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000013
parent: 0195b1a0-5e1f-8000-8000-000000000010
position: 2
kind: page
tags:
  - users
  - api
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Calling a guest

## The pieces

| Module | Role |
|---|---|
| `Snif` | The behaviour every guest wrapper implements, plus `Snif.call/4`. |
| `Snif.Pool` | Starts and runs a pool of workers for one guest module. |
| `Snif.Worker` | Holds one compiled module and one Store; serves one call at a time. |
| `SnifDemo.SafeNif` | Worked example: the Zig `safe_nif` guest. |
| `SnifDemo.RustGuest` | Worked example: the Rust `demo-guest`, including the buffer ABI. |
| `SnifDemo.Loader` | The older per-call path: read, compile, instantiate and call, every time. Kept for comparison. |

## Starting a pool

Put the pool in your supervision tree:

```elixir
children = [
  {Snif.Pool, guest_mod: SnifDemo.SafeNif, pool_size: 4, max_instantiations: 256}
]
Supervisor.start_link(children, strategy: :one_for_one)
```

or start one directly with `Snif.Pool.start_pool(SnifDemo.SafeNif, pool_size: 4)`.

Options:

| Option | Default | Meaning |
|---|---|---|
| `:pool_size` | 4 | number of workers |
| `:max_instantiations` | 256 | calls per worker before its Store is rebuilt |
| `:name` | derived from the guest module | registered name of the pool |

If the guest's `.wasm` is missing or does not compile, the pool's `init/1` stops with `{:warmup_failed, reason}` and the supervisor reports a start error. It fails fast, like a NIF that will not load.

The demo application sizes its pool to the number of online schedulers, capped at 8.

## Making a call

```elixir
Snif.call(SnifDemo.SafeNif, "fibonacci", [10])
#=> {:ok, [55]}
```

`Snif.call(guest_mod, function_name, args \\ [], opts \\ [])` delegates to `Snif.Pool.call/4`. For each call the pool:

1. checks out a free worker, or queues the caller;
2. checks the function name against the guest's `exports/0` whitelist;
3. creates a fresh instance from the already compiled module, so no state from an earlier call is visible;
4. grants the call its fuel budget;
5. calls the export and waits at most `call_timeout` milliseconds;
6. replies, checks the worker back in, and rebuilds the Store if it is due.

Call options:

| Option | Default | Meaning |
|---|---|---|
| `:checkout_timeout` | 5000 ms | how long to wait for a free worker |
| `:call_timeout` | 5000 ms | wall-clock limit on the guest call, a backstop above fuel |

## Results

```elixir
@type result :: {:ok, [number()]} | {:error, error_reason()}
```

Success returns the export's results as a list: one element for a scalar return, none for a `void` export.

## Error reasons

| Reason | What happened | Did guest code run? |
|---|---|---|
| `{:trap, text}` | The guest faulted: out-of-bounds access, `unreachable`, panic, divide by zero, overflow check, or a host-side marshalling error inside a transaction. | yes |
| `{:fuel_exhausted, text}` | The guest used up its fuel budget, for example in an endless loop. | yes |
| `{:timeout, ms}` | The call took longer than `call_timeout`. The worker survives. | maybe |
| `{:load, text}` | An instance could not be created or the call could not be dispatched. | no |
| `{:no_such_export, name}` | The name is not in the guest's whitelist. | no |
| `{:pool, :checkout_timeout}` | No worker became free within `checkout_timeout`. | no |
| `{:pool, :not_started}` | No pool is running for that guest module. | no |
| `{:alloc_failed, bytes}` | Buffer calls only: the guest's allocator returned 0 for a non-empty request. | the allocator ran; no kernel ran |

Match on the tag, never on the text: the text comes from Wasmtime and changes between versions.

A typical caller:

```elixir
case Snif.call(MyGuest, "score", [a, b]) do
  {:ok, [score]} -> {:ok, score}
  {:error, {:fuel_exhausted, _}} -> {:error, :too_expensive}
  {:error, {:pool, _}} -> {:error, :busy}
  {:error, reason} ->
    Logger.warning("guest failed: #{inspect(reason)}")
    {:error, :guest_failed}
end
```

## Guarantees per call

These come from `Snif`'s documented contract. The first is proven in a model (ledger row SEC-1, conditional on the runtime) and tested; the others are tested.

1. **Isolation.** A guest trap comes back as `{:error, _}` and never kills the caller or the pool.
2. **No shared state between calls.** Each call runs on a fresh instance, so globals and linear memory are back at their initial values. Two calls on the same worker cannot see each other.
3. **Liveness.** A runaway guest is stopped by fuel, and the wall-clock timeout catches anything fuel cannot.

For arrays see [[Buffers-And-Arrays]].
