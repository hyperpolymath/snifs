<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000022
parent: 0195b1a0-5e1f-7000-8000-000000000020
position: 1
kind: page
tags:
  - maintainers
  - pool
  - operations
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Pool operations

`Snif.Pool` runs a fixed set of `Snif.Worker` processes for one guest module. This page explains how to size and tune it and how it behaves when things go wrong.

## Lifecycle of a worker

```
warm-up (once):
  bytes  = guest.wasm_bytes()                 # read .wasm once
  engine = Engine.new(consume_fuel: true)
  store  = Store.new(limits, engine)          # memory-capped
  module = Module.compile(store, bytes)       # compile once: the expensive step

per call:
  inst = Instance.new(store, module)          # fresh instance: clean globals and memory
  set_fuel(store, fuel_per_call)
  result = call(inst, name, args) with call_timeout
  reply; checkin; recycle the store if due
```

## Why re-instantiate every call

Guests have mutable globals. The Zig `safe_nif` guest has `runtime_index`, `runtime_zero`, `runtime_max` and `crash_layout`. If one instance served many calls, a call that changed a global would be visible to the next caller. A fresh instance re-runs data-segment initialisation and global initialisers, so every call sees exactly the post-instantiation state. Compiling is the expensive half of the old per-call cost and is now paid once; instantiating is the cheap half.

## Why recycle the Store

A Wasmex Store never frees the instances created in it; its own documentation says it is unsuitable for an unbounded number of instances. Each worker therefore rebuilds its engine and Store, and recompiles the module, after `max_instantiations` calls (default 256, well under the 10,000-instance default in Wasmex's `StoreLimits`). Resident memory per worker is bounded by roughly `max_instantiations` instance footprints. A failed rebuild is logged and the worker keeps serving on the old Store rather than dying.

## Tuning knobs

| Knob | Where | Default | Notes |
|---|---|---|---|
| `pool_size` | pool option | 4 (demo app: online schedulers, at most 8) | Each worker serves one call at a time. |
| `max_instantiations` | pool option | 256 | Lower means less memory, more recompiles. |
| `checkout_timeout` | call option | 5000 ms | Queue wait before `{:pool, :checkout_timeout}`. |
| `call_timeout` | call option | 5000 ms | Wall-clock backstop above fuel. |
| `fuel_per_call/0` | guest callback | SafeNif 5,000,000; RustGuest 50,000,000 | `:unlimited` only for trusted guests. |
| `memory_limit_bytes/0` | optional guest callback | both demo guests 16 MiB | Maps to `%Wasmex.StoreLimits{memory_size: _}`. |

## Failure behaviour

| Event | Effect |
|---|---|
| Guest trap | Caller gets `{:error, {:trap, _}}`; worker keeps serving. |
| Fuel runs out | `{:error, {:fuel_exhausted, _}}`; worker keeps serving. |
| Call timeout | `{:error, {:timeout, ms}}`; worker keeps serving. A late reply from the orphaned task carries an old reference and is ignored. |
| No free worker in time | `{:error, {:pool, :checkout_timeout}}`. |
| Pool not running | `{:error, {:pool, :not_started}}`. |
| Worker process exits | The pool sees `{:EXIT, …}`, replaces the worker and drops it from the queue. |
| `.wasm` missing at start-up | Pool `init/1` stops with `{:warmup_failed, _}`; the supervisor reports a start error. |

## What the tests cover

`demo/test/snif_pool_test.exs` checks: pooled results equal the per-call loader; a trap leaves the pool serving; a crash leaves no residue for the next call; an unlisted name is refused without instantiating; Store recycling survives crossing 256 instantiations; and many concurrent calls all complete.

## Why a custom pool

NimblePool and poolboy do not model a per-checkout re-instantiation step or Store recycling. The worker owns its module and does the reset itself, so the pool only handles checkout, checkin and back-pressure, with no extra dependency.
