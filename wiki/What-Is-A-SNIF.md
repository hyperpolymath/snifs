<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000011
parent: 0195b1a0-5e1f-7000-8000-000000000010
position: 0
kind: page
tags:
  - users
  - concepts
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# What is a SNIF?

## The problem

The BEAM is built so that failures stay small. A process crashes, its supervisor restarts it, and the rest of the system carries on.

Native Implemented Functions (NIFs) break that rule. A NIF is native code loaded into the virtual machine's own memory. If it reads past the end of an array, dereferences a bad pointer, overflows or panics, the operating system stops the whole node. Every process and every connection on it goes down, and no supervisor gets a chance to act.

Teams usually choose between two answers, and both cost something:

| Option | Crash kills the node? | Called like a function? | Cost |
|---|---|---|---|
| NIF | yes | yes | one bug takes the node down |
| Dirty NIF | yes | yes | stops long calls starving schedulers, but a crash still kills the node |
| Port | no | no | separate OS process, serialisation, message protocol |
| **SNIF** | **no** | **yes** | results are fallible; only numbers and flat arrays cross |

## The SNIF answer

A SNIF keeps the NIF's interface and changes where the code runs:

1. The native code (Zig or Rust today) is compiled to WebAssembly (`wasm32-freestanding` for Zig, `wasm32-unknown-unknown` for Rust).
2. The host runs it with Wasmtime, embedded in the BEAM through the Wasmex library.
3. WebAssembly confines the guest to its own linear memory. It cannot address BEAM memory at all.
4. A fault in the guest becomes a WebAssembly *trap*. Wasmtime stops the guest and reports the trap. The host turns it into `{:error, reason}`.

So this:

```elixir
SnifDemo.SafeNif.crash_oob()
#=> {:error, {:trap, "..."}}   # the guest read out of bounds
SnifDemo.SafeNif.still_alive()
#=> {:ok, [42]}                # the next call gets a fresh, clean guest
```

returns errors where a NIF would have killed the node.

## Isolation is not correctness

Crash isolation protects the node. It does not make the guest's answers correct. The project found this out directly: an earlier version of the Zig array guest accepted array arguments it should have refused, and returned a neighbouring buffer's data, data from freed memory, and zeros for memory it had never handed out. Nothing escaped the sandbox, but the answers were wrong. The guest now traps on any range outside a live allocation, and tests check it in both build modes. See [[Buffer-ABI]].

Isolation and correctness are separate properties, and each needs its own evidence. That is why the project keeps a [[Proof-Ledger]].

## Where to go next

- Try it: [[Quick-Start]].
- Use it: [[Calling-A-Guest]].
- Know the limits: [[Scope-And-Limits]].
