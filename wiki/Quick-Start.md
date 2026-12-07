<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000012
parent: 0195b1a0-5e1f-8000-8000-000000000010
position: 1
kind: page
tags:
  - users
  - tutorial
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Quick start

This repository is a research and reference implementation: the paper, a working BEAM + WebAssembly implementation, the tests and the proofs. It is not a package you add to `mix.exs`. The quickest way to see SNIFs work is to run the demo.

## Prerequisites

| Tool | Version | Why |
|---|---|---|
| `just` | any recent | task runner |
| Elixir / Erlang/OTP | Elixir 1.18+; CI uses Elixir 1.19.4 on OTP 28.3 | the host |
| Rust + a native linker | 1.97+ | builds the Wasmex NIF from source (no precompiled binary; ADR 0006) and the Rust guest |
| Rust target `wasm32-unknown-unknown` | — | the Rust guest |
| Zig | 0.15.1 | the Zig guests |

## Run the demo

```bash
git clone https://github.com/hyperpolymath/snifs.git
cd snifs
just test-demo
```

`just test-demo` builds the Zig guests (`just build-wasm`, both ReleaseSafe and ReleaseFast), the Rust guest (`just build-rust-guest`) and the Zig buffer guest (`just build-buffer-abi`), then runs `mix deps.get && mix test` in `demo/`.

The suite triggers every guest failure mode (out-of-bounds read, `unreachable`, `@panic`, overflow, divide by zero, runaway loops, bad array ranges) and checks that each returns `{:error, _}` while the caller stays alive.

## Try it in IEx

```bash
cd demo
iex -S mix
```

If `priv/safe_nif_ReleaseSafe.wasm` exists, the application starts a pool for `SnifDemo.SafeNif` at boot.

```elixir
iex> SnifDemo.SafeNif.fibonacci(10)
{:ok, [55]}
iex> SnifDemo.SafeNif.checked_add(2_147_483_647, 1)
{:error, {:trap, _}}          # overflow traps in the guest
iex> SnifDemo.SafeNif.crash_panic()
{:error, {:trap, _}}
iex> SnifDemo.SafeNif.still_alive()
{:ok, [42]}
```

The exact trap text comes from Wasmtime and can change between versions; match on the tag (`:trap`), not on the text.

## If something fails

- `just doctor` checks dependencies, permissions and paths.
- `just help-me` prepares an issue with diagnostic context.
- A missing `.wasm` makes the pool fail at start-up with `{:warmup_failed, _}`, just as a NIF that cannot load fails at load time. Run `just build-wasm`.

Next: [[Calling-A-Guest]].
