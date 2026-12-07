<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000015
parent: 0195b1a0-5e1f-8000-8000-000000000010
position: 4
kind: page
tags:
  - users
  - scope
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Scope and limits

## Good fits

SNIFs suit the most common kind of NIF: pure computation over numbers and byte or float buffers. Examples: checksums, compression kernels, signal processing (the `burble_fft` guest), numeric kernels, parsers that take bytes and return numbers.

## Not a fit

Use a real NIF or a Port instead when the native code needs to:

- read or build BEAM terms (maps, tuples, binaries as terms);
- hold resources or monitors, or send messages;
- share a zero-copy binary with the BEAM (SNIF arguments are copied in);
- do I/O, read clocks or get randomness: the guest has **no system interface at all** (no WASI);
- keep state between calls: every call starts from a fresh instance. A buffer transaction keeps state only until it ends.

## Costs

- **Every result is fallible.** Your code must handle `{:error, _}`.
- **Copying.** Arrays are copied into guest memory and results read back.
- **Floats are f32** in the current buffer ABI.
- **Memory cap.** Each guest declares a Store memory limit (16 MiB for both demo guests). The Zig buffer guest also has a 1 MiB arena and at most 64 live blocks.
- **Fuel.** Each call has a fixed budget (5,000,000 units for `SafeNif`, 50,000,000 for `RustGuest`). Long computations must fit, or the guest must declare a larger budget.

## What is and is not guaranteed

- Guaranteed by test, and proven in a model that assumes Wasmtime is correct: a guest fault becomes an error and the caller survives.
- Not guaranteed: that the guest's answers are correct. That needs its own evidence; for the Rust kernels see [[Rust-Verification]].
- Assumed: that Wasmtime implements WebAssembly faithfully. See [[Trusted-Base-And-Open-Obligations]].

## Supported platforms

CI runs the full host suite on x86-64 and ARM (aarch64) Linux. The host pins Wasmtime 51.0.0 partly because of two critical sandbox-escape advisories on aarch64; see [[Security-And-Advisories]].
