<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000016
parent: 0195b1a0-5e1f-8000-8000-000000000010
position: 5
kind: page
tags:
  - users
  - faq
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# User FAQ

**Is a SNIF slower than a NIF?**
Yes, there is a cost per call: checkout, a fresh instance, fuel accounting and copying. The README reports figures from the demo host on OTP 25: per-call compile-and-instantiate (the old `Loader` path) about 3978 µs mean, a pooled call about 29 µs at the median, a buffer round trip about 15 µs at the median, and a Port round trip about 1445 µs at the median. Treat these as one machine's numbers, not a claim: the papers make no performance claims, and a separate benchmark report is planned. Measure your own workload with `just eval`.

**Why does a call return a list?**
WebAssembly functions can return several values, so the host always returns a list. A scalar export gives a one-element list; a `void` export gives `[]`.

**Can the guest crash my node?**
Not by faulting: a fault becomes a trap and the host returns an error. The remaining risk is a bug in Wasmtime itself, which is why the runtime is pinned and audited. See [[Security-And-Advisories]].

**Can I keep a cache inside the guest between calls?**
No. Every call gets a fresh instance. Keep state on the BEAM side and pass it in.

**What happens if the guest loops forever?**
It runs out of fuel and traps: `{:error, {:fuel_exhausted, _}}`. If something fuel cannot measure blocks it, the call timeout returns `{:error, {:timeout, ms}}`.

**What happens if many callers arrive at once?**
They queue for a free worker. After `checkout_timeout` (default 5 s) a waiting caller gets `{:error, {:pool, :checkout_timeout}}`.

**Can I use a WASI module?**
No. The host is built without WASI, and a module that imports WASI functions fails to instantiate.

**Why must Zig guests be built ReleaseSafe?**
ReleaseFast removes the checks that turn faults into traps. Then an out-of-bounds read returns whatever is next in memory (the demo returns `0x0BADF00D`), an overflow wraps, and a divide by zero returns 0, all silently. The tests build ReleaseFast only to show this.

**How do I cite SNIFs?**
Use `CITATION.cff` in the repository or the Zenodo DOI 10.5281/zenodo.19680824.
