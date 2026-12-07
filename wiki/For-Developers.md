<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000030
parent: 0195b1a0-5e1f-8000-8000-000000000001
position: 3
kind: page
tags:
  - section
  - developers
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For developers

This section is for people who change SNIFs: write a new guest, change the host, extend the buffer ABI, or add tests and gates.

Pages:

1. [[Repository-Map]]: where everything lives.
2. [[Writing-A-Zig-Guest]]: from Zig source to a pooled SNIF.
3. [[Writing-A-Rust-Guest]]: the three-crate layout and the verifier-on-by-default rule.
4. [[Buffer-ABI]]: the full array contract, allocator and region rules.
5. [[Testing]]: the test suites, what each checks, and how to add one.
6. [[Contributing]]: commits, pull requests, licences and review.

## Development environment

- Guix: `just guix-shell` (preferred). Nix: `just nix-shell`. Manual: `just deps`.
- `just doctor` checks the toolchain; `just tour` walks the codebase.
- Toolchain versions: Elixir 1.18+ (CI 1.19.4 / OTP 28.3), Rust 1.97+, Zig 0.15.1. For proofs see [[Reproducing-Proofs]].

## Before you open a pull request

```bash
just quality          # format check + lint + tests
just proof-check-all  # proofs still check
just abi-conformance  # exports still match the model
just assail           # no new security findings
```

If you add or change an export, update the Idris2 spec records too, or `abi-conformance` will fail. See [[ABI-Proofs]].

AI agents: read `0-AI-MANIFEST.a2ml` first, then `PROOF-STATUS.adoc` before claiming anything is proven.
