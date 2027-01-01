<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000023
parent: 0195b1a0-5e1f-8000-8000-000000000020
position: 2
kind: page
tags:
  - maintainers
  - build
  - release
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Building and release

## Building from source

```bash
just build-wasm          # Zig safe_nif guest, ReleaseSafe and ReleaseFast -> priv/
just build-buffer-abi    # Zig buffer guest, both modes -> zig/buffer_abi_build/
just build-burble-fft    # Zig FFT guest, ReleaseSafe -> priv/burble_fft_ReleaseSafe.wasm
just build-rust-guest    # Rust demo-guest -> rust/target/wasm32-unknown-unknown/release/demo_guest.wasm
cd demo && mix deps.get && mix test
```

`just test-demo` runs all three builds and the test suite.

The Zig build is a plain `zig build-exe` with `-target wasm32-freestanding -fno-entry`, an explicit `--export=` for each function, and `-OReleaseSafe` for the shipped artifact. The ReleaseFast twin is built only so the tests can show what goes wrong without safety checks.

The Rust guest enforces its safety settings in `[profile.release]`: `overflow-checks = true`, `panic = "abort"` and `debug-assertions = true`. These are the Rust equivalent of ReleaseSafe (ADR 0005).

## Pre-release gate

| Command | What it checks |
|---|---|
| `just quality` | format check, lint, tests |
| `just proof-check-all` | Idris2, Lean 4 and Agda proofs typecheck; no unsound constructs in proof code |
| `just abi-conformance` | the Idris2 spec records match the compiled Zig exports |
| `just assail` | panic-attacker security scan |
| `just deps-audit` | dependency vulnerability audit |
| `just sbom` | software bill of materials |
| `just eval` | evaluation run, checked by the `assert-safer` gate |

Every proof recipe fails if its checker is missing. None of them skips.

## The papers

- Academic: `docs/whitepapers/academic/snif.tex` and the committed `snif.pdf`. `just paper` builds it with `tectonic`; `latexmk` with pdfTeX also works.
- Industry: `docs/whitepapers/industry/snif-industry.tex`.
- After rebuilding, update `docs/whitepapers/build-receipt.txt`.
- Papers make no performance claims, and every claim must match a ledger row on `main`.

## Cutting a release

The project's release practice, used for 1.1.0:

1. Write the changelog entry in `CHANGELOG.adoc` under the new version.
2. In one pull request, set the release date in three places: the `CHANGELOG.adoc` heading, `date-released` in `CITATION.cff`, and `publication_date` in `.zenodo.json`. Check the JSON parses (for example with `jq`).
3. The owner reviews and merges. Agents open draft pull requests only and never merge.
4. Rebuild the academic PDF before merging the release changes. Check the exact commit with `just release-check "$version" "$commit"` (Bash and jq). The owner signs the reviewed revision with `just release-tag "$version" "$commit"`, verifies it with `git tag --verify "v$version"`, then publishes only that tag with `git push origin "refs/tags/v$version"`.
5. The tag push runs `.github/workflows/release.yml`, which creates the GitHub release and attaches `docs/whitepapers/academic/snif.pdf`. The workflow has `permissions: read-all` at the top level and grants `contents: write` only to the release job.
6. The Zenodo record is how the version is cited (`CITATION.cff`, DOI 10.5281/zenodo.19680824).

`just changelog` displays the curated AsciiDoc history. The release helpers do not generate Markdown or commit files. Matching metadata alone does not establish that a release is safe.

## Containers

`just container-build`, `container-verify`, `container-sign` and `container-push` run the estate's container pipeline. The build uses the repository-root `Containerfile`; the `dogfood-gate` workflow checks it is there, so do not move it.
