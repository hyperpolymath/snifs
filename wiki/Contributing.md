<!-- berrywiki
id: 0195b1a0-5e1f-8000-8000-000000000036
parent: 0195b1a0-5e1f-8000-8000-000000000030
position: 5
kind: page
tags:
  - developers
  - process
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# Contributing

The full rules are in `CONTRIBUTING.adoc` in the repository. This page is a summary.

## Commits

- [Conventional Commits](https://www.conventionalcommits.org/): `feat:`, `fix:`, `docs:`, `chore:`, `test:`, `refactor:`, with an optional scope.
- Commits on a pull-request branch must carry a **verified signature**. A DCO sign-off is not a signature.
- One logical change per commit.

## Pull requests

- Open pull requests as drafts while you work. The owner reviews and merges.
- Automated agents open draft pull requests only and never merge, never edit or bypass rulesets, and never post commit statuses.
- Keep the branch history: no rebase or force-push of a shared branch. Merge `main` in to resolve conflicts.
- Review bots (for example CodeRabbit) are an aid, not an authority. Minor findings can be answered once and fixed in the next push. Security findings stay open for the owner.
- A failing CI job may be re-run once. After that, investigate.

## Licences

| Content | Licence |
|---|---|
| Code, configuration, state files | MPL-2.0 |
| Prose documentation, papers, receipts, this wiki | CC-BY-SA-4.0 |

Never change the licence or SPDX header of an existing file.

## Claims

Anything you write that says "proven", "verified" or "checked" must point at a ledger row in `PROOF-STATUS.adoc` with a receipt. If it is only tested, say tested. If it is assumed, say trusted. See [[Proof-Ledger]].

## Repository conventions

- No new A2ML manifest files (a governance check enforces this); edit existing ones.
- Docs in the repository are AsciiDoc. This wiki is Markdown with BerryWiki metadata.
- Pin GitHub Actions by commit SHA.
