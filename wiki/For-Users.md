<!-- berrywiki
id: 0195b1a0-5e1f-7000-8000-000000000010
parent: 0195b1a0-5e1f-7000-8000-000000000001
position: 1
kind: page
tags:
  - section
  - users
-->
<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->

# For users

This section is for people who call SNIFs from Elixir or Erlang code. You do not need to know WebAssembly to use one.

Pages, in reading order:

1. [[What-Is-A-SNIF]]: the problem SNIFs solve and how.
2. [[Quick-Start]]: run the demo and watch the BEAM survive a crash.
3. [[Calling-A-Guest]]: the API, the result shape and every error reason.
4. [[Buffers-And-Arrays]]: passing lists of floats.
5. [[Scope-And-Limits]]: what SNIFs replace and what they do not.
6. [[User-FAQ]]: short answers to common questions.

## The three rules

1. **Every call can fail, and failure is data.** You get `{:ok, values}` or `{:error, reason}`. Handle the error the way you would handle a crashed process: log it, then retry or degrade.
2. **Only numbers and flat arrays cross the boundary.** The guest sees integers, floats and bytes copied into its memory. It never sees BEAM terms.
3. **Guests must be built with safety checks on.** For Zig that is `-OReleaseSafe`. Without it, some faults return silent wrong answers instead of errors.
