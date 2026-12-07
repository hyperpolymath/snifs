#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Exhaustive-over-a-stated-domain tests of the real zig/src/buffer_abi.zig (the `test`
# blocks at the end of that file), run on the host (usize=u64) and at the shipped
# wasm32 width (usize=u32, under Node's WASI). The same tests are run against Zig-source
# mutants, which they must reject.  Exit 0 only if every run has its expected verdict.
# usage: exhaustive.sh [out-dir]    needs zig and node (NODE=/path) on PATH
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/../../zig/src/buffer_abi.zig"
OUT="${1:-$HERE/out-exhaustive}"; mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
ZIG="${ZIG:-zig}"; NODE="${NODE:-node}"
bad=0; total=0
check() { # check <label> <expect pass|fail> <cmd...>
  local label="$1" expect="$2"; shift 2
  local t0; t0=$(date +%s.%N)
  "$@" > "$OUT/$label.txt" 2>&1; local rc=$?
  local verdict=BAD
  if [[ "$expect" = pass && "$rc" -eq 0 ]]; then verdict=OK; fi
  if [[ "$expect" = fail && "$rc" -ne 0 ]] && grep -q "TestUnexpectedResult\|TestExpectedEqual\|failed" "$OUT/$label.txt"; then verdict=OK; fi
  total=$((total+1)); [[ "$verdict" = OK ]] || bad=$((bad+1))
  printf '%-34s %-3s expect=%-4s exit=%-3s %5.1fs  %s\n' "$label" "$verdict" "$expect" "$rc" \
    "$(echo "$(date +%s.%N) - $t0" | bc)" "$(grep -E 'tests passed|passed;' "$OUT/$label.txt" | tail -1)"
}
# variant <name> <sed-expr|''> -> $OUT/<name>/buffer_abi.zig (a mutated copy, tests included)
variant() { local name="$1" mutation="${2:-}"; mkdir -p "$OUT/$name"; sed -e "$mutation" "$SRC" > "$OUT/$name/buffer_abi.zig"; }
host()  { local v="$1"; ( cd "$OUT/$v" && "$ZIG" test buffer_abi.zig ); }
wasm()  { local v="$1"; ( cd "$OUT/$v" && "$ZIG" test -target wasm32-wasi -OReleaseSafe --test-no-exec buffer_abi.zig -femit-bin=t.wasm \
            && "$NODE" "$HERE/wasi-run.js" t.wasm 2>&1 | grep -v 'ExperimentalWarning\|trace-warnings'; exit "${PIPESTATUS[0]}" ); }

variant good ''
variant broken_bound    's/end <= b.base + b.len)/end <= b.base + b.len + 4)/'
variant broken_overflow 's/const end = std.math.add(usize, ptr, bytes) catch return null;/const end = ptr +% bytes;/'
variant broken_align    's/if (ptr % 4 != 0) return null;//'
variant broken_alloc    's/if (len > arena_buf.len - a) return 0;//'
for t in host wasm; do
  check "$t-good"            pass "$t" good
  for m in broken_bound broken_overflow broken_align broken_alloc; do
    check "$t-$m" fail "$t" "$m"
  done
done
echo "runs: $total, unexpected: $bad"
[[ "$bad" -eq 0 ]]
