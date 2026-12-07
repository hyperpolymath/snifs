#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Experiment driver: Zig -> C (-ofmt=c) -> CBMC. See docs/reports/quality/ZIG-CBMC-EXPERIMENT.adoc
# usage: run.sh [out-dir]      needs zig and cbmc on PATH (or ZIG=, CBMC=, ZIGLIB=)
# env:   ZIG_TARGET   zig -target for the emitted C        (default x86_64-linux-gnu)
#        CBMC_ARCH     extra cbmc option for that target   (default none; wasm32: "--32")
#        CBMC_TIMEOUT  seconds per cbmc run                (default 900)
# Exit status: 0 only if EVERY run gave its expected verdict (good: SUCCESSFUL;
# probes and mutants: FAILED on the named assertion). Timeouts, parse errors, an
# emit failure, and an unexpected pass or fail all make it non-zero.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/../../zig/src/buffer_abi.zig"
OUT="${1:-$HERE/out}"; mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"   # absolute: variant() changes directory
ZIG="${ZIG:-zig}"; CBMC="${CBMC:-cbmc}"
ZIG_TARGET="${ZIG_TARGET:-x86_64-linux-gnu}"; CBMC_ARCH="${CBMC_ARCH:-}"
ZIGLIB="${ZIGLIB:-$(dirname "$(command -v "$ZIG")")/lib}"
EXPORTS="snif_alloc snif_dealloc snif_reset sum_f32 scale_f32"
rm -f "$OUT"/*.status

# variant <name> <sed-expr|''> : copy the real source (optionally mutated) next to a
# harness-only root that (1) forces the exports to be analysed and (2) sets
# panic = std.debug.no_panic so a failed safety check is a trap, not std's panic
# formatter (which drags std.Io function pointers into the C and swamps CBMC).
variant() {
  local name="$1" mutation="${2:-}"
  local d="$OUT/$name"; mkdir -p "$d"
  # harness-only deviation: exports made pub in the COPY so root.zig can reference them
  sed -e "$mutation" -e 's/^export fn/pub export fn/' "$SRC" > "$d/buffer_abi.zig"
  { echo 'const std = @import("std");'
    echo 'pub const panic = std.debug.no_panic;'
    echo 'const m = @import("buffer_abi.zig");'
    echo -n 'comptime {'; for e in $EXPORTS; do echo -n " _ = &m.$e;"; done; echo ' }'
  } > "$d/root.zig"
  ( cd "$d" && "$ZIG" build-obj -ofmt=c -target "$ZIG_TARGET" -OReleaseSafe -fno-emit-bin root.zig -femit-bin="$OUT/$name.c" ) \
    && [[ -s "$OUT/$name.c" ]] || { echo "EMIT FAILED: $name" >&2; exit 2; }
}
mangled() { local sym="$1" file="$2"; grep -o "${sym}__[0-9]*" "$file" | head -1; } # emitted C mangles static names with a numeric suffix

# run <label> <expect> <cfile> <harness> <cbmc args...>
#   expect = pass            -> cbmc must exit 0 (VERIFICATION SUCCESSFUL)
#   expect = fail:<regex>    -> cbmc must exit 10 AND a FAILURE line must match <regex>
run() {
  local label="$1" expect="$2" cfile="$3" h="$4"; shift 4
  local d="$OUT/$label"; mkdir -p "$d"
  sed -e "s|@EMITTED@|$cfile|" \
      -e "s|@LEND@|$(mangled buffer_abi_lend "$cfile")|g" \
      -e "s|@BLOCKS@|$(mangled buffer_abi_blocks "$cfile")|g" \
      -e "s|@ARENABUF@|$(mangled buffer_abi_arena_buf "$cfile")|g" -e "s|@ARENAOFF@|$(mangled buffer_abi_arena_off "$cfile")|g" \
      -e "s|@BLOCKT@|$(mangled buffer_abi_Block "$cfile")|g" "$h" > "$d/harness.c"
  local t0; t0=$(date +%s.%N)
  # shellcheck disable=SC2086
  timeout "${CBMC_TIMEOUT:-900}" "$CBMC" "$d/harness.c" -I"$ZIGLIB" $CBMC_ARCH --function harness "$@" > "$d/cbmc.txt" 2>&1
  local rc=$? verdict=BAD
  case "$expect" in
    pass) [[ "$rc" -eq 0 ]] && verdict=OK ;;
    fail:*) [[ "$rc" -eq 10 ]] && grep -E 'FAILURE' "$d/cbmc.txt" | grep -Eq -- "${expect#fail:}" && verdict=OK ;;
    *) ;; # unknown expectation: stays BAD
  esac
  echo "$verdict" > "$OUT/$label.status"
  printf '%-26s %-3s exit=%-3s %6.1fs  %s  %s\n' "$label" "$verdict" "$rc" "$(echo "$(date +%s.%N) - $t0" | bc)" \
    "$(grep -E '^VERIFICATION' "$d/cbmc.txt")" "$(grep -E '^\*\* [0-9]+ of' "$d/cbmc.txt")"
}

variant good ''
# negative controls: mutate the Zig, re-emit (five mutants)
variant broken_bound    's/end <= b.base + b.len)/end <= b.base + b.len + 4)/'
variant broken_overflow 's/const end = std.math.add(usize, ptr, bytes) catch return null;/const end = ptr +% bytes;/'
variant broken_align    's/if (ptr % 4 != 0) return null;//'
variant broken_nolend   's/const blk = lend(ptr, len) orelse @trap();/const blk = \&blocks[0];/'
variant broken_alloc    's/if (len > arena_buf.len - a) return 0;//'
# CBMC 6.11 treats __builtin_trap as a bodyless call that RETURNS; model a Zig @trap() as 'path ends'
TRAP='-D__builtin_trap()=__CPROVER_assume(0)'
C="$TRAP --bounds-check --pointer-check --object-bits 16 --drop-unused-functions --unwind 70"
# two at a time: each CBMC process can take several GB
run h_lend-good             pass                          "$OUT/good.c"            "$HERE/h_lend.c"  $C &
run h_lend-probe-REACHABLE  'fail:REACHED'                "$OUT/good.c"            "$HERE/h_lend.c"  -DPROBE $C &
wait
run h_lend-broken_bound     'fail:r->base <= ptr'         "$OUT/broken_bound.c"    "$HERE/h_lend.c"  $C &
run h_lend-broken_overflow  'fail:ptr <= UINTPTR_MAX'     "$OUT/broken_overflow.c" "$HERE/h_lend.c"  $C &
wait
run h_lend-broken_align     'fail:ptr % 4 == 0'           "$OUT/broken_align.c"    "$HERE/h_lend.c"  $C &
run h_sum-good              pass                          "$OUT/good.c"            "$HERE/h_sum.c"   $C &
wait
run h_sum-probe-REACHABLE   'fail:REACHED'                "$OUT/good.c"            "$HERE/h_sum.c"   -DPROBE $C &
run h_sum-broken_nolend     'fail:pointer_dereference'    "$OUT/broken_nolend.c"   "$HERE/h_sum.c"   $C &
wait
run h_alloc-good            pass                          "$OUT/good.c"            "$HERE/h_alloc.c" $C &
run h_alloc-probe-REACHABLE 'fail:REACHED'                "$OUT/good.c"            "$HERE/h_alloc.c" -DPROBE $C &
wait
run h_alloc-broken_alloc    'fail:addr \+ len <='         "$OUT/broken_alloc.c"    "$HERE/h_alloc.c" $C &
wait

total=$(ls "$OUT"/*.status 2>/dev/null | wc -l)
bad=$(grep -L '^OK$' "$OUT"/*.status 2>/dev/null | wc -l)
echo "runs: $total, unexpected: $bad"
[[ "$total" -eq 11 && "$bad" -eq 0 ]]
