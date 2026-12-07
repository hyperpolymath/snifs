#!/usr/bin/env bash
# Experiment driver: Zig -> C (-ofmt=c) -> CBMC. See docs/reports/quality/ZIG-CBMC-EXPERIMENT.adoc
# usage: run.sh [out-dir]      needs zig and cbmc on PATH (or ZIG=, CBMC=, ZIGLIB=)
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/../../zig/src/buffer_abi.zig"
OUT="${1:-$HERE/out}"; mkdir -p "$OUT"
ZIG="${ZIG:-zig}"; CBMC="${CBMC:-cbmc}"
ZIGLIB="${ZIGLIB:-$(dirname "$(command -v "$ZIG")")/lib}"
EXPORTS="snif_alloc snif_dealloc snif_reset sum_f32 scale_f32"

# variant <name> <sed-expr|''> : copy the real source (optionally mutated) next to a
# harness-only root that (1) forces the exports to be analysed and (2) sets
# panic = std.debug.no_panic so a failed safety check is a trap, not std's panic
# formatter (which drags std.Io function pointers into the C and swamps CBMC).
variant() {
  local d="$OUT/$1"; mkdir -p "$d"
  # harness-only deviation: exports made pub in the COPY so root.zig can reference them
  sed -e "${2:-}" -e 's/^export fn/pub export fn/' "$SRC" > "$d/buffer_abi.zig"
  { echo 'const std = @import("std");'
    echo 'pub const panic = std.debug.no_panic;'
    echo 'const m = @import("buffer_abi.zig");'
    echo -n 'comptime {'; for e in $EXPORTS; do echo -n " _ = &m.$e;"; done; echo ' }'
  } > "$d/root.zig"
  ( cd "$d" && "$ZIG" build-obj -ofmt=c -target x86_64-linux-gnu -OReleaseSafe -fno-emit-bin root.zig -femit-bin="$OUT/$1.c" ) || echo "EMIT FAILED $1"
}
mangled() { grep -o "$1__[0-9]*" "$2" | head -1; } # emitted C mangles static names with a numeric suffix
run() { # run <label> <c-file> <harness> <cbmc args...>
  local label="$1" cfile="$2" h="$3"; shift 3
  local d="$OUT/$label"; mkdir -p "$d"
  sed -e "s|@EMITTED@|$cfile|" \
      -e "s|@LEND@|$(mangled buffer_abi_lend "$cfile")|g" \
      -e "s|@BLOCKS@|$(mangled buffer_abi_blocks "$cfile")|g" \
      -e "s|@ARENABUF@|$(mangled buffer_abi_arena_buf "$cfile")|g" -e "s|@ARENAOFF@|$(mangled buffer_abi_arena_off "$cfile")|g" \
      -e "s|@BLOCKT@|$(mangled buffer_abi_Block "$cfile")|g" "$h" > "$d/harness.c"
  local t0; t0=$(date +%s.%N)
  timeout "${CBMC_TIMEOUT:-900}" "$CBMC" "$d/harness.c" -I"$ZIGLIB" --function harness "$@" > "$d/cbmc.txt" 2>&1
  local rc=$?
  printf '%-26s exit=%-3s %6.1fs  %s  %s\n' "$label" "$rc" "$(echo "$(date +%s.%N) - $t0" | bc)" \
    "$(grep -E '^VERIFICATION' "$d/cbmc.txt")" "$(grep -E '^\*\* [0-9]+ of' "$d/cbmc.txt")"
}
variant good ''
# negative controls: mutate the Zig, re-emit
variant broken_bound    's/end <= b.base + b.len)/end <= b.base + b.len + 4)/'
variant broken_overflow 's/const end = std.math.add(usize, ptr, bytes) catch return null;/const end = ptr +% bytes;/'
variant broken_align    's/if (ptr % 4 != 0) return null;//'
variant broken_nolend   's/const blk = lend(ptr, len) orelse @trap();/const blk = \&blocks[0];/'
variant broken_alloc    's/if (len > arena_buf.len - a) return 0;//'
# CBMC 6.11 treats __builtin_trap as a bodyless call that RETURNS; model a Zig @trap() as 'path ends'
TRAP='-D__builtin_trap()=__CPROVER_assume(0)'
C="$TRAP --bounds-check --pointer-check --object-bits 16 --drop-unused-functions --unwind 70"
# two at a time: each CBMC process takes several GB
run h_lend-good            "$OUT/good.c"            "$HERE/h_lend.c" $C &
run h_lend-probe-REACHABLE "$OUT/good.c"            "$HERE/h_lend.c" -DPROBE $C &  # must FAIL
wait
run h_lend-broken_bound    "$OUT/broken_bound.c"    "$HERE/h_lend.c" $C &
run h_lend-broken_overflow "$OUT/broken_overflow.c" "$HERE/h_lend.c" $C &
wait
run h_lend-broken_align    "$OUT/broken_align.c"    "$HERE/h_lend.c" $C &
wait
run h_sum-probe-REACHABLE  "$OUT/good.c"            "$HERE/h_sum.c"  -DPROBE $C &
run h_sum-broken_nolend    "$OUT/broken_nolend.c"   "$HERE/h_sum.c"  $C &
wait
run h_alloc-good           "$OUT/good.c"            "$HERE/h_alloc.c" $C &
run h_alloc-probe-REACHABLE "$OUT/good.c"           "$HERE/h_alloc.c" -DPROBE $C &
wait
run h_alloc-broken_alloc   "$OUT/broken_alloc.c"    "$HERE/h_alloc.c" $C &
run h_sum-good             "$OUT/good.c"            "$HERE/h_sum.c"  $C &
wait
wait
