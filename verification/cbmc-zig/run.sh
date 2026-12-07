#!/usr/bin/env bash
# Experiment driver: Zig -> C (-ofmt=c) -> CBMC. See docs/reports/quality/ZIG-CBMC-EXPERIMENT.adoc
# usage: run.sh <zig-root> <out-dir>
#   needs zig and cbmc on PATH, or ZIG=/path ZIGLIB=/path/lib CBMC=/path
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="$HERE/../../zig/src/buffer_abi.zig"
OUT="${1:-$HERE/out}"; mkdir -p "$OUT"
ZIG="${ZIG:-zig}"; CBMC="${CBMC:-cbmc}"
ZIGLIB="${ZIGLIB:-$(dirname "$(command -v "$ZIG")")/lib}"
emit() { # emit <zig-src> <out.c>
  "$ZIG" build-obj -ofmt=c -target x86_64-linux-gnu -OReleaseSafe -fno-emit-bin "$1" -femit-bin="$2"
}
# CBMC rejects the many std panic helpers? --no-... flags are per-check below.
mangled() { grep -o "$1__[0-9]*" "$2" | head -1; } # emitted C mangles static names with a numeric suffix
run() { # run <label> <c-file> <harness> <extra cbmc args...>
  local label="$1" cfile="$2" h="$3"; shift 3
  local d="$OUT/$label"; mkdir -p "$d"
  sed -e "s|@EMITTED@|$cfile|" \
      -e "s|@LEND@|$(mangled buffer_abi_lend "$cfile")|g" \
      -e "s|@BLOCKS@|$(mangled buffer_abi_blocks "$cfile")|g" \
      -e "s|@ARENABUF@|$(mangled buffer_abi_arena_buf "$cfile")|g" -e "s|@ARENAOFF@|$(mangled buffer_abi_arena_off "$cfile")|g" \
      -e "s|@BLOCKT@|$(mangled buffer_abi_Block "$cfile")|g" "$h" > "$d/harness.c"
  local t0=$(date +%s.%N)
  timeout "${CBMC_TIMEOUT:-300}" "$CBMC" "$d/harness.c" -I"$ZIGLIB" --function harness "$@" > "$d/cbmc.txt" 2>&1
  local rc=$?
  printf '%-28s exit=%s  %.1fs  %s\n' "$label" "$rc" "$(echo "$(date +%s.%N) - $t0" | bc)" "$(grep -E '^VERIFICATION' "$d/cbmc.txt")"
}
emit "$SRC" "$OUT/good.c"
# negative control: weaken the bound in the Zig source, re-emit
mkdir -p "$OUT/broken_bound" "$OUT/broken_overflow"
sed 's/end <= b.base + b.len)/end <= b.base + b.len + 4)/' "$SRC" > "$OUT/broken_bound/buffer_abi.zig"
emit "$OUT/broken_bound/buffer_abi.zig" "$OUT/broken_bound.c"
# negative control 2: drop the overflow check on ptr + 4n
sed 's/const end = std.math.add(usize, ptr, bytes) catch return null;/const end = ptr +% bytes;/' "$SRC" > "$OUT/broken_overflow/buffer_abi.zig"
emit "$OUT/broken_overflow/buffer_abi.zig" "$OUT/broken_overflow.c"
for h in "$HERE"/h_lend.c "$HERE"/h_sum.c; do
  n=$(basename "$h" .c)
  run "$n-good"            "$OUT/good.c"            "$h" --bounds-check --pointer-check --object-bits 16 --drop-unused-functions --unwind 70 --no-unwinding-assertions &
done; wait
run "h_lend-probe-REACHABLE"  "$OUT/good.c" "$HERE/h_lend.c" -DPROBE --object-bits 16 --drop-unused-functions --unwind 70 --no-unwinding-assertions &
run "h_lend-broken_bound"    "$OUT/broken_bound.c"    "$HERE/h_lend.c" --bounds-check --pointer-check --object-bits 16 --drop-unused-functions --unwind 70 &
run "h_lend-broken_overflow" "$OUT/broken_overflow.c" "$HERE/h_lend.c" --bounds-check --pointer-check --object-bits 16 --drop-unused-functions --unwind 70 &
wait
