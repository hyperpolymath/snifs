/* SPDX-License-Identifier: MPL-2.0 */
/* Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> */
/* Contract: lend(ptr,n) returns non-NULL only for a 4-aligned, non-overflowing range
 * wholly inside ONE live, not-lent block of the table, and marks it lent. */
#include <assert.h>
#include <stdint.h>
#include "@EMITTED@"
uintptr_t nondet_uintptr(void); _Bool nondet_bool(void);
void harness(void) {
  /* arbitrary table, constrained only to be WELL-FORMED: live blocks do not wrap */
  for (int i = 0; i < 64; i++) {
    struct @BLOCKT@ *b = &@BLOCKS@[i];
    b->base = nondet_uintptr(); b->len = nondet_uintptr(); b->live = nondet_bool(); b->lent = nondet_bool();
    __CPROVER_assume(!b->live || b->base <= UINTPTR_MAX - b->len);
  }
  uintptr_t ptr = nondet_uintptr(), n = nondet_uintptr();
  struct @BLOCKT@ pre[64];
  for (int i = 0; i < 64; i++) pre[i] = @BLOCKS@[i];
  struct @BLOCKT@ *r = @LEND@(ptr, n);
  if (r) {
#ifdef PROBE
    assert(0 && "REACHED: lend returned non-NULL");  /* must FAIL, else the checks below are vacuous */
#endif
    assert(ptr % 4 == 0);                       /* alignment */
    assert(n <= UINTPTR_MAX / 4);               /* 4n no overflow */
    assert(ptr <= UINTPTR_MAX - 4 * n);         /* ptr+4n no overflow */
    assert(r >= &@BLOCKS@[0] && r < &@BLOCKS@[64]);
    int i = r - &@BLOCKS@[0];
    assert(pre[i].live && !pre[i].lent);        /* live and not already lent */
    assert(r->base <= ptr && ptr + 4 * n <= r->base + r->len); /* bounds: inside ONE block */
    assert(r->lent);
  } else {
    for (int i = 0; i < 64; i++)                /* refusal changes nothing */
      assert(pre[i].lent == @BLOCKS@[i].lent && pre[i].live == @BLOCKS@[i].live);
  }
}
