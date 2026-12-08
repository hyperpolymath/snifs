/* SPDX-License-Identifier: MPL-2.0 */
/* Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> */
/* Contract: with a live block over a real object, sum_f32(ptr,n) either traps (the
 * contract refused it) or touches only bytes inside that object. CBMC's pointer
 * checks turn any out-of-object read in the emitted C (the @ptrFromInt) into a failure. */
#include <assert.h>
#include <stdint.h>
#include "@EMITTED@"
uintptr_t nondet_uintptr(void);
static float buf[8];
void harness(void) {
  @BLOCKS@[0].base = (uintptr_t)buf; @BLOCKS@[0].len = sizeof buf;
  @BLOCKS@[0].live = 1; @BLOCKS@[0].lent = 0;
  for (int i = 1; i < 64; i++) @BLOCKS@[i].live = 0;
  uintptr_t ptr = nondet_uintptr(), n = nondet_uintptr();
  __CPROVER_assume(n <= 12);                 /* bound for the loop: n may exceed the block */
  __CPROVER_assume(ptr >= (uintptr_t)buf - 16 && ptr <= (uintptr_t)buf + 48); /* straddles both ends */
#ifdef PROBE
  __CPROVER_assume(n > 0);                   /* n == 0 returns before lend: would pass the probe vacuously */
#endif
  (void)sum_f32(ptr, n);                    /* reaching here means no trap */
  assert(!@BLOCKS@[0].lent);                /* lent flag released on the normal path */
#ifdef PROBE
  assert(0 && "REACHED: sum_f32 returned normally");  /* must FAIL, else the checks are vacuous */
#endif
}
