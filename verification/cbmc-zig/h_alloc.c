/* SPDX-License-Identifier: MPL-2.0 */
/* Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> */
/* Contract: snif_alloc(len) returns 0, or a 16-aligned address whose whole range
 * [addr, addr+len) lies inside the arena and starts at or above the old bump offset.
 * NOT CHECKED: that the block is recorded in the live-block table (registration), and the
 * table is the all-empty initial state here (only the bump offset and len are symbolic). */
#include <assert.h>
#include <stdint.h>
#include "@EMITTED@"
uintptr_t nondet_uintptr(void);
void harness(void) {
  uintptr_t off = nondet_uintptr();
  __CPROVER_assume(off <= sizeof(@ARENABUF@));     /* invariant of the module */
  @ARENAOFF@ = off;
  uintptr_t len = nondet_uintptr();
  uintptr_t addr = snif_alloc(len);
  if (addr != 0) {
#ifdef PROBE
    assert(0 && "REACHED: snif_alloc succeeded");  /* must FAIL, else the checks are vacuous */
#endif
    uintptr_t lo = (uintptr_t)@ARENABUF@;
    assert(addr % 16 == 0);
    assert(addr >= lo && len <= UINTPTR_MAX - addr && addr + len <= lo + sizeof(@ARENABUF@));
    assert(addr - lo >= off);                      /* never re-hands bytes below the bump pointer */
  }
}
