/* Contract: snif_alloc(len) returns 0, or a 16-aligned address whose whole range
 * [addr, addr+len) lies inside the arena and is recorded as a live block. */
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
