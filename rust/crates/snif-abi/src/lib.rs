// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
// snif-abi: the single vetted unsafe surface of the Rust SNIF guest.
//
// Policy: crate-wide #![deny(unsafe_code)] with #[allow(unsafe_code)] on three
// items only: the allocation and deallocation calls in `Registry`, and the one
// slice construction in `F32Region::as_mut_slice`. Kani harnesses at the end of
// this file check them (RUST-2 in PROOF-NEEDS.adoc).
//
// Design (typed region). A buffer NIF never dereferences a raw (ptr, len) from
// the host. It asks the registry for an `F32Region`, which exists only when the
// whole byte range [addr, addr + 4n) lies inside a block that `host_alloc`
// returned and that has not been freed, the address is 4-aligned, and no other
// region over that block is alive. The region is the only way to obtain a
// slice, so a host that breaks the contract gets `None` (the guest then traps),
// never an out-of-allocation, unaligned, freed or aliased access.
#![no_std]
#![deny(unsafe_code)]

extern crate alloc;

pub mod sig;

use core::alloc::Layout;
use core::ptr::{self, NonNull};
use core::sync::atomic::{
    AtomicBool, AtomicPtr, AtomicUsize,
    Ordering::{AcqRel, Acquire, Release},
};

/// Alignment of every block `host_alloc` returns.
pub const ALIGN: usize = 8;

/// Number of blocks that can be live at once in the global registry. The SNIF
/// pool re-instantiates the guest per call and the host keeps one block per
/// call, so this is far above what the host uses.
pub const MAX_LIVE: usize = 64;

struct Slot {
    used: AtomicBool,
    base: AtomicPtr<u8>,
    len: AtomicUsize,
    borrowed: AtomicBool,
}

impl Slot {
    const fn empty() -> Slot {
        Slot {
            used: AtomicBool::new(false),
            base: AtomicPtr::new(ptr::null_mut()),
            len: AtomicUsize::new(0),
            borrowed: AtomicBool::new(false),
        }
    }

    /// The live block this slot records, if any.
    fn block(&self) -> Option<(*mut u8, usize)> {
        let base = self.base.load(Acquire);
        if base.is_null() {
            None
        } else {
            Some((base, self.len.load(Acquire)))
        }
    }
}

/// A fixed table of the blocks handed to the host.
pub struct Registry<const N: usize> {
    slots: [Slot; N],
}

impl<const N: usize> Default for Registry<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> Registry<N> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: [const { Slot::empty() }; N],
        }
    }

    /// Allocate `len` zeroed bytes aligned to `ALIGN` and record the block.
    /// Returns the block address, or 0 when `len` is 0, the layout is invalid,
    /// the table is full or the allocator fails.
    #[allow(unsafe_code)]
    #[must_use]
    pub fn alloc(&self, len: usize) -> usize {
        if len == 0 {
            return 0;
        }
        let Ok(layout) = Layout::from_size_align(len, ALIGN) else {
            return 0;
        };
        let Some(slot) = self.slots.iter().find(|s| {
            s.used
                .compare_exchange(false, true, AcqRel, Acquire)
                .is_ok()
        }) else {
            return 0;
        };
        // Zeroing makes every byte initialised in Rust's model before the host
        // writes its payload.
        // SAFETY: `layout` has non-zero size (len > 0) and a valid alignment.
        let base = unsafe { alloc::alloc::alloc_zeroed(layout) };
        if base.is_null() {
            slot.used.store(false, Release);
            return 0;
        }
        slot.len.store(len, Release);
        slot.borrowed.store(false, Release);
        slot.base.store(base, Release);
        base as usize
    }

    /// Free a block. Only an exact (address, length) match of a live block with
    /// no live region is freed; anything else is ignored and returns false.
    #[allow(unsafe_code)]
    pub fn dealloc(&self, addr: usize, len: usize) -> bool {
        if addr == 0 {
            return false;
        }
        for s in &self.slots {
            let Some((base, blen)) = s.block() else {
                continue;
            };
            if base as usize != addr || blen != len {
                continue;
            }
            if s.borrowed.load(Acquire) {
                return false;
            }
            let Ok(layout) = Layout::from_size_align(len, ALIGN) else {
                return false;
            };
            s.base.store(ptr::null_mut(), Release);
            // `base` came from `alloc_zeroed` with this exact layout (same len,
            // ALIGN), it is no longer recorded, and no region over it is alive.
            // SAFETY: matching layout, and nothing can reach `base` after this call.
            unsafe { alloc::alloc::dealloc(base, layout) };
            s.used.store(false, Release);
            return true;
        }
        false
    }

    /// A region of `n` f32 values at `addr`. `None` unless `n == 0`, or the
    /// whole range lies inside one live block, `addr` is 4-aligned, and no
    /// other region over that block is alive.
    #[must_use]
    pub fn f32_region(&self, addr: usize, n: usize) -> Option<F32Region<'_>> {
        if n == 0 {
            return Some(F32Region {
                ptr: NonNull::dangling(),
                len: 0,
                lock: None,
            });
        }
        if !addr.is_multiple_of(core::mem::align_of::<f32>()) {
            return None;
        }
        let bytes = n.checked_mul(core::mem::size_of::<f32>())?;
        let end = addr.checked_add(bytes)?;
        for s in &self.slots {
            let Some((base, blen)) = s.block() else {
                continue;
            };
            let start = base as usize;
            let Some(limit) = start.checked_add(blen) else {
                continue;
            };
            if addr < start || end > limit {
                continue;
            }
            // Derive the pointer from the block pointer, not from the integer,
            // so it keeps the allocation's provenance. The cast is aligned:
            // addr is 4-aligned (checked above).
            #[allow(clippy::cast_ptr_alignment)]
            let p = NonNull::new(base.wrapping_add(addr - start).cast::<f32>())?;
            if s.borrowed.swap(true, AcqRel) {
                return None;
            }
            return Some(F32Region {
                ptr: p,
                len: n,
                lock: Some(&s.borrowed),
            });
        }
        None
    }
}

/// Exclusive access to `len` f32 values inside one live host block. Dropping
/// it releases the block.
pub struct F32Region<'r> {
    ptr: NonNull<f32>,
    len: usize,
    lock: Option<&'r AtomicBool>,
}

impl F32Region<'_> {
    /// Number of f32 values in the region.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// True for the empty region.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The region as a mutable slice.
    #[allow(unsafe_code)]
    pub fn as_mut_slice(&mut self) -> &mut [f32] {
        // Either len == 0 and ptr is dangling but aligned (allowed for an empty
        // slice), or `Registry::f32_region` checked that [ptr, ptr + 4·len)
        // lies inside one live, zero-initialised block from `alloc_zeroed`,
        // that ptr is 4-aligned and derived from that block's pointer, and it
        // set the block's `borrowed` flag, which stays set until this region is
        // dropped. The block cannot be freed while borrowed, and no other
        // region over it can exist. Any bit pattern is a valid f32. Kani
        // harnesses below check these conditions (RUST-2).
        // SAFETY: valid, aligned, initialised, and the only reference to these bytes.
        unsafe { core::slice::from_raw_parts_mut(self.ptr.as_ptr(), self.len) }
    }
}

impl Drop for F32Region<'_> {
    fn drop(&mut self) {
        if let Some(lock) = self.lock {
            lock.store(false, Release);
        }
    }
}

static REGISTRY: Registry<MAX_LIVE> = Registry::new();

/// Allocate `len` bytes for the host; see [`Registry::alloc`].
#[must_use]
pub fn host_alloc(len: usize) -> usize {
    REGISTRY.alloc(len)
}

/// Free a block the host was given; see [`Registry::dealloc`].
pub fn host_dealloc(addr: usize, len: usize) {
    REGISTRY.dealloc(addr, len);
}

/// A region over host memory; see [`Registry::f32_region`].
#[must_use]
pub fn f32_region(addr: usize, n: usize) -> Option<F32Region<'static>> {
    REGISTRY.f32_region(addr, n)
}

/// One bump-allocator step, checked. From an arena at `base` of `cap` bytes
/// with `off` bytes used, place `size` bytes at the next address aligned to
/// `align`. Returns `(start, new_off)`, or `None` if `align` is not a power of
/// two, any sum overflows, or the block would end past the arena.
#[must_use]
pub fn bump_next(
    base: usize,
    off: usize,
    size: usize,
    align: usize,
    cap: usize,
) -> Option<(usize, usize)> {
    if !align.is_power_of_two() {
        return None;
    }
    let cur = base.checked_add(off)?;
    let start = cur.checked_add(align - 1)? & !(align - 1);
    let end = start.checked_add(size)?;
    if end > base.checked_add(cap)? {
        return None;
    }
    Some((start, end - base))
}

// ── Kani harnesses (RUST-2). Run with `cargo kani -p snif-abi`. ──────────────
#[cfg(kani)]
mod proofs {
    use super::{ALIGN, Registry, bump_next};

    const MAX_N: usize = 4;
    const MAX_LEN: usize = 16;

    // Any (addr, n) the host can send: a region exists only inside a live
    // block, and every element of it can be read and written. Kani checks each
    // access against the allocation it points into.
    #[kani::proof]
    #[kani::unwind(6)]
    fn region_accesses_stay_inside_a_live_block() {
        let reg: Registry<2> = Registry::new();
        let l1: usize = kani::any();
        let l2: usize = kani::any();
        kani::assume(l1 <= MAX_LEN && l2 <= MAX_LEN);
        let a1 = reg.alloc(l1);
        let a2 = reg.alloc(l2);
        let addr: usize = kani::any();
        let n: usize = kani::any();
        kani::assume(n <= MAX_N);
        kani::cover!(
            n > 0 && reg.f32_region(addr, n).is_some(),
            "a non-empty region is granted"
        );
        kani::cover!(
            n > 0 && a1 != 0 && addr == a1 + 2,
            "an unaligned address inside a block is refused"
        );
        if let Some(mut r) = reg.f32_region(addr, n) {
            assert!(r.len() == n);
            if n > 0 {
                let inside = |a: usize, l: usize| a != 0 && addr >= a && addr + 4 * n <= a + l;
                assert!(inside(a1, l1) || inside(a2, l2));
                assert!(addr % 4 == 0);
            }
            let s = r.as_mut_slice();
            for x in s.iter_mut() {
                let v = *x;
                *x = v + 1.0;
            }
        }
    }

    // While a region over a block is alive, no second region over the same
    // block exists and the block cannot be freed. Dropping the region ends it.
    #[kani::proof]
    #[kani::unwind(4)]
    fn region_is_exclusive_and_pins_the_block() {
        let reg: Registry<2> = Registry::new();
        let a = reg.alloc(8);
        kani::assume(a != 0);
        kani::cover!(true, "allocation succeeded");
        let i: usize = kani::any();
        kani::assume(i < 2);
        let r = reg.f32_region(a, 2);
        assert!(r.is_some());
        assert!(reg.f32_region(a + 4 * i, 1).is_none());
        assert!(!reg.dealloc(a, 8));
        drop(r);
        assert!(reg.f32_region(a + 4 * i, 1).is_some());
        assert!(reg.dealloc(a, 8));
    }

    // After a block is freed, no region over it can be made (no use after
    // free), and a mismatched free is ignored.
    #[kani::proof]
    #[kani::unwind(4)]
    fn freed_or_mismatched_blocks() {
        let reg: Registry<2> = Registry::new();
        let a = reg.alloc(8);
        kani::assume(a != 0);
        kani::cover!(true, "allocation succeeded");
        let wrong: usize = kani::any();
        kani::assume(wrong != 8);
        assert!(!reg.dealloc(a, wrong));
        assert!(reg.f32_region(a, 2).is_some());
        assert!(reg.dealloc(a, 8));
        let off: usize = kani::any();
        kani::assume(off < 2);
        assert!(reg.f32_region(a + 4 * off, 1).is_none());
    }

    // Blocks are 8-aligned, distinct, and the table refuses a third block.
    #[kani::proof]
    #[kani::unwind(4)]
    fn alloc_alignment_and_capacity() {
        let reg: Registry<2> = Registry::new();
        let l: usize = kani::any();
        kani::assume(l > 0 && l <= MAX_LEN);
        let a = reg.alloc(l);
        let b = reg.alloc(l);
        kani::assume(a != 0 && b != 0);
        kani::cover!(true, "both allocations succeeded");
        assert!(a % ALIGN == 0 && b % ALIGN == 0);
        assert!(a + l <= b || b + l <= a);
        assert!(reg.alloc(l) == 0);
        assert!(reg.alloc(0) == 0);
    }

    // The bump step: aligned, inside the arena, and two consecutive steps do
    // not overlap.
    #[kani::proof]
    fn bump_steps_are_aligned_bounded_and_disjoint() {
        let base: usize = kani::any();
        let cap: usize = kani::any();
        let off: usize = kani::any();
        let (s1, s2): (usize, usize) = (kani::any(), kani::any());
        let (k1, k2): (u32, u32) = (kani::any(), kani::any());
        kani::assume(k1 < 6 && k2 < 6);
        let (al1, al2) = (1usize << k1, 1usize << k2);
        if let Some((st1, off1)) = bump_next(base, off, s1, al1, cap) {
            assert!(st1 % al1 == 0);
            assert!(st1 >= base + off);
            assert!(st1 + s1 == base + off1);
            assert!(off1 <= cap && off1 >= off);
            if let Some((st2, _)) = bump_next(base, off1, s2, al2, cap) {
                kani::cover!(true, "two consecutive steps both succeed");
                assert!(st2 >= st1 + s1);
            }
        }
        let bad: usize = kani::any();
        kani::assume(!bad.is_power_of_two());
        assert!(bump_next(base, off, s1, bad, cap).is_none());
    }
}
