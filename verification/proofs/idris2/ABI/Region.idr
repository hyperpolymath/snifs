-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- ABI-6: the (ptr,len) buffer contract, at BYTE level.
--
-- A buffer NIF receives a byte address `addr` and an element count `n` into the guest's linear
-- memory. This module states when such a request may be honoured and what honouring it means:
--
--   * a REGION exists only over a block in the guest's table of live allocations, whose whole
--     byte range [addr, addr + 4n) lies inside that block, with `addr` 4-aligned, and with the
--     block not already lent to another region (no aliasing at creation; see the note on
--     snapshots below);
--   * reading and writing f32 values through a region is a BYTE-level operation on linear
--     memory, little-endian, 4 bytes per value.
--
-- Theorems (all for an arbitrary memory and table):
--   * in-bounds : every byte a region touches is inside its block, and inside memory;
--   * round-trip: reading a region after writing `xs` through it gives `xs` back;
--   * frame     : writing a region changes no byte outside its block;
--   * refusal   : no region is made for an unaligned address or a range that no live block
--                 contains, and no region is ever over a freed block or a lent (locked) block.
--
-- TRUSTED (an explicit record hypothesis, like SnifIsolation's FaithfulRuntime): `F32Codec`,
-- the 4-byte little-endian encoding of f32 with `decode (encode x) = x`. Idris2 has no IEEE f32;
-- the codec is a parameter, not proved here. Its `decodeEncode` field is the only trusted fact.
--
-- Owner ruling 2026-12-01: ABI-6 is stated at byte level (option C).
--
-- All proofs are constructive (no believe_me, no assert_total, no postulates).

module ABI.Region

import Data.Nat
import Data.Vect
import Data.List.Elem
import Decidable.Equality

%default total

--------------------------------------------------------------------------------
-- Linear memory as bytes
--------------------------------------------------------------------------------

||| Linear memory: the byte at each address.
public export
Mem : Type
Mem = Nat -> Bits8

public export
writeByte : Nat -> Bits8 -> Mem -> Mem
writeByte a v m i with (decEq i a)
  _ | Yes _ = v
  _ | No _  = m i

export
writeByteHit : (a : Nat) -> (v : Bits8) -> (m : Mem) -> writeByte a v m a = v
writeByteHit a v m with (decEq a a)
  _ | Yes _ = Refl
  _ | No c  = absurd (c Refl)

export
writeByteMiss : (a, i : Nat) -> (v : Bits8) -> (m : Mem) -> Not (i = a) -> writeByte a v m i = m i
writeByteMiss a i v m ne with (decEq i a)
  _ | Yes eq = absurd (ne eq)
  _ | No _   = Refl

public export
writeBytes : Nat -> Vect n Bits8 -> Mem -> Mem
writeBytes a []        m = m
writeBytes a (b :: bs) m = writeBytes (S a) bs (writeByte a b m)

public export
readBytes : Nat -> (n : Nat) -> Mem -> Vect n Bits8
readBytes a Z     m = []
readBytes a (S n) m = m a :: readBytes (S a) n m

-- Bytes below the written range are untouched.
export
frameBelow : (a, i : Nat) -> (bs : Vect n Bits8) -> (m : Mem) -> LT i a -> writeBytes a bs m i = m i
frameBelow a i []        m lt = Refl
frameBelow a i (b :: bs) m lt =
  rewrite frameBelow (S a) i bs (writeByte a b m) (lteSuccRight lt) in
  writeByteMiss a i b m (\eq => succNotLTEpred (replace {p = \x => LTE (S x) a} eq lt))

-- Bytes at or above the end of the written range are untouched.
export
frameAbove : {n : Nat} -> (a, i : Nat) -> (bs : Vect n Bits8) -> (m : Mem) -> LTE (a + n) i -> writeBytes a bs m i = m i
frameAbove a i []        m le = Refl
frameAbove {n = S k} a i (b :: bs) m le =
  rewrite frameAbove (S a) i bs (writeByte a b m) (rewrite plusSuccRightSucc a k in le) in
  writeByteMiss a i b m (\eq => notAbove (replace {p = \x => LTE (a + S k) x} eq le))
  where
    notAbove : LTE (a + S k) a -> Void
    notAbove p = succNotLTEpred (transitive (rewrite plusSuccRightSucc a k in p) (lteAddRight a {m = k}))

-- readBytes depends only on the bytes it reads.
export
readBytesExt : (a : Nat) -> (k : Nat) -> (m, m' : Mem) ->
               ((i : Nat) -> LTE a i -> LT i (a + k) -> m i = m' i) ->
               readBytes a k m = readBytes a k m'
readBytesExt a Z     m m' f = Refl
readBytesExt a (S k) m m' f =
  cong2 (::) (f a reflexive (rewrite sym (plusSuccRightSucc a k) in LTESucc (lteAddRight a)))
             (readBytesExt (S a) k m m' (\i, lo, hi => f i (lteSuccLeft lo) (rewrite sym (plusSuccRightSucc a k) in hi)))

-- Byte-level round trip.
export
readWriteBytes : (a : Nat) -> (bs : Vect n Bits8) -> (m : Mem) -> readBytes a n (writeBytes a bs m) = bs
readWriteBytes a []        m = Refl
readWriteBytes a (b :: bs) m =
  cong2 (::) (trans (frameBelow (S a) a bs (writeByte a b m) reflexive) (writeByteHit a b m))
             (readWriteBytes (S a) bs (writeByte a b m))

--------------------------------------------------------------------------------
-- f32 values over bytes, through the TRUSTED codec
--------------------------------------------------------------------------------

||| TRUSTED: the 4-byte little-endian encoding of an f32 value type `f`. Wasm's f32.store and
||| f32.load, and the host's `<<x::float-32-little>>`, both use it. Only `decodeEncode` is
||| assumed; nothing here depends on how the bytes are computed.
public export
record F32Codec (f : Type) where
  constructor MkF32Codec
  encode       : f -> Vect 4 Bits8
  decode       : Vect 4 Bits8 -> f
  decodeEncode : (x : f) -> decode (encode x) = x

||| Write `xs` as consecutive 4-byte values from byte `a`.
public export
writeElems : F32Codec f -> Nat -> Vect n f -> Mem -> Mem
writeElems c a []        m = m
writeElems c a (x :: xs) m = writeElems c (4 + a) xs (writeBytes a (encode c x) m)

||| Read `n` consecutive 4-byte values from byte `a`.
public export
readElems : F32Codec f -> Nat -> (n : Nat) -> Mem -> Vect n f
readElems c a Z     m = []
readElems c a (S n) m = decode c (readBytes a 4 m) :: readElems c (4 + a) n m

export
elemsFrameBelow : (c : F32Codec f) -> (a, i : Nat) -> (xs : Vect n f) -> (m : Mem) ->
                  LT i a -> writeElems c a xs m i = m i
elemsFrameBelow c a i []        m lt = Refl
elemsFrameBelow c a i (x :: xs) m lt =
  rewrite elemsFrameBelow c (S (S (S (S a)))) i xs (writeBytes a (encode c x) m)
            (lteSuccRight (lteSuccRight (lteSuccRight (lteSuccRight lt)))) in
  frameBelow a i (encode c x) m lt

-- a + (S k * 4) = (4 + a) + k * 4
plusFour : (a, k : Nat) -> a + (S k * 4) = (4 + a) + k * 4
plusFour a k =
  rewrite plusAssociative a 4 (k * 4) in
  rewrite plusCommutative a 4 in Refl

export
elemsFrameAbove : (c : F32Codec f) -> {n : Nat} -> (a, i : Nat) -> (xs : Vect n f) -> (m : Mem) ->
                  LTE (a + n * 4) i -> writeElems c a xs m i = m i
elemsFrameAbove c a i [] m le = Refl
elemsFrameAbove c {n = S k} a i (x :: xs) m le =
  rewrite elemsFrameAbove c {n = k} (S (S (S (S a)))) i xs (writeBytes a (encode c x) m)
            (rewrite sym (plusFour a k) in le) in
  frameAbove a i (encode c x) m (transitive (plusLteMonotoneLeft a 4 (S k * 4) (lteAddRight 4)) le)

||| Round trip, modulo the trusted codec: reading back what was written gives it back.
export
readWriteElems : (c : F32Codec f) -> (a : Nat) -> (xs : Vect n f) -> (m : Mem) ->
                 readElems c a n (writeElems c a xs m) = xs
readWriteElems c a []        m = Refl
readWriteElems c a (x :: xs) m =
  cong2 (::) headOk (readWriteElems c (4 + a) xs (writeBytes a (encode c x) m))
  where
    -- The 4 bytes at a are not touched by the writes from 4 + a on.
    sameBytes : readBytes a 4 (writeElems c (4 + a) xs (writeBytes a (encode c x) m))
              = readBytes a 4 (writeBytes a (encode c x) m)
    sameBytes = readBytesExt a 4 _ _
                  (\i, lo, hi => elemsFrameBelow c (4 + a) i xs (writeBytes a (encode c x) m)
                                   (rewrite plusCommutative 4 a in hi))
    headOk : decode c (readBytes a 4 (writeElems c (4 + a) xs (writeBytes a (encode c x) m))) = x
    headOk = rewrite sameBytes in
             rewrite readWriteBytes a (encode c x) m in
             decodeEncode c x

--------------------------------------------------------------------------------
-- The guest's table of live blocks, and regions over it
--------------------------------------------------------------------------------

||| A live allocation: `len` bytes from byte `base`.
public export
record Block where
  constructor MkBlock
  base : Nat
  len  : Nat

export
DecEq Block where
  decEq (MkBlock b1 l1) (MkBlock b2 l2) = case decEq b1 b2 of
    No nb => No (\eq => nb (cong base eq))
    Yes eb => case decEq l1 l2 of
      No nl => No (\eq => nl (cong len eq))
      Yes el => Yes (rewrite eb in rewrite el in Refl)

||| The byte range [s, e) lies inside block b.
public export
Inside : Block -> Nat -> Nat -> Type
Inside b s e = (LTE (base b) s, LTE e (base b + len b))

export
inside : (b : Block) -> (s, e : Nat) -> Dec (Inside b s e)
inside b s e with (isLTE (base b) s)
  _ | No n = No (\p => n (fst p))
  _ | Yes p with (isLTE e (base b + len b))
    _ | No q = No (\r => q (snd r))
    _ | Yes q = Yes (p, q)

||| Some live block contains [s, e) — the first one, if any.
export
findBlock : (tbl : List Block) -> (s, e : Nat) -> Dec (b : Block ** (Elem b tbl, Inside b s e))
findBlock [] s e = No (\(b ** (el, _)) => absurd el)
findBlock (b :: bs) s e with (inside b s e)
  _ | Yes p = Yes (b ** (Here, p))
  _ | No np with (findBlock bs s e)
    _ | Yes (b' ** (el, p)) = Yes (b' ** (There el, p))
    _ | No nq = No (\(b' ** (el, p)) => case el of
                                           Here => np p
                                           There el' => nq (b' ** (el', p)))

||| 4-alignment of a byte address.
public export
Aligned : Nat -> Type
Aligned a = modNatNZ a 4 ItIsSucc = 0

||| A region of `count` f32 values at `addr`, over a live, unlocked block of `tbl`.
||| `locks` are the blocks currently lent to other regions.
public export
record Region (tbl : List Block) (locks : List Block) where
  constructor MkRegion
  addr     : Nat
  count    : Nat
  blk      : Block
  live     : Elem blk tbl
  within   : Inside blk addr (addr + count * 4)
  aligned  : Aligned addr
  unlocked : Not (Elem blk locks)

||| The decision: make a region, or refuse.
public export
region : (tbl, locks : List Block) -> (addr, count : Nat) -> Maybe (Region tbl locks)
region tbl locks addr count with (decEq (modNatNZ addr 4 ItIsSucc) 0)
  _ | No _ = Nothing
  _ | Yes al with (findBlock tbl addr (addr + count * 4))
    _ | No _ = Nothing
    _ | Yes (b ** (el, ins)) with (isElem b locks)
      _ | Yes _ = Nothing
      _ | No nl = Just (MkRegion addr count b el ins al nl)

--------------------------------------------------------------------------------
-- Refusal
--------------------------------------------------------------------------------

||| An unaligned address is refused.
export
refuseUnaligned : (tbl, locks : List Block) -> (addr, count : Nat) ->
                  Not (Aligned addr) -> region tbl locks addr count = Nothing
refuseUnaligned tbl locks addr count na with (decEq (modNatNZ addr 4 ItIsSucc) 0)
  _ | No _ = Refl
  _ | Yes al = absurd (na al)

||| A range that no live block contains (past a block's end, or never allocated) is refused.
export
refuseOutside : (tbl, locks : List Block) -> (addr, count : Nat) ->
                ((b : Block) -> Elem b tbl -> Not (Inside b addr (addr + count * 4))) ->
                region tbl locks addr count = Nothing
refuseOutside tbl locks addr count none with (decEq (modNatNZ addr 4 ItIsSucc) 0)
  _ | No _ = Refl
  _ | Yes al with (findBlock tbl addr (addr + count * 4))
    _ | No _ = Refl
    _ | Yes (b ** (el, ins)) = absurd (none b el ins)

||| Free a block: drop it from the table.
public export
free : Block -> List Block -> List Block
free b [] = []
free b (x :: xs) with (decEq b x)
  _ | Yes _ = free b xs
  _ | No _  = x :: free b xs

export
freeRemoves : (b : Block) -> (tbl : List Block) -> Not (Elem b (free b tbl))
freeRemoves b [] el = absurd el
freeRemoves b (x :: xs) el with (decEq b x)
  _ | Yes _ = freeRemoves b xs el
  _ | No nbx = case el of
                 Here => nbx Refl
                 There el' => freeRemoves b xs el'

||| No region over a freed block can be MADE (no use after free, at creation). This is a statement
||| about the snapshot `free b tbl`: a `Region` made earlier against `tbl` is not invalidated by the
||| free. Keeping regions current is the caller's job; each guest holds a region for one call only.
export
noRegionAfterFree : (b : Block) -> (tbl, locks : List Block) ->
                    (r : Region (free b tbl) locks) -> Not (blk r = b)
noRegionAfterFree b tbl locks r eq = freeRemoves b tbl (replace {p = \x => Elem x (free b tbl)} eq (live r))

||| No region over a lent block can be MADE (no aliasing, at creation): lending a region's block to
||| it puts the block in `locks`, and no second region over it can then be made against those
||| locks. As with free, a region made against an earlier lock list is not invalidated.
export
noRegionOverLocked : (tbl, locks : List Block) -> (b : Block) -> Elem b locks ->
                     (r : Region tbl locks) -> Not (blk r = b)
noRegionOverLocked tbl locks b lk r eq = unlocked r (replace {p = \x => Elem x locks} (sym eq) lk)

--------------------------------------------------------------------------------
-- In-bounds, round trip and frame for regions
--------------------------------------------------------------------------------

||| Every live block lies inside a memory of `ms` bytes.
public export
WellFormed : Nat -> List Block -> Type
WellFormed ms tbl = (b : Block) -> Elem b tbl -> LTE (base b + len b) ms

||| IN-BOUNDS: every byte a region touches is inside its block and inside memory.
export
regionInBounds : {ms : Nat} -> {tbl, locks : List Block} -> WellFormed ms tbl -> (r : Region tbl locks) -> (i : Nat) ->
                 LTE (addr r) i -> LT i (addr r + count r * 4) ->
                 (LTE (base (blk r)) i, LT i (base (blk r) + len (blk r)), LT i ms)
regionInBounds wf r i lo hi =
  let inBlk = transitive hi (snd (within r)) in
  (transitive (fst (within r)) lo, inBlk, transitive inBlk (wf (blk r) (live r)))

public export
writeRegion : F32Codec f -> (r : Region tbl locks) -> Vect (count r) f -> Mem -> Mem
writeRegion c r xs m = writeElems c (addr r) xs m

public export
readRegion : F32Codec f -> (r : Region tbl locks) -> Mem -> Vect (count r) f
readRegion c r m = readElems c (addr r) (count r) m

||| ROUND TRIP through a region, modulo the trusted codec.
export
regionRoundTrip : (c : F32Codec f) -> (r : Region tbl locks) -> (xs : Vect (count r) f) -> (m : Mem) ->
                  readRegion c r (writeRegion c r xs m) = xs
regionRoundTrip c r xs m = readWriteElems c (addr r) xs m

||| FRAME: writing a region changes no byte outside its block.
export
regionFrame : (c : F32Codec f) -> (r : Region tbl locks) -> (xs : Vect (count r) f) -> (m : Mem) ->
              (i : Nat) -> Either (LT i (base (blk r))) (LTE (base (blk r) + len (blk r)) i) ->
              writeRegion c r xs m i = m i
regionFrame c r xs m i (Left below) =
  elemsFrameBelow c (addr r) i xs m (transitive below (fst (within r)))
regionFrame c r xs m i (Right above) =
  elemsFrameAbove c (addr r) i xs m (transitive (snd (within r)) above)

--------------------------------------------------------------------------------
-- Witnesses: the cases the Zig buffer guest was probed with (2026-12-01), decided here
--------------------------------------------------------------------------------

||| Two live 8-byte blocks with a gap, as a bump allocator with 16-byte alignment lays them out.
public export
probeTable : List Block
probeTable = [MkBlock 16 8, MkBlock 32 8]

||| Building a well-formed table one block at a time.
export
wfNil : WellFormed ms []
wfNil _ e = absurd e

export
wfCons : {0 b : Block} -> LTE (base b + len b) ms -> WellFormed ms tbl -> WellFormed ms (b :: tbl)
wfCons p w _ Here = p
wfCons p w x (There e) = w x e

||| The table fits a 64-byte memory.
export
probeWellFormed : WellFormed 64 Region.probeTable
probeWellFormed = wfCons (lteReflectsLTE 24 64 Refl) (wfCons (lteReflectsLTE 40 64 Refl) wfNil)

||| Two values inside the first block: a region exists.
export
probeInBlock : isJust (region Region.probeTable [] 16 2) = True
probeInBlock = Refl

||| Past the first block, over the gap and into the second: refused. (The Zig guest returned
||| the neighbour's data here.)
export
probePastBlock : region Region.probeTable [] 16 6 = Nothing
probePastBlock = Refl

||| Unaligned: refused.
export
probeUnaligned : region Region.probeTable [] 18 1 = Nothing
probeUnaligned = Refl

||| After the second block is freed: refused. (The Zig guest returned stale data.)
export
probeAfterFree : region (free (MkBlock 32 8) Region.probeTable) [] 32 2 = Nothing
probeAfterFree = Refl

||| An address never allocated: refused. (The Zig guest returned 0.)
export
probeNeverAllocated : region Region.probeTable [] 4 1 = Nothing
probeNeverAllocated = Refl

||| The first block is already lent to a region: a second one is refused (no aliasing).
export
probeAliased : region Region.probeTable [MkBlock 16 8] 16 2 = Nothing
probeAliased = Refl

||| The trusted codec is satisfiable: the identity on 4-byte words is one (so the hypothesis is
||| not vacuous). The real f32 codec is wasm's and the host's, not this one.
export
wordCodec : F32Codec (Vect 4 Bits8)
wordCodec = MkF32Codec id id (\_ => Refl)

--------------------------------------------------------------------------------
-- Disjointness: an ALLOCATOR obligation (owner ruling 2026-12-01)
--------------------------------------------------------------------------------

||| Two blocks share no byte.
public export
BlocksDisjoint : Block -> Block -> Type
BlocksDisjoint b c = Either (LTE (base b + len b) (base c)) (LTE (base c + len c) (base b))

||| ALLOCATOR OBLIGATION: distinct live blocks are pairwise disjoint. The theorems above do not
||| need it; the cross-block frame below does. Each guest's allocator must meet it: the Zig guest
||| is tested for it (#135, "a later allocation never overlaps a live block"), the Rust guest's
||| registry is Kani-checked for it (RUST-2, alloc_alignment_and_capacity).
public export
Disjoint : List Block -> Type
Disjoint tbl = (b, c : Block) -> Elem b tbl -> Elem c tbl -> Not (b = c) -> BlocksDisjoint b c

||| CROSS-BLOCK FRAME: when live blocks are disjoint, writing a region changes no byte of any
||| other live block.
export
crossBlockFrame : (c : F32Codec f) -> {tbl, locks : List Block} -> Disjoint tbl ->
                  (r : Region tbl locks) -> (xs : Vect (count r) f) -> (m : Mem) ->
                  (b : Block) -> Elem b tbl -> Not (blk r = b) ->
                  (i : Nat) -> LTE (base b) i -> LT i (base b + len b) ->
                  writeRegion c r xs m i = m i
crossBlockFrame c dj r xs m b el ne i lo hi =
  regionFrame c r xs m i $ case dj (blk r) b (live r) el ne of
    Left before => Right (transitive before lo)
    Right after => Left (transitive hi after)

||| A two-block table whose blocks are disjoint meets the obligation.
export
disjointPair : {0 b0, b1 : Block} -> BlocksDisjoint b0 b1 -> Disjoint [b0, b1]
disjointPair d _ _ Here Here ne = absurd (ne Refl)
disjointPair d _ _ Here (There Here) ne = d
disjointPair d _ _ (There Here) Here ne = either Right Left d
disjointPair d _ _ (There Here) (There Here) ne = absurd (ne Refl)
disjointPair d _ _ (There (There e)) _ ne = absurd e
disjointPair d _ _ Here (There (There e)) ne = absurd e
disjointPair d _ _ (There Here) (There (There e)) ne = absurd e

||| The probe table's blocks are disjoint.
export
probeDisjoint : Disjoint Region.probeTable
probeDisjoint = disjointPair (Left (lteReflectsLTE 24 32 Refl))

--------------------------------------------------------------------------------
-- ABI-6-REF, soundness direction, against a TRANSCRIBED copy of the abstract rule
--------------------------------------------------------------------------------
-- The estate's abstract guest-region rule (standards#1733, draft,
-- docs/proposals/guest-region/GuestRegion.agda) defines, over regions <ptr, len> in bytes:
--   inside r b = ptr b <= ptr r && ptr r + len r <= ptr b + len b
--   valid tbl r = r lies inside one live block of tbl
-- The two functions below transcribe those definitions as relayed on 2026-12-01; the Agda source
-- was not read from this repository. The hub checked this transcription by inspection against
-- GuestRegion.agda at standards@d9716281 (2026-12-01); not mechanised (BRIDGE-PENDING).
-- If the abstract rule changes, this must be redone.

||| Transcribed abstract `inside` for the region <ptr, bytes>.
public export
absInside : (ptr, bytes : Nat) -> Block -> Bool
absInside ptr bytes b = lte (base b) ptr && lte (ptr + bytes) (base b + len b)

||| Transcribed abstract `valid`: the region is inside some live block.
public export
absValid : List Block -> (ptr, bytes : Nat) -> Bool
absValid []        ptr bytes = False
absValid (b :: bs) ptr bytes = absInside ptr bytes b || absValid bs ptr bytes

lteTrue : LTE m n -> lte m n = True
lteTrue LTEZero     = Refl
lteTrue (LTESucc p) = lteTrue p

orRightTrue : (x, y : Bool) -> y = True -> (x || y) = True
orRightTrue True  y _ = Refl
orRightTrue False y p = p

validOfElem : (tbl : List Block) -> Elem b tbl -> (ptr, bytes : Nat) ->
              LTE (base b) ptr -> LTE (ptr + bytes) (base b + len b) ->
              absValid tbl ptr bytes = True
validOfElem (b :: bs) Here ptr bytes lo hi =
  rewrite lteTrue lo in rewrite lteTrue hi in Refl
validOfElem (x :: bs) (There el) ptr bytes lo hi =
  orRightTrue (absInside ptr bytes x) (absValid bs ptr bytes) (validOfElem bs el ptr bytes lo hi)

||| ABI-6-REF, soundness: every region the SNIFs decision makes is `valid` for the abstract rule
||| (as transcribed), as the byte range <addr, 4 * count>. SNIFs is strictly stronger: it also
||| requires 4-alignment and an unlocked block, so it accepts a subset of what `valid` accepts.
export
regionRefinesValid : {tbl, locks : List Block} -> (r : Region tbl locks) ->
                     absValid tbl (addr r) (count r * 4) = True
regionRefinesValid r = validOfElem tbl (live r) (addr r) (count r * 4) (fst (within r)) (snd (within r))
