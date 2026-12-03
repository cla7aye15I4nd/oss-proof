import Zlib.Proof.Deflate.Api.Copy.Copy17

/-!
# `deflateCopy`: the copied `internal_state` scalars (`Zlib.Proof.DeflateApiCopy18`)

The copy's state block agrees with the source state block outside the fixed-up pointer fields
(`dapiCopyMod`), so every other field reads the same; this gives `DeflateBaseRestExtra` and
`DeflateIdleLookExtra` for the copy. `DCopyFinalState` is reduced to `DCopyFinalCore` (the copy's
`DeflateStateInvCore`) and `DCopyFinalHead` (its `DeflateStrictHeadExtra`).
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def DCopyFinalCore {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    DeflateStateInvCore prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyFinalHead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    DeflateStrictHeadExtra prog.tags m17 ⟨cBid, bW, bP, bH, bB⟩

/-- Byte offsets of the copy's `internal_state` rewritten after the struct copy. -/
def dapiCopyMod (i : Nat) : Prop :=
  i < 8 ∨ (16 ≤ i ∧ i < 24) ∨ (32 ≤ i ∧ i < 40) ∨ (96 ≤ i ∧ i < 104) ∨ (112 ≤ i ∧ i < 128) ∨
  (2904 ≤ i ∧ i < 2912) ∨ (2928 ≤ i ∧ i < 2936) ∨ (2952 ≤ i ∧ i < 2960) ∨ (5888 ≤ i ∧ i < 5896)

/-- Block `x` exists in `m`, is meta-equal to `blk0`, and agrees with `blk0` on bytes satisfying `P`. -/
def dapiBS (m : Mem) (x : BlockId) (blk0 : Block) (P : Nat → Prop) : Prop :=
  ∃ blk, m.blocks x = some blk ∧ BlockMetaEq blk0 blk ∧ ∀ i, P i → blk.bytes i = blk0.bytes i

theorem dapiBS_mmr {m m' : Mem} {x : BlockId} {blk0 : Block} {P : Nat → Prop} {lo hi : Nat}
    (h : MemMutRange m m' x lo hi) (hP : ∀ i, P i → i < lo ∨ hi ≤ i) (hb : dapiBS m x blk0 P) :
    dapiBS m' x blk0 P := by
  obtain ⟨blk, hb1, hm, hby⟩ := hb
  obtain ⟨blk', hb', hm', hby'⟩ := h.2.2 blk hb1
  exact ⟨blk', hb', hm.trans hm', fun i hi => (hby' i (hP i hi)).trans (hby i hi)⟩

theorem dapiBS_eq {m m' : Mem} {x : BlockId} {blk0 : Block} {P : Nat → Prop}
    (h : m'.blocks x = m.blocks x) (hb : dapiBS m x blk0 P) : dapiBS m' x blk0 P := by
  obtain ⟨blk, hb1, hm, hby⟩ := hb
  exact ⟨blk, h.trans hb1, hm, hby⟩

theorem dapiBS_blk {m m' : Mem} {x : BlockId} {blk0 : Block} {P Q : Nat → Prop}
    (h : Zlib.Proof.TreesBuild.BlkMut m m' x Q) (hP : ∀ i, P i → ¬ Q i) (hb : dapiBS m x blk0 P) :
    dapiBS m' x blk0 P := by
  obtain ⟨blk, hb1, hm, hby⟩ := hb
  obtain ⟨blk', hb', hm', hby'⟩ := h.blkRel blk hb1
  exact ⟨blk', hb', hm.trans hm', fun i hi => (hby' i (hP i hi)).trans (hby i hi)⟩

theorem dapi_readField_cross_part {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId}
    {blk1 blk2 : Block} {fld : String} {fd : FieldDesc}
    (hok : StructLayoutOK tags internalStateSchema)
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hba1 : blk1.baseAddr.toNat % 8 = 0) (hba2 : blk2.baseAddr.toNat % 8 = 0)
    (hsz1 : 5968 ≤ blk1.size) (hsz2 : 5968 ≤ blk2.size)
    (hf : internalStateSchema.field? fld = some fd)
    (hna : ∀ e n, fd.ty.unqual ≠ .array e n)
    (hbytes : ∀ i, fd.off ≤ i → i < fd.off + fd.sz → blk2.bytes i = blk1.bytes i) :
    readField? tags m2 (.ptr b2 0) "internal_state" fld = readField? tags m1 (.ptr b1 0) "internal_state" fld := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome fd hmem
  rw [hname] at hfl
  have hsz_fd := (hok.fieldSizesAligns fd hmem).1
  have hle_fd := (hok.fieldMeta hmem).2.1
  have hle' : fd.off + fd.sz ≤ 5968 := hle_fd
  have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt = (fd.off : Int) := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
    exact int64_ofInt_toInt (by omega) (by omega)
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl, hfl]
  dsimp only [bind, Option.bind]
  refine readVal_cross_block hb1 hb2 hba1 hba2 (by rw [hoff_eq]; omega) ?_ ?_ hna ?_
  · rw [hoff_eq, hsz_fd]; simp only [Int.toNat_natCast]; omega
  · rw [hoff_eq, hsz_fd]; simp only [Int.toNat_natCast]; omega
  · intro i hi; rw [hsz_fd] at hi; rw [hoff_eq]; simp only [Int.toNat_natCast]
    exact hbytes _ (by omega) (by omega)

theorem dapi_base_transfer {tags : TypeEnv} {m1 m2 : Mem} {dw1 dw2 : DeflateWitness}
    (hf : ∀ f, f ∈ ["status", "bi_valid", "gzhead", "match_length", "match_available", "lookahead", "level",
        "strategy", "last_flush", "block_start", "strstart", "insert"] →
      readField? tags m2 (.ptr dw2.stBid 0) "internal_state" f = readField? tags m1 (.ptr dw1.stBid 0) "internal_state" f)
    (h : DeflateBaseRestExtra tags m1 dw1) (hi : DeflateIdleLookExtra tags m1 dw1) :
    DeflateBaseRestExtra tags m2 dw2 ∧ DeflateIdleLookExtra tags m2 dw2 := by
  have ei : ∀ f, f ∈ ["status", "bi_valid", "gzhead", "match_length", "match_available", "lookahead", "level",
        "strategy", "last_flush", "block_start", "strstart", "insert"] →
      readIntField? tags m2 (.ptr dw2.stBid 0) "internal_state" f =
        readIntField? tags m1 (.ptr dw1.stBid 0) "internal_state" f := fun f hm => by
    unfold readIntField?; rw [hf f hm]
  have en : ∀ f, f ∈ ["status", "bi_valid", "gzhead", "match_length", "match_available", "lookahead", "level",
        "strategy", "last_flush", "block_start", "strstart", "insert"] →
      readNatField? tags m2 (.ptr dw2.stBid 0) "internal_state" f =
        readNatField? tags m1 (.ptr dw1.stBid 0) "internal_state" f := fun f hm => by
    unfold readNatField?; rw [hf f hm]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨fun st bv a b => h1 st bv (by rwa [ei _ (by simp)] at a) (by rwa [ei _ (by simp)] at b),
    fun hg st a => h2 (by rwa [hf _ (by simp)] at hg) st (by rwa [ei _ (by simp)] at a),
    fun ml ma la lv sg lf bs ss ins a1 a2 a3 a4 a5 a6 a7 a8 a9 => h3 ml ma la lv sg lf bs ss ins
      (by rwa [en _ (by simp)] at a1) (by rwa [ei _ (by simp)] at a2) (by rwa [en _ (by simp)] at a3)
      (by rwa [ei _ (by simp)] at a4) (by rwa [ei _ (by simp)] at a5) (by rwa [ei _ (by simp)] at a6)
      (by rwa [ei _ (by simp)] at a7) (by rwa [en _ (by simp)] at a8) (by rwa [en _ (by simp)] at a9)⟩,
    fun la lv lf bs ss a1 a2 a3 a4 a5 => hi la lv lf bs ss
      (by rwa [en _ (by simp)] at a1) (by rwa [ei _ (by simp)] at a2) (by rwa [ei _ (by simp)] at a3)
      (by rwa [ei _ (by simp)] at a4) (by rwa [en _ (by simp)] at a5)⟩

theorem dapiBS_zc {m m' : Mem} {i s : BitVec 32} {rv : Val} {x : BlockId} {blk0 : Block} {P : Nat → Prop}
    (h : ZcallocPost m i s rv m') (hb : dapiBS m x blk0 P) : dapiBS m' x blk0 P := by
  obtain ⟨blk, hb1, hm, hby⟩ := hb
  exact ⟨blk, zc_keep h hb1, hm, hby⟩

def DCopyFieldEq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (_userExt : ExtHandler) : Prop :=
  ∀ (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
    LibGlobalsOk prog gEnv m0 os0 mc os →
    TypedCell prog.tags mc (.ptr db doff) (.structTy "z_stream_s") →
    (m0.blocks db).isNone = true → db ≠ os0.errnoBlk →
    TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    ((∃ dt, readIntField? prog.tags mc (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags mc dw) → sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList → Zlib.Spec.DisjointByteRanges db doff 112 sb soff 112 → db ∉ dw.ownedList →
    mc.blocks cBid = none → mc.nextBlock ≤ cBid → mc.nextBlock ≤ mcp.nextBlock →
    (∀ x, x ≠ cBid → mcp.blocks x = mc.blocks x) →
    mcp.blocks cBid = some cblk → cblk.kind = .heap → cblk.perm = .rw → 5968 ≤ cblk.size →
    cblk.align = 16 → cblk.baseAddr.toNat % 16 = 0 →
    (∀ stblk, mc.blocks dw.stBid = some stblk → ∀ i < 5968, cblk.bytes i = stblk.bytes i) →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lit →
    ZcallocPost mcp (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvW a1 →
    MemMutRange a1 m1 cBid ((0 : Int64).toInt.toNat + (dcFd "window").off)
      ((0 : Int64).toInt.toNat + (dcFd "window").off + (dcFd "window").sz) →
    ZcallocPost m1 (BitVec.ofNat 32 wsize) (BitVec.ofNat 32 2) rvP a2 →
    MemMutRange a2 m2 cBid ((0 : Int64).toInt.toNat + (dcFd "prev").off)
      ((0 : Int64).toInt.toNat + (dcFd "prev").off + (dcFd "prev").sz) →
    ZcallocPost m2 (BitVec.ofNat 32 hsize) (BitVec.ofNat 32 2) rvH a3 →
    MemMutRange a3 m3 cBid ((0 : Int64).toInt.toNat + (dcFd "head").off)
      ((0 : Int64).toInt.toNat + (dcFd "head").off + (dcFd "head").sz) →
    ZcallocPost m3 (BitVec.ofNat 32 lit) (BitVec.ofNat 32 4) rvB a4 →
    MemMutRange a4 m4 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_buf").off + (dcFd "pending_buf").sz) →
    StructAt prog.tags m4 cBid 0 internalStateSchema true (dcAllocVals wsize hsize lit rvW rvP rvH rvB) →
    rvW ≠ .null → rvP ≠ .null → rvH ≠ .null → rvB ≠ .null →
    m4.nextBlock ≤ m5.nextBlock → (∀ x, x ≠ db → m5.blocks x = m4.blocks x) →
    (∃ dblk dblk5 bytes, m4.blocks db = some dblk ∧ m4.readBytes sb soff 112 = some bytes ∧
      m5.blocks db = some dblk5 ∧ BlockWrittenAt dblk dblk5 doff bytes) →
    MemMutRange m5 m6 db (doff.toInt.toNat + 56) (doff.toInt.toNat + 56 + 8) →
    StructAt prog.tags m6 db doff zStreamSchema true (FieldVals.empty.set "state" (.ptr cBid 0)) →
    MemMutRange m6 m7 cBid ((0 : Int64).toInt.toNat + (dcFd "strm").off)
      ((0 : Int64).toInt.toNat + (dcFd "strm").off + (dcFd "strm").sz) →
    StructAt prog.tags m7 cBid 0 internalStateSchema true
      ((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)) →
    rvW = .ptr bW 0 → m7.nextBlock ≤ m8.nextBlock → (∀ x, x ≠ bW → m8.blocks x = m7.blocks x) →
    (∃ hw blkW blkW8 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "high_water" = some hw ∧
      m7.blocks bW = some blkW ∧ m7.readBytes dw.winBid 0 hw = some bytes ∧
      m8.blocks bW = some blkW8 ∧ BlockWrittenAt blkW blkW8 0 bytes) →
    rvP = .ptr bP 0 → m8.nextBlock ≤ m9.nextBlock → (∀ x, x ≠ bP → m9.blocks x = m8.blocks x) →
    (∃ ss ins, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      (cnt = wsize ∨ (ss - ins ≤ wsize ∧ cnt = ss - ins))) →
    (∃ blkP blkP9 bytes, m8.blocks bP = some blkP ∧ m8.readBytes dw.prevBid 0 (2 * cnt) = some bytes ∧
      m9.blocks bP = some blkP9 ∧ BlockWrittenAt blkP blkP9 0 bytes) →
    rvH = .ptr bH 0 → m9.nextBlock ≤ m10.nextBlock → (∀ x, x ≠ bH → m10.blocks x = m9.blocks x) →
    (∃ blkH blkH10 bytes, m9.blocks bH = some blkH ∧ m9.readBytes dw.headBid 0 (2 * hsize) = some bytes ∧
      m10.blocks bH = some blkH10 ∧ BlockWrittenAt blkH blkH10 0 bytes) →
    rvB = .ptr bB 0 →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) →
    MemMutRange m10 m11 cBid ((0 : Int64).toInt.toNat + (dcFd "pending_out").off)
      ((0 : Int64).toInt.toNat + (dcFd "pending_out").off + (dcFd "pending_out").sz) →
    StructAt prog.tags m11 cBid 0 internalStateSchema true
      (((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))) →
    m11.nextBlock ≤ m12.nextBlock → (∀ x, x ≠ bB → m12.blocks x = m11.blocks x) →
    (∃ pend blkB blkB12 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      m11.blocks bB = some blkB ∧ m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) pend = some bytes ∧
      m12.blocks bB = some blkB12 ∧ BlockWrittenAt blkB blkB12 (Int64.ofNat pOutOff) bytes) →
    MemMutRange m12 m13 cBid ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off)
      ((0 : Int64).toInt.toNat + (dcFd "sym_buf").off + (dcFd "sym_buf").sz) →
    StructAt prog.tags m13 cBid 0 internalStateSchema true
      ((((dcAllocVals wsize hsize lit rvW rvP rvH rvB).set "strm" (.ptr db doff)).set "pending_out"
        (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) →
    m13.nextBlock ≤ m14.nextBlock → (∀ x, x ≠ bB → m14.blocks x = m13.blocks x) →
    (∃ sn blkB13 blkB14 bytes, readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn ∧
      m13.blocks bB = some blkB13 ∧ m13.readBytes dw.pbufBid (Int64.ofNat lit) sn = some bytes ∧
      m14.blocks bB = some blkB14 ∧ BlockWrittenAt blkB13 blkB14 (Int64.ofNat lit) bytes) →
    Zlib.Proof.TreesBuild.BlkMut m14 m15 cBid (fun i => 2904 ≤ i ∧ i < 2904 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m15 cBid (Int64.ofNat 2904) tyr = some (.ptr cBid (Int64.ofNat 212))) →
    Zlib.Proof.TreesBuild.BlkMut m15 m16 cBid (fun i => 2928 ≤ i ∧ i < 2928 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m16 cBid (Int64.ofNat 2928) tyr = some (.ptr cBid (Int64.ofNat 2504))) →
    Zlib.Proof.TreesBuild.BlkMut m16 m17 cBid (fun i => 2952 ≤ i ∧ i < 2952 + 8) →
    (∀ (tyr elr : CTy), tyr.unqual = .ptr elr →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat 2952) tyr = some (.ptr cBid (Int64.ofNat 2748))) →
    ∀ (f : String) (o z : Nat), (dcFd f).off = o → (dcFd f).sz = z →
      internalStateSchema.field? f = some (dcFd f) → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (∀ i, o ≤ i → i < o + z → i < 5968 ∧ ¬ dapiCopyMod i) →
      readField? prog.tags m17 (.ptr cBid 0) "internal_state" f =
        readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f

set_option maxHeartbeats 40000000 in
theorem dCopyFieldEq_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyFieldEq h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  intro f o z ho hz hf hna hrng
  subst hbW hbP hbH hbB
  have hok := internalStateLayoutOK_of_init h
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  have hBc := (hlv _ (.head _) bB rfl).2.2
  have hHc := (hlv _ (.tail _ (.head _)) bH rfl).2.2
  have hPc := (hlv _ (.tail _ (.tail _ (.head _))) bP rfl).2.2
  have hWc := (hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl).2.2
  obtain ⟨_, _, dblk0, hdp, hdb0, _⟩ := id htc_d
  cases hdp
  have hdC : cBid ≠ db := fun e => by rw [e, hdb0] at hc_none; cases hc_none
  let P : Nat → Prop := fun i => i < 5968 ∧ ¬ dapiCopyMod i
  have b0 : dapiBS mcp cBid cblk P := ⟨cblk, hcb, BlockMetaEq.refl _, fun _ _ => rfl⟩
  have rng : ∀ lo hi : Nat, (∀ i, P i → i < lo ∨ hi ≤ i) → ∀ i, P i → i < lo ∨ hi ≤ i := fun _ _ h => h
  have b4 : dapiBS m4 cBid cblk P := by
    have r1 := dapiBS_mmr hmut1 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 96 ∨ 96 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca1 b0)
    have r2 := dapiBS_mmr hmut2 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 112 ∨ 112 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca2 r1)
    have r3 := dapiBS_mmr hmut3 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 120 ∨ 120 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca3 r2)
    exact dapiBS_mmr hmut4 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 16 ∨ 16 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) (dapiBS_zc hca4 r3)
  have b17 : dapiBS m17 cBid cblk P := by
    have r6 := dapiBS_eq (hmut6.2.1 cBid hdC) (dapiBS_eq (hoth5 cBid hdC) b4)
    have r7 := dapiBS_mmr hmut7 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 0 ∨ 0 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) r6
    have r10 := dapiBS_eq (hoth10 cBid (Ne.symm hHc)) (dapiBS_eq (hoth9 cBid (Ne.symm hPc))
      (dapiBS_eq (hoth8 cBid (Ne.symm hWc)) r7))
    have r11 := dapiBS_mmr hmut11 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 32 ∨ 32 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega) r10
    have r13 := dapiBS_mmr hmut13 (fun i hi => by
      obtain ⟨_, hm⟩ := hi; show i < 5888 ∨ 5888 + 8 ≤ i; simp only [dapiCopyMod] at hm; omega)
      (dapiBS_eq (hoth12 cBid (Ne.symm hBc)) r11)
    have r14 := dapiBS_eq (hoth14 cBid (Ne.symm hBc)) r13
    have r15 := dapiBS_blk hbm15 (fun i hi hq => by
      obtain ⟨_, hm⟩ := hi; simp only [dapiCopyMod] at hm; omega) r14
    have r16 := dapiBS_blk hbm16 (fun i hi hq => by
      obtain ⟨_, hm⟩ := hi; simp only [dapiCopyMod] at hm; omega) r15
    exact dapiBS_blk hbm17 (fun i hi hq => by
      obtain ⟨_, hm⟩ := hi; simp only [dapiCopyMod] at hm; omega) r16
  obtain ⟨cb17, hcb17, hm17, hby17⟩ := b17
  obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
  have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
  obtain ⟨blk', hb', _, hin', hal'⟩ := hsA.cell
  rw [hstb] at hb'; cases hb'
  have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
    have := hal'; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
  have hsz1 : 5968 ≤ stblk.size := by
    have := (inBounds_iff.mp hin').2; simpa [show internalStateSchema.size = 5968 from rfl] using this
  refine dapi_readField_cross_part hok hstb hcb17 hba1 (by rw [hm17.2.2.2.2]; omega) hsz1
    (by rw [hm17.1]; exact hcsz) hf hna (fun i h1 h2 => ?_)
  rw [← ho, ← hz] at hrng
  obtain ⟨hlt, hnm⟩ := hrng i h1 h2
  rw [hby17 i ⟨hlt, hnm⟩]
  exact hcby stblk hstb i hlt

set_option maxHeartbeats 40000000 in
theorem dCopyFinalState_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hcore : DCopyFinalCore h userExt) (hhead : DCopyFinalHead h userExt) : DCopyFinalState h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hcore' := hcore mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hhead' := hhead mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hfe := dCopyFieldEq_holds h userExt mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hbt := dapi_base_transfer (m1 := mc) (m2 := m17) (dw1 := dw) (dw2 := ⟨cBid, bW, bP, bH, bB⟩) ?_ hdw.2.1 hdw.2.2.2
  · exact ⟨hcore', hbt.1, hhead', hbt.2⟩
  intro f hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hfe "status" 8 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "bi_valid" 5940 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "gzhead" 56 8 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "match_length" 160 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "match_available" 168 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "lookahead" 180 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "level" 196 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "strategy" 200 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "last_flush" 76 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "block_start" 152 8 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "strstart" 172 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "insert" 5932 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)

theorem dapi_slack_transfer {tags : TypeEnv} {m1 m2 : Mem} {dw1 dw2 : DeflateWitness}
    (hf : ∀ f, f ∈ restSlackFields →
      readField? tags m2 (.ptr dw2.stBid 0) "internal_state" f = readField? tags m1 (.ptr dw1.stBid 0) "internal_state" f)
    (h : DeflateRestSlack tags m1 dw1) : DeflateRestSlack tags m2 dw2 := by
  intro a b c d e g k l n o q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ei : ∀ f, f ∈ restSlackFields → readIntField? tags m2 (.ptr dw2.stBid 0) "internal_state" f =
      readIntField? tags m1 (.ptr dw1.stBid 0) "internal_state" f := fun f hm => by unfold readIntField?; rw [hf f hm]
  have en : ∀ f, f ∈ restSlackFields → readNatField? tags m2 (.ptr dw2.stBid 0) "internal_state" f =
      readNatField? tags m1 (.ptr dw1.stBid 0) "internal_state" f := fun f hm => by unfold readNatField?; rw [hf f hm]
  rw [en "lookahead" (by simp [restSlackFields])]
  exact h a b c d e g k l n o q (by rwa [en _ (by simp [restSlackFields])] at h1) (by rwa [en _ (by simp [restSlackFields])] at h2)
    (by rwa [en _ (by simp [restSlackFields])] at h3) (by rwa [ei _ (by simp [restSlackFields])] at h4)
    (by rwa [ei _ (by simp [restSlackFields])] at h5) (by rwa [ei _ (by simp [restSlackFields])] at h6)
    (by rwa [ei _ (by simp [restSlackFields])] at h7) (by rwa [en _ (by simp [restSlackFields])] at h8)
    (by rwa [en _ (by simp [restSlackFields])] at h9) (by rwa [ei _ (by simp [restSlackFields])] at h10)
    (by rwa [ei _ (by simp [restSlackFields])] at h11)

set_option maxHeartbeats 40000000 in
theorem dCopyFinalSlack_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyFinalSlack h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hfe := dCopyFieldEq_holds h userExt mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  refine dapi_slack_transfer (m1 := mc) (dw1 := dw) (fun f hmem => ?_) hdt_s.2
  simp only [restSlackFields, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hfe "sym_next" 5900 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "sym_end" 5904 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "strstart" 172 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "block_start" 152 8 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "level" 196 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "bi_valid" 5940 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "match_available" 168 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "prev_length" 184 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "match_length" 160 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "status" 8 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "last_flush" 76 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)
  · exact hfe "lookahead" 180 4 rfl rfl rfl (fun e n h => by cases h) (by intro i h1 h2; simp only [dapiCopyMod]; omega)

theorem deflateCopy_safe_of_core {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hcore : DCopyFinalCore h userExt) (hhead : DCopyFinalHead h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_state h (dCopyFinalState_of h userExt hcore hhead) (dCopyFinalSlack_holds h userExt)

end Zlib.Proof.DeflateApi
