import Zlib.Proof.Deflate.Api.Copy.Copy15

/-!
# `deflateCopy`: the final obligation `DCopyFinalInv` from the copy's invariant and `data_type`
(`Zlib.Proof.DeflateApiCopy16`)

`dCopyFinalInv_of` proves `LibGlobalsOk`, the ownership facts for the five fresh blocks and the
`LocalEffect` of the whole body; the copy's `DeflateStateInv` (`DCopyFinalState`) and its `data_type`
(`DCopyFinalDt`) remain as named hypotheses.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def DCopyFinalState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    DeflateStateInv prog.tags gEnv m17 (.ptr db doff) ⟨cBid, bW, bP, bH, bB⟩

def DCopyFinalDt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∃ dt, readIntField? prog.tags m17 (.ptr db doff) "z_stream_s" "data_type" = some dt

def DCopyFinalSlack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    DeflateRestSlack prog.tags m17 ⟨cBid, bW, bP, bH, bB⟩

/-- A block is a live heap `.rw` block. -/
def dapiHR (m : Mem) (x : BlockId) : Prop := ∃ blk, m.blocks x = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw

theorem dapiHR_step {m m' : Mem} {z x : BlockId} (hoth : ∀ y, y ≠ z → m'.blocks y = m.blocks y)
    (hz : ∀ blk, m.blocks z = some blk → ∃ blk', m'.blocks z = some blk' ∧ BlockMetaEq blk blk')
    (h : dapiHR m x) : dapiHR m' x := by
  obtain ⟨blk, hb, hk, hp⟩ := h
  by_cases hx : x = z
  · subst hx; obtain ⟨blk', hb', hm⟩ := hz blk hb
    exact ⟨blk', hb', hm.2.2.2.1.trans hk, hm.2.2.1.trans hp⟩
  · exact ⟨blk, (hoth x hx).trans hb, hk, hp⟩

theorem dapiHR_mmr {m m' : Mem} {z x : BlockId} {lo hi : Nat} (h : MemMutRange m m' z lo hi) :
    dapiHR m x → dapiHR m' x :=
  dapiHR_step h.2.1 (fun blk hb => by obtain ⟨blk', h1, h2, _⟩ := h.2.2 blk hb; exact ⟨blk', h1, h2⟩)

theorem dapiHR_blk {m m' : Mem} {z x : BlockId} {P : Nat → Prop} (h : Zlib.Proof.TreesBuild.BlkMut m m' z P) :
    dapiHR m x → dapiHR m' x :=
  dapiHR_step h.otherEq (fun blk hb => by obtain ⟨blk', h1, h2, _⟩ := h.blkRel blk hb; exact ⟨blk', h1, h2⟩)

theorem dapiHR_bwa {m m' : Mem} {z x : BlockId} {blk blk' : Block} {off : Int64} {bs : List MemByte}
    (hoth : ∀ y, y ≠ z → m'.blocks y = m.blocks y) (hb : m.blocks z = some blk) (hb' : m'.blocks z = some blk')
    (hw : BlockWrittenAt blk blk' off bs) : dapiHR m x → dapiHR m' x :=
  dapiHR_step hoth (fun b h => by rw [hb] at h; cases h; exact ⟨blk', hb', hw.1⟩)

theorem dapiHR_zc {m m' : Mem} {i s : BitVec 32} {rv : Val} {x : BlockId} (h : ZcallocPost m i s rv m') :
    dapiHR m x → dapiHR m' x := fun ⟨blk, hb, hk, hp⟩ => ⟨blk, zc_keep h hb, hk, hp⟩

theorem dapiHR_zc_new {m m' : Mem} {i s : BitVec 32} {b : BlockId} (h : ZcallocPost m i s (.ptr b 0) m') :
    dapiHR m' b ∧ m.nextBlock ≤ b := by
  rcases h with ⟨hbad, _⟩ | ⟨bid, blk, he, _, hge, _, hsome, hk, hp, _⟩
  · cases hbad
  · injection he with e; subst e; exact ⟨⟨blk, hsome, hk, hp⟩, hge⟩

theorem dapi_readBytes_length {m : Mem} {b : BlockId} {off : Int64} {n : Nat} {bs : List MemByte}
    (h : m.readBytes b off n = some bs) : bs.length = n := by
  unfold Mem.readBytes at h
  cases hb : m.blocks b with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    by_cases hin : Mem.inBounds blk off n = true
    · simp [hin] at h; subst h; simp
    · simp [hin] at h
      rw [show (guard False : Option Unit) = none from rfl] at h; cases h

theorem dapi_fresh_m0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mc : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mc os) {b : BlockId} (hb : mc.blocks b = none) :
    (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
  have hbi := hlib.2.2
  refine ⟨?_, fun e => ?_⟩
  · cases h0 : m0.blocks b with
    | none => rfl
    | some blk0 =>
      by_cases he : b = os0.errnoBlk
      · obtain ⟨blk, hblk, _⟩ := hbi.errnoValid; rw [hbi.errnoBlkEq, ← he, hb] at hblk; cases hblk
      · have := hbi.roGlobals b (by rw [h0]; rfl) he; rw [hb, h0] at this; cases this
  · obtain ⟨blk, hblk, _⟩ := hbi.errnoValid; rw [hbi.errnoBlkEq, ← e, hb] at hblk; cases hblk

set_option maxHeartbeats 40000000 in
theorem dCopyFinalInv_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hst : DCopyFinalState h userExt) (hdtc : DCopyFinalDt h userExt) (hslc : DCopyFinalSlack h userExt) :
    DCopyFinalInv h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17 r hr
  have hinv := hst mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hdt := hdtc mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hslk := hslc mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  subst hr hbW hbP hbH hbB
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  obtain ⟨_, hBn, hBc⟩ := hlv _ (.head _) bB rfl
  obtain ⟨_, hHn, hHc⟩ := hlv _ (.tail _ (.head _)) bH rfl
  obtain ⟨_, hPn, hPc⟩ := hlv _ (.tail _ (.tail _ (.head _))) bP rfl
  obtain ⟨_, hWn, hWc⟩ := hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl
  have hpw := hl4.2.2.2.2
  have hBH : bB ≠ bH := fun e => (List.pairwise_cons.mp hpw).1 _ (.head _) bB rfl (by rw [e])
  have hBP : bB ≠ bP := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.head _)) bB rfl (by rw [e])
  have hBW : bB ≠ bW := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.tail _ (.head _))) bB rfl (by rw [e])
  have hpw2 := (List.pairwise_cons.mp hpw).2
  have hHP : bH ≠ bP := fun e => (List.pairwise_cons.mp hpw2).1 _ (.head _) bH rfl (by rw [e])
  have hHW : bH ≠ bW := fun e => (List.pairwise_cons.mp hpw2).1 _ (.tail _ (.head _)) bH rfl (by rw [e])
  have hPW : bP ≠ bW := fun e =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 _ (.head _) bP rfl (by rw [e])
  obtain ⟨_, _, dblk0, hdp, hdb0, hdrw, _, _⟩ := id htc_d
  cases hdp
  have hne_db : ∀ x, mc.blocks x = none → x ≠ db := fun x hx e => by rw [e, hdb0] at hx; cases hx
  -- global frame
  have hfr : ∀ x, x ≠ db → x ≠ cBid → x ≠ bW → x ≠ bP → x ≠ bH → x ≠ bB → m17.blocks x = mc.blocks x := by
    intro x hd hc hw hp hh hb
    rw [hbm17.otherEq x hc, hbm16.otherEq x hc, hbm15.otherEq x hc, hoth14 x hb, hmut13.2.1 x hc, hoth12 x hb,
      hmut11.2.1 x hc, hoth10 x hh, hoth9 x hp, hoth8 x hw, hmut7.2.1 x hc, hmut6.2.1 x hd, hoth5 x hd]
    refine hl4.2.2.1 x hc (fun v hv hvx => ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (injection hvx with e; subst e) <;> simp_all
  have z : ∀ {m m' : Mem} {i s : BitVec 32} {rv : Val}, ZcallocPost m i s rv m' → m.nextBlock ≤ m'.nextBlock := by
    intro m m' i s rv hz
    rcases hz with ⟨_, hro, _⟩ | ⟨bid, _, _, _, hge, hnx, _⟩
    · exact hro.1
    · rw [hnx]; exact Nat.le_succ_of_le hge
  have hn4 : mc.nextBlock ≤ m4.nextBlock := by
    refine Nat.le_trans hnb (Nat.le_trans (z hca1) (Nat.le_trans hmut1.1 ?_))
    refine Nat.le_trans (z hca2) (Nat.le_trans hmut2.1 ?_)
    exact Nat.le_trans (z hca3) (Nat.le_trans hmut3.1 (Nat.le_trans (z hca4) hmut4.1))
  have hn17 : mc.nextBlock ≤ m17.nextBlock := by
    refine Nat.le_trans hn4 (Nat.le_trans hnext5 (Nat.le_trans hmut6.1 (Nat.le_trans hmut7.1 ?_)))
    refine Nat.le_trans hnext8 (Nat.le_trans hnext9 (Nat.le_trans hnext10 (Nat.le_trans hmut11.1 ?_)))
    exact Nat.le_trans hnext12 (Nat.le_trans hmut13.1 (Nat.le_trans hnext14
      (Nat.le_trans hbm15.nextLe (Nat.le_trans hbm16.nextLe hbm17.nextLe))))
  -- the destination block
  have hdb4 : m4.blocks db = mc.blocks db := hl4.2.2.1 db (hne_db _ hc_none).symm (fun v hv hvx => by
    obtain ⟨_, hn, _⟩ := hlv v hv db hvx; rw [hdb0] at hn; cases hn)
  have hdW := (hne_db _ hWn).symm
  have hdP := (hne_db _ hPn).symm
  have hdH := (hne_db _ hHn).symm
  have hdB := (hne_db _ hBn).symm
  have hdC := (hne_db _ hc_none).symm
  have hdb17 : m17.blocks db = m6.blocks db := by
    rw [hbm17.otherEq db hdC, hbm16.otherEq db hdC, hbm15.otherEq db hdC, hoth14 db hdB, hmut13.2.1 db hdC,
      hoth12 db hdB, hmut11.2.1 db hdC, hoth10 db hdH, hoth9 db hdP, hoth8 db hdW, hmut7.2.1 db hdC]
  obtain ⟨dblk, dblk5, bytes, hd4, hrb, hd5, hwd⟩ := hdbytes
  rw [hdb4, hdb0] at hd4; injection hd4 with e; subst e
  obtain ⟨dblk6, hd6, hm6, hby6⟩ := hmut6.2.2 dblk5 hd5
  have hblen := dapi_readBytes_length hrb
  -- heap `.rw` facts for the five fresh blocks
  have s4 : ∀ x, dapiHR m4 x → dapiHR m17 x := by
    intro x hx
    have hd5' : ∀ blk, m4.blocks db = some blk → ∃ blk', m5.blocks db = some blk' ∧ BlockMetaEq blk blk' :=
      fun blk hb => by rw [hdb4, hdb0] at hb; cases hb; exact ⟨dblk5, hd5, hwd.1⟩
    have h5 := dapiHR_step hoth5 hd5' hx
    have h7 := dapiHR_mmr hmut7 (dapiHR_mmr hmut6 h5)
    obtain ⟨hw, blkW, blkW8, _, _, hbW7, _, hbW8, hwW⟩ := hwcopy
    have h8 := dapiHR_bwa hoth8 hbW7 hbW8 hwW h7
    obtain ⟨blkP, blkP9, _, hbP8, _, hbP9, hwP⟩ := hpcopy
    have h9 := dapiHR_bwa hoth9 hbP8 hbP9 hwP h8
    obtain ⟨blkH, blkH10, _, hbH9, _, hbH10, hwH⟩ := hhcopy
    have h10 := dapiHR_bwa hoth10 hbH9 hbH10 hwH h9
    have h11 := dapiHR_mmr hmut11 h10
    obtain ⟨_, blkB, blkB12, _, _, hbB11, _, hbB12, hwB⟩ := hbcopy
    have h12 := dapiHR_bwa hoth12 hbB11 hbB12 hwB h11
    have h13 := dapiHR_mmr hmut13 h12
    obtain ⟨_, blkB13, blkB14, _, _, hbB13, _, hbB14, hwB'⟩ := hscopy
    have h14 := dapiHR_bwa hoth14 hbB13 hbB14 hwB' h13
    exact dapiHR_blk hbm17 (dapiHR_blk hbm16 (dapiHR_blk hbm15 h14))
  have s3 : ∀ x, dapiHR a4 x → dapiHR m17 x := fun x h => s4 x (dapiHR_mmr hmut4 h)
  have s2 : ∀ x, dapiHR a3 x → dapiHR m17 x := fun x h => s3 x (dapiHR_zc hca4 (dapiHR_mmr hmut3 h))
  have s1 : ∀ x, dapiHR a2 x → dapiHR m17 x := fun x h => s2 x (dapiHR_zc hca3 (dapiHR_mmr hmut2 h))
  have s0 : ∀ x, dapiHR a1 x → dapiHR m17 x := fun x h => s1 x (dapiHR_zc hca2 (dapiHR_mmr hmut1 h))
  have hrC : dapiHR m17 cBid := s0 _ (dapiHR_zc hca1 ⟨cblk, hcb, hck, hcp⟩)
  obtain ⟨hrW0, hgW⟩ := dapiHR_zc_new hca1
  obtain ⟨hrP0, hgP⟩ := dapiHR_zc_new hca2
  obtain ⟨hrH0, hgH⟩ := dapiHR_zc_new hca3
  obtain ⟨hrB0, hgB⟩ := dapiHR_zc_new hca4
  have hrW := s0 _ hrW0
  have hrP := s1 _ hrP0
  have hrH := s2 _ hrH0
  have hrB := s3 _ hrB0
  have hn1 : mc.nextBlock ≤ m1.nextBlock := Nat.le_trans hnb (Nat.le_trans (z hca1) hmut1.1)
  have hn2 : mc.nextBlock ≤ m2.nextBlock := Nat.le_trans hn1 (Nat.le_trans (z hca2) hmut2.1)
  have hn3 : mc.nextBlock ≤ m3.nextBlock := Nat.le_trans hn2 (Nat.le_trans (z hca3) hmut3.1)
  have hown : ∀ b ∈ (⟨cBid, bW, bP, bH, bB⟩ : DeflateWitness).ownedList,
      mc.blocks b = none ∧ mc.nextBlock ≤ b ∧ dapiHR m17 b := by
    intro b hb
    simp only [DeflateWitness.ownedList, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc_none, hc_ge, hrC⟩
    · exact ⟨hWn, Nat.le_trans hnb hgW, hrW⟩
    · exact ⟨hPn, Nat.le_trans hn1 hgP, hrP⟩
    · exact ⟨hHn, Nat.le_trans hn2 hgH, hrH⟩
    · exact ⟨hBn, Nat.le_trans hn3 hgB, hrB⟩
  have hnot5 : ∀ b, (mc.blocks b).isSome = true →
      b ≠ cBid ∧ b ≠ bW ∧ b ≠ bP ∧ b ≠ bH ∧ b ≠ bB := by
    intro b hb
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
      simp_all
  have heff : LocalEffect mc m17 os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b ∈ (⟨cBid, bW, bP, bH, bB⟩ : DeflateWitness).ownedList) (fun _ => False) := by
    refine ⟨hn17, rfl, ?_, ?_, fun _ hf => False.elim hf, ?_⟩
    · intro b hbs hnt _ _
      have hbd : b ≠ db := fun e => hnt ⟨_, List.mem_singleton_self _, e.symm⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hnot5 b hbs
      exact hfr b hbd h1 h2 h3 h4 h5
    · intro b blk hb hT _
      have hbd : b = db := by
        rcases hT with ⟨r, hr, hrb⟩ | hf
        · simp at hr; subst hr; exact hrb.symm
        · exact False.elim hf
      subst hbd
      rw [hdb0] at hb; cases hb
      refine ⟨dblk6, hdb17.trans hd6, hwd.1.trans hm6, fun _ i hi => ?_⟩
      have hni : ¬ (doff.toInt.toNat ≤ i ∧ i < doff.toInt.toNat + 112) := fun hh =>
        hi ⟨_, List.mem_singleton_self _, rfl, hh.1, hh.2⟩
      rw [hby6 i (by omega), hwd.2 i]
      split
      · rename_i hh; rw [hblen] at hh; exact absurd hh hni
      · rfl
    · intro b blk hbn hb17
      have hmem : b ∈ (⟨cBid, bW, bP, bH, bB⟩ : DeflateWitness).ownedList := by
        refine Classical.byContradiction fun hnm => ?_
        simp only [DeflateWitness.ownedList, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnm
        obtain ⟨h1, h2, h3, h4, h5⟩ := hnm
        rw [hfr b (hne_db _ hbn) h1 h2 h3 h4 h5, hbn] at hb17; cases hb17
      obtain ⟨_, hge, blk', hb', hk, hp⟩ := hown b hmem
      rw [hb17] at hb'; injection hb' with e; subst e
      exact ⟨hge, mem_lt_nextBlock hb17, Or.inr ⟨hmem, hk, hp⟩⟩
  refine ⟨LibGlobalsOk.of_localEffect_heaps hlib heff (fun _ h => False.elim h)
    (fun rg hrg => by simp at hrg; subst hrg; exact ⟨_, hdb0, hdrw⟩), Or.inl ⟨by decide, ⟨cBid, bW, bP, bH, bB⟩,
    hinv, ⟨hdt, hslk⟩, fun b hb => ?_, heff⟩⟩
  obtain ⟨hbn, _, _⟩ := hown b hb
  obtain ⟨h0, he⟩ := dapi_fresh_m0 hlib hbn
  exact ⟨by rw [hbn]; rfl, h0, he, hne_db _ hbn⟩

end Zlib.Proof.DeflateApi
