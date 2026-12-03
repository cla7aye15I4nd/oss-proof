import Zlib.Proof.Deflate.Api.Copy.Copy12
import Zlib.Proof.Inffast.Prologue

/-!
# `deflateCopy` success path: `ds->pending_out = ...` and the `pending` copy (`Zlib.Proof.DeflateApiCopy13`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapi_i64_inRange {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) : IntKind.i64.inRange z = true := by
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

def dapiBytefTy : CTy := .typedef "Bytef" (.typedef "Byte" (.int .u8))

/-- `p - q` on two `Bytef *` into the same block (local copy of the `deflate_rle` lemma). -/
theorem dapi_vcBinary_ptrDiff {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {x y : Nat}
    {K : Val → CTy → Prop} (hb : m.blocks b = some blk) (hx : x ≤ blk.size) (hy : y ≤ blk.size) (hyx : y ≤ x)
    (hk : K (.int .i64 (BitVec.ofInt 64 ((x : Int) - y))) (.int .i64)) :
    vcBinary zlibPointerConfig tags m .sub (.ptr b (Int64.ofNat x)) (.ptr dapiBytefTy)
      (.ptr b (Int64.ofNat y)) (.ptr dapiBytefTy) K := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hxi := int64_ofNat_toInt_dw (n := x) (by omega)
  have hyi := int64_ofNat_toInt_dw (n := y) (by omega)
  have hsz : sizeofTy tags dapiBytefTy = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  unfold vcBinary
  simp only [CTy.unqual, dapiBytefTy, CTy.isPtr, Bool.true_or, Bool.or_true]
  simp only [show (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false from rfl, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  unfold Sem.applyBinary Sem.evalPtrDiff
  simp only [CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_self, ↓reduceIte, beq_self_eq_true, guard_true, hb,
    bind, Option.bind, hxi, hyi]
  have hsz' : sizeofTy tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) = 1 := hsz
  have hg : (decide (0 ≤ (x : Int)) && decide ((x : Int) ≤ (blk.size : Int)) && decide (0 ≤ (y : Int)) &&
      decide ((y : Int) ≤ (blk.size : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hm1 : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
  have hir : IntKind.i64.inRange ((x : Int) - y) = true := dapi_i64_inRange (by omega) (by omega)
  simp only [hsz', hg, guard_true, Sem.ofIntExact, IntKind.signed, ↓reduceIte]
  simp only [hm1, Int.emod_one, beq_self_eq_true, guard_true, Int.ediv_one, hir, ↓reduceIte, Option.map_some]
  exact hk

theorem vcBinary_ptr_add_i64_u8 {cfg tags m b off blk t1 t2 el} {z : Int} {k : Nat}
    (ht1 : t1.unqual = .ptr el) (hel : el.unqual = .int .u8) (_ht2 : t2.unqual = .int .i64)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + k ≤ blk.size)
    (hz : z = k) (hk63 : k < 2 ^ 63) {K : Val → CTy → Prop}
    (hK : K (.ptr b (Int64.ofInt (off.toInt + k))) (.ptr el)) :
    vcBinary cfg tags m .add (.ptr b off) t1 (.int .i64 (BitVec.ofInt 64 z)) t2 K := by
  subst hz
  have h1 := isPtr_of_unqual_ptr ht1
  have hadd := evalPtrAdd_block_u8 (cfg := cfg) (tags := tags) hb h0 hk hel
  have hti : (BitVec.ofInt IntKind.i64.bits (k : Int)).toInt = k := i64_toInt_ofInt (dapi_i64_inRange (by omega) (by omega))
  dsimp only [vcBinary]
  have hne : (BinOp.add == .eq || BinOp.add == .ne) = false := rfl
  rw [hne, Bool.and_false, ite_bool_false]
  unfold Sem.applyBinary
  simp only [h1, Bool.true_or, ↓reduceIte, ht1]
  have hva : Sem.valAsInt? (.int .i64 (BitVec.ofInt 64 (k : Int))) = some (.i64, (k : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, ↓reduceIte]; exact congrArg (fun x => some (IntKind.i64, x)) hti
  simp only [hva, hadd, Option.map_some]
  exact hK

theorem int64_ofInt_zero_add_nat (p : Nat) : Int64.ofInt ((0 : Int64).toInt + (p : Int)) = Int64.ofNat p := by
  rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
  exact (congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 p).symm).symm

/-- `deflateCopy` success path after `ds->pending_out = ...` and the `pending` copy. -/
def DCopyCont5Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := dcRegs dw.stBid cBid sb soff db doff, stack := [], mem := m12, os := os } (dcContAnn.drop 8)

set_option maxHeartbeats 20000000 in
theorem dCopyCont4Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hc5 : DCopyCont5Seg h userExt) :
    DCopyCont4Seg h userExt := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 bW bP bH cnt
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9 hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hret
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsz, wmask, winSize, _, hws', _, _, _, hwb15, hwpow, _,
    hwin2, hwinp, hwinblk, hprvp, hprvblk, _, _, ⟨insH, hbits, hsz', hmask, hshift, hblk, _, _, hhs, _, _, _, hhb16, hhpow, _, _, _, _,
    hhp, hhblk, _, hhperm, hhsize2, _, _, _⟩, ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart,
    lookahead, prevLen, maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, _, _, _, hss, _, _, _,
    _, _, _, _, hins, hslid, hhw, hins_le, _, hhw_le, _, _, _, _, _, _, _, hslid01, _⟩⟩,
    ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid, biUsed, pblk,
    hlb, hpbs, hpbuf, hpout, hpend, hsymb, hsymn, _, _, _, _, _, _, _, hlb128, hlb32k, hpbs4, _, hsymn_le, hpo_le,
    _, _, _, _, _, _, hpblk, _, _, hpsz, _, _, _⟩, _⟩ := hdw.1
  rw [r_ws] at hws'; injection hws' with e; subst e
  subst hbW hbP hbH
  rw [r_lb] at hlb; injection hlb with e; subst e
  rw [r_hs] at hhs; injection hhs with e; subst e
  -- frame for blocks of `mc` other than `db`
  have hl7 : DCLive mc m4 cBid [rvB, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  obtain ⟨stblk, hstb, _⟩ := hst_rw
  rw [show dcContAnn.drop 6 = (dcContAnn.drop 6).headD (.block []) :: (dcContAnn.drop 7).headD (.block []) ::
    (dcContAnn.drop 8).headD (.block []) :: dcContAnn.drop 9 from rfl]
  generalize hR : dcContAnn.drop 9 = R
  dsimp only [dcContAnn, dcRest4C, dcRest3C, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, dcRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hdb_ne_c : db ≠ cBid := fun e => by
    subst e; obtain ⟨_, _, dblk, hdp, hdb0, _⟩ := htc_d; cases hdp; rw [hdb0] at hc_none; cases hc_none
  have hst_c : dw.stBid ≠ cBid := fun e => by rw [e, hc_none] at hstb; cases hstb
  have hst_d : dw.stBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hkeep4 : ∀ x blk, mc.blocks x = some blk → m4.blocks x = some blk := fun x blk hx => by
    have hxc : x ≠ cBid := fun e => by subst e; rw [hc_none] at hx; cases hx
    rw [hl7.2.2.1 x hxc (fun v hv hvx => by
      obtain ⟨_, hn, _⟩ := hl7.2.2.2.1 v hv x hvx; rw [hx] at hn; cases hn)]; exact hx
  have hkeep7 : ∀ x blk, mc.blocks x = some blk → x ≠ db → x ≠ cBid → m7.blocks x = some blk := fun x blk hx hxd hxc =>
    (hmut7.2.1 x hxc).trans ((hmut6.2.1 x hxd).trans ((hoth5 x hxd).trans (hkeep4 x blk hx)))
  have hst7 : m7.blocks dw.stBid = mc.blocks dw.stBid := (hkeep7 _ _ hstb hst_d hst_c).trans hstb.symm
  have hl3 : DCLive mc m3 cBid [.ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    (((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3
  have hW3 := (hl3.2.2.2.1 _ (.tail _ (.tail _ (.head _))) bW rfl)
  have hP3 := (hl3.2.2.2.1 _ (.tail _ (.head _)) bP rfl)
  have hH3 := (hl3.2.2.2.1 _ (.head _) bH rfl)
  have hbW_c : bW ≠ cBid := hW3.2.2
  have hbP_c : bP ≠ cBid := hP3.2.2
  have hbH_c : bH ≠ cBid := hH3.2.2
  have hpw := hl3.2.2.2.2
  have hbW_P : bW ≠ bP := fun e => (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ (.head _) bP rfl (by rw [e])
  have hbH_P : bH ≠ bP := fun e => (List.pairwise_cons.mp hpw).1 _ (.head _) bH rfl (by rw [e])
  have hbH_W : bH ≠ bW := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.head _)) bH rfl (by rw [e])
  have hfr10 : ∀ x, x ≠ bH → x ≠ bP → x ≠ bW → m10.blocks x = m7.blocks x := fun x h1 h2 h3 =>
    (hoth10 x h1).trans ((hoth9 x h2).trans (hoth8 x h3))
  have hsB10 := hsB7.of_blocks_eq (hfr10 cBid (Ne.symm hbH_c) (Ne.symm hbP_c) (Ne.symm hbW_c))
  have hmcx : ∀ x blk, mc.blocks x = some blk → x ≠ bH ∧ x ≠ bP ∧ x ≠ bW := fun x blk hx =>
    ⟨(fun e => by rw [e, hH3.2.1] at hx; cases hx), (fun e => by rw [e, hP3.2.1] at hx; cases hx),
     (fun e => by rw [e, hW3.2.1] at hx; cases hx)⟩
  have hkeep10 : ∀ x blk, mc.blocks x = some blk → x ≠ db → x ≠ cBid → m10.blocks x = some blk := fun x blk hx hd hc =>
    by obtain ⟨a, b, c⟩ := hmcx x blk hx; rw [hfr10 x a b c]; exact hkeep7 x blk hx hd hc
  have hst10 : m10.blocks dw.stBid = mc.blocks dw.stBid := (hkeep10 _ _ hstb hst_d hst_c).trans hstb.symm
  have hpb_c : dw.pbufBid ≠ cBid := fun e => by rw [e, hc_none] at hpblk; cases hpblk
  have hpb_d : dw.pbufBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hpb10 := hkeep10 _ _ hpblk hpb_d hpb_c
  -- the new pending buffer
  obtain ⟨bB, hbB⟩ : ∃ bB, rvB = .ptr bB 0 := by
    rcases zcallocPost_rv hca4 with e | e
    · exact absurd e hB
    · exact e
  subst hbB
  obtain ⟨hbB_m3, _⟩ := zc_fresh hca4
  obtain ⟨bid4, blkB, he4, _, _, _, hbB_a4, _, hbB_p, hbB_sz, _⟩ : ∃ bid blk, Val.ptr bB 0 = .ptr bid 0 ∧
      m3.blocks bid = none ∧ m3.nextBlock ≤ bid ∧ a4.nextBlock = bid + 1 ∧ a4.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 lit).toNat * (BitVec.ofNat 32 4).toNat) % 2 ^ 32 ∧
      True := by
    rcases hca4 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, trivial⟩
  injection he4 with e1; subst e1
  have hne3 : ∀ x, m3.blocks x ≠ none → bB ≠ x := fun x hx e => hx (e ▸ hbB_m3)
  have hsm : ∀ v, (∃ blk, m3.blocks v = some blk ∧ blk.kind = .heap) → m3.blocks v ≠ none := fun v ⟨b, h, _⟩ => by
    rw [h]; exact Option.some_ne_none _
  have hbB_c : bB ≠ cBid := hne3 _ (hsm _ hl3.1)
  have hbB_W : bB ≠ bW := hne3 _ (hsm _ hW3.1)
  have hbB_P : bB ≠ bP := hne3 _ (hsm _ hP3.1)
  have hbB_H : bB ≠ bH := hne3 _ (hsm _ hH3.1)
  have hm3mc : ∀ x blk, mc.blocks x = some blk → m3.blocks x = some blk := fun x blk hx => by
    have hxc : x ≠ cBid := fun e => by subst e; rw [hc_none] at hx; cases hx
    rw [hl3.2.2.1 x hxc (fun v hv hvx => by
      obtain ⟨_, hn, _⟩ := hl3.2.2.2.1 v hv x hvx; rw [hx] at hn; cases hn)]; exact hx
  obtain ⟨_, _, dblk, hdp, hdb0, _⟩ := id htc_d
  cases hdp
  have hbB_d : bB ≠ db := hne3 _ (by rw [hm3mc _ _ hdb0]; exact Option.some_ne_none _)
  have hbB_pb : bB ≠ dw.pbufBid := hne3 _ (by rw [hm3mc _ _ hpblk]; exact Option.some_ne_none _)
  have hbB10 : m10.blocks bB = some blkB := by
    rw [hfr10 bB hbB_H hbB_P hbB_W, hmut7.2.1 bB hbB_c, hmut6.2.1 bB hbB_d, hoth5 bB hbB_d, hmut4.2.1 bB hbB_c]
    exact hbB_a4
  have hbB_size : blkB.size = 4 * lit := by
    rw [hbB_sz]; simp only [BitVec.toNat_ofNat]; omega
  have hpo_lt : pOutOff ≤ 4 * lit := by omega
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "pending_out") rfl (by decide) List.not_mem_nil
    rfl rfl hsB10 (fd := dcFd "pending_out") rfl (by decide) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "pending_buf") rfl (by decide) List.not_mem_nil rfl rfl hsB10
    (fd := dcFd "pending_buf") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst10).trans hpout) ?_
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst10).trans hpbuf) ?_
  dapi_steps
  refine dapi_vcBinary_ptrDiff (x := pOutOff) (y := 0) hpb10 (by omega) (by omega) (Nat.zero_le _) ?_
  refine vcBinary_ptr_add_i64_u8 (k := pOutOff) rfl rfl rfl hbB10 (by decide)
    (by rw [hbB_size]; show 0 + pOutOff ≤ _; omega) (by simp) (by omega) ?_
  refine hsB10.vc_write_match (fld := "pending_out") (fd := dcFd "pending_out") rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .ptr bB (Int64.ofInt ((0 : Int64).toInt + (pOutOff : Int)))) rfl ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m11 _ hsB11 hmut11 => ?_⟩
  rw [int64_ofInt_zero_add_nat] at hsB11
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  have hst11 : m11.blocks dw.stBid = mc.blocks dw.stBid := (hmut11.2.1 _ hst_c).trans hst10
  have hpb11 : m11.blocks dw.pbufBid = some pblk := (hmut11.2.1 _ hpb_c).trans hpb10
  have hbB11 : m11.blocks bB = some blkB := (hmut11.2.1 _ hbB_c).trans hbB10
  rw [h.base.gEnv_lookup_none "memcpy" (by decide),
      (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
      h.prog_fnProtos_memcpy]; dsimp only
  change match (dcSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
  rw [dcSpecs_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "pending_out") rfl (by decide) List.not_mem_nil rfl rfl hsB11
    (fd := dcFd "pending_out") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst11).trans hpout) ?_
  unfold vcCallArgs
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst11).trans
      (readField?_ulg_of_readNatField? (fd := dcFd "pending") hok_d rfl rfl rfl hpend)) ?_
  dapi_steps
  let fmc : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hpd_le : pending ≤ 4 * lit := by omega
  have hco_mc : Sem.coerceCallArgs m11 fmc.paramTys fmc.variadic
      [(.ptr bB (Int64.ofNat pOutOff), (dcFd "pending_out").ty.decay),
       (.ptr dw.pbufBid (Int64.ofNat pOutOff), (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
       (.int .u64 (BitVec.ofNat IntKind.u64.bits pending), .int .u64)] =
      some [.ptr bB (Int64.ofNat pOutOff), .ptr dw.pbufBid (Int64.ofNat pOutOff),
        .int .u64 (BitVec.ofNat IntKind.u64.bits pending)] := by
    have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv : fmc.variadic = false := rfl
    have hv64 : BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofNat IntKind.u64.bits pending).toNat =
        BitVec.ofNat IntKind.u64.bits pending := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; simp only [IntKind.bits]; omega
    rw [hp, hv, coerceCallArgs_memcpy]
    simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, hv64]
  erw [hco_mc]; dsimp only
  have hpd64 : (BitVec.ofNat IntKind.u64.bits pending).toNat = pending := by
    simp only [BitVec.toNat_ofNat]; show pending % 2 ^ 64 = pending; omega
  have hoi : (Int64.ofNat pOutOff).toInt = pOutOff := int64_ofNat_toInt_dw (by omega)
  have hp_in : Mem.inBounds pblk (Int64.ofNat pOutOff) (BitVec.ofNat IntKind.u64.bits pending).toNat = true := by
    rw [hpd64]; exact inBounds_iff.mpr ⟨by rw [hoi]; omega, by rw [hoi]; simp; omega⟩
  have hbB_in : Mem.inBounds blkB (Int64.ofNat pOutOff) (BitVec.ofNat IntKind.u64.bits pending).toNat = true := by
    rw [hpd64]; exact inBounds_iff.mpr ⟨by rw [hoi]; omega, by rw [hoi]; simp; omega⟩
  have hrd : m11.readBytes dw.pbufBid (Int64.ofNat pOutOff) (BitVec.ofNat IntKind.u64.bits pending).toNat =
      some ((List.range (BitVec.ofNat IntKind.u64.bits pending).toNat).map
        (fun i => pblk.bytes ((Int64.ofNat pOutOff).toInt.toNat + i))) := by
    have hp_in0 : Mem.inBounds pblk (Int64.ofNat pOutOff) pending = true := by rw [← hpd64]; exact hp_in
    rw [hpd64]; unfold Mem.readBytes; simp [hpb11, hp_in0]
  refine ⟨⟨bB, dw.pbufBid, _, _, _, _, rfl, by simp [Libc.ptrDisjointOrEq, hbB_pb],
    hrd, validWritableRange_iff.mpr ⟨blkB, hbB11, hbB_p, hbB_in⟩⟩, ?_⟩
  rintro rv12 m12 os12 ⟨bd1, bs1, od1, os1_, n1, hargs12, _, hos12, hnext12, hoth12, hwr12⟩
  subst os12
  injection hargs12 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
  injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
  injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
  obtain ⟨blkB12, hbB12, hwaB⟩ := hwr12 blkB _ hbB11 hrd
  rw [hpd64] at hrd hwaB
  subst hR
  exact hc5 K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit (.ptr bW 0) (.ptr bP 0) (.ptr bH 0) (.ptr bB 0)
    a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s
    hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1
    hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 rfl hnext8 hoth8
    hwcopy rfl hnext9 hoth9 hcntf hpcopy rfl hnext10 hoth10 hhcopy rfl hpout hmut11 hsB11 hnext12 hoth12
    ⟨pending, blkB, blkB12, _, hpend, hbB11, hrd, hbB12, hwaB⟩ hret

theorem deflateCopy_safe_of_cont5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hc5 : DCopyCont5Seg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_cont4 h (dCopyCont4Seg_of h userExt hc5)

end Zlib.Proof.DeflateApi
