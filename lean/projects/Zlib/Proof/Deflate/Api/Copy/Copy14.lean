import Zlib.Proof.Deflate.Api.Copy.Copy13

/-!
# `deflateCopy` success path: `ds->sym_buf = ...` and the symbol copy (`Zlib.Proof.DeflateApiCopy14`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `deflateCopy` success path after `ds->sym_buf = ds->pending_buf + ds->lit_bufsize` and the symbol copy. -/
def DCopyCont6Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 : Mem) (bW bP bH bB : BlockId) (cnt pOutOff : Nat),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := dcRegs dw.stBid cBid sb soff db doff, stack := [], mem := m14, os := os } (dcContAnn.drop 10)

set_option maxHeartbeats 20000000 in
theorem dCopyCont5Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hc6 : DCopyCont6Seg h userExt) :
    DCopyCont5Seg h userExt := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 bW bP bH bB cnt pOutOff
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9 hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout' hmut11 hsB11 hnext12 hoth12 hbcopy hret
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsz, wmask, winSize, _, hws', _, _, _, hwb15, hwpow, _,
    hwin2, hwinp, hwinblk, hprvp, hprvblk, _, _, ⟨insH, hbits, hsz', hmask, hshift, hblk, _, _, hhs, _, _, _, hhb16, hhpow, _, _, _, _,
    hhp, hhblk, _, hhperm, hhsize2, _, _, _⟩, ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart,
    lookahead, prevLen, maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, _, _, _, hss, _, _, _,
    _, _, _, _, hins, hslid, hhw, hins_le, _, hhw_le, _, _, _, _, _, _, _, hslid01, _⟩⟩,
    ⟨litBuf, pbufSize, _pOut, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid, biUsed, pblk,
    hlb, hpbs, hpbuf, hpout, hpend, hsymb, hsymn, _, _, _, _, _, _, _, hlb128, hlb32k, hpbs4, hsyme3, hsymn_le, hpo_le,
    _, _, _, _, _, _, hpblk, _, _, hpsz, _, _, _⟩, _⟩ := hdw.1
  rw [r_ws] at hws'; injection hws' with e; subst e
  subst hbW hbP hbH
  rw [r_lb] at hlb; injection hlb with e; subst e
  rw [r_hs] at hhs; injection hhs with e; subst e
  -- frame for blocks of `mc` other than `db`
  have hl7 : DCLive mc m4 cBid [rvB, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  obtain ⟨stblk, hstb, _⟩ := hst_rw
  rw [show dcContAnn.drop 8 = (dcContAnn.drop 8).headD (.block []) :: (dcContAnn.drop 9).headD (.block []) ::
    (dcContAnn.drop 10).headD (.block []) :: dcContAnn.drop 11 from rfl]
  generalize hR : dcContAnn.drop 11 = R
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
  have hfr12 : ∀ x, x ≠ bB → x ≠ cBid → m12.blocks x = m10.blocks x := fun x h1 h2 =>
    (hoth12 x h1).trans (hmut11.2.1 x h2)
  have hsB12 := hsB11.of_blocks_eq (hoth12 cBid (Ne.symm hbB_c))
  have hbB_st : bB ≠ dw.stBid := hne3 _ (by rw [hm3mc _ _ hstb]; exact Option.some_ne_none _)
  have hst12 : m12.blocks dw.stBid = mc.blocks dw.stBid := (hfr12 _ (Ne.symm hbB_st) hst_c).trans hst10
  obtain ⟨pend, blkB', blkB12, bytesB, hpend', hbB11', _, hbB12, hwaB⟩ := hbcopy
  have hblkB' : blkB' = blkB := by
    rw [hmut11.2.1 bB hbB_c, hbB10] at hbB11'; injection hbB11' with e'; exact e'.symm
  have hbB12sz : blkB12.size = 4 * lit := by
    have := hwaB.1.1; rw [hmut11.2.1 bB hbB_c, hbB10] at hbB11'; injection hbB11' with e; subst e; omega
  have hpb12 : m12.blocks dw.pbufBid = some pblk := (hfr12 _ (Ne.symm hbB_pb) hpb_c).trans hpb10
  have hlt : (dcFd "lit_bufsize").ty.decay = CTy.int .u32 := rfl
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "sym_buf") rfl (by decide) List.not_mem_nil
    rfl rfl hsB12 (fd := dcFd "sym_buf") rfl (by decide) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "pending_buf") rfl (by decide) List.not_mem_nil rfl rfl hsB12
    (fd := dcFd "pending_buf") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "lit_bufsize") rfl (by decide) List.not_mem_nil rfl rfl hsB12
    (fd := dcFd "lit_bufsize") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  have hlit32 : lit < 2 ^ 32 := by omega
  rw [applyBinary_ptr_add_u32 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl rfl rfl hbB12
    (by decide) (by rw [hbB12sz]; show 0 + lit ≤ _; omega) hlit32]
  dsimp only
  refine hsB12.vc_write_match (fld := "sym_buf") (fd := dcFd "sym_buf") rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .ptr bB (Int64.ofInt ((0 : Int64).toInt + (lit : Int)))) rfl ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m13 _ hsB13 hmut13 => ?_⟩
  rw [int64_ofInt_zero_add_nat] at hsB13
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  have hst13 : m13.blocks dw.stBid = mc.blocks dw.stBid := (hmut13.2.1 _ hst_c).trans hst12
  have hpb13 : m13.blocks dw.pbufBid = some pblk := (hmut13.2.1 _ hpb_c).trans hpb12
  have hbB13 : m13.blocks bB = some blkB12 := (hmut13.2.1 _ hbB_c).trans hbB12
  rw [h.base.gEnv_lookup_none "memcpy" (by decide),
      (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
      h.prog_fnProtos_memcpy]; dsimp only
  change match (dcSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
  rw [dcSpecs_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "sym_buf") rfl (by decide) List.not_mem_nil rfl rfl hsB13
    (fd := dcFd "sym_buf") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst13).trans hsymb) ?_
  unfold vcCallArgs
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst13).trans
      (readField?_u32_of_readNatField? (fd := dcFd "sym_next") hok_d rfl rfl rfl hsymn)) ?_
  dapi_steps
  have hp : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).paramTys =
    [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
  have hv : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).variadic =
    false := rfl
  rw [hp, hv, coerceCallArgs_memcpy]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  have hsn_le : lit + symNext ≤ 4 * lit := by omega
  generalize hN : BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofNat IntKind.u32.bits symNext).toNat = N
  have hNn : N.toNat = symNext := by
    rw [← hN, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; simp only [IntKind.bits]; omega
  have hoi : (Int64.ofNat lit).toInt = lit := int64_ofNat_toInt_dw (by omega)
  have hp_in0 : Mem.inBounds pblk (Int64.ofNat lit) symNext = true :=
    inBounds_iff.mpr ⟨by rw [hoi]; omega, by rw [hoi]; simp; omega⟩
  have hbB_in : Mem.inBounds blkB12 (Int64.ofNat lit) N.toNat = true := by
    rw [hNn]; exact inBounds_iff.mpr ⟨by rw [hoi]; omega, by rw [hoi]; simp; omega⟩
  have hrd : m13.readBytes dw.pbufBid (Int64.ofNat lit) N.toNat =
      some ((List.range symNext).map (fun i => pblk.bytes ((Int64.ofNat lit).toInt.toNat + i))) := by
    rw [hNn]; unfold Mem.readBytes; simp [hpb13, hp_in0]
  refine ⟨⟨bB, dw.pbufBid, _, _, _, _, rfl, by simp [Libc.ptrDisjointOrEq, hbB_pb],
    hrd, validWritableRange_iff.mpr ⟨blkB12, hbB13, by
      have e := hwaB.1.2.2.1; rw [hblkB'] at e; first | (rw [← e]; exact hbB_p) | (rw [e]; exact hbB_p), hbB_in⟩⟩, ?_⟩
  rintro rv14 m14 os14 ⟨bd1, bs1, od1, os1_, n1, hargs14, _, hos14, hnext14, hoth14, hwr14⟩
  subst os14
  injection hargs14 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
  injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
  injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
  obtain ⟨blkB14, hbB14, hwaB14⟩ := hwr14 blkB12 _ hbB13 hrd
  rw [hNn] at hrd
  subst hR
  exact hc6 K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit (.ptr bW 0) (.ptr bP 0) (.ptr bH 0) (.ptr bB 0)
    a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err
    htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs
    r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 rfl
    hnext8 hoth8 hwcopy rfl hnext9 hoth9 hcntf hpcopy rfl hnext10 hoth10 hhcopy rfl hpout' hmut11 hsB11 hnext12
    hoth12 ⟨pend, blkB', blkB12, bytesB, hpend', hbB11', ‹_›, hbB12, hwaB⟩ hmut13 hsB13 hnext14 hoth14
    ⟨symNext, blkB12, blkB14, _, hsymn, hbB13, hrd, hbB14, hwaB14⟩ hret

theorem deflateCopy_safe_of_cont6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hc6 : DCopyCont6Seg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_cont5 h (dCopyCont5Seg_of h userExt hc6)

end Zlib.Proof.DeflateApi
