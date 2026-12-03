import Zlib.Proof.Deflate.Api.Copy.Copy11

/-!
# `deflateCopy` success path: `zmemcpy(ds->head, ss->head, ds->hash_size * sizeof(Pos))` (`Zlib.Proof.DeflateApiCopy12`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `deflateCopy` success path after the `head` copy. -/
def DCopyCont4Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 : Mem) (bW bP bH : BlockId) (cnt : Nat),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := dcRegs dw.stBid cBid sb soff db doff, stack := [], mem := m10, os := os } (dcContAnn.drop 6)

set_option maxHeartbeats 12000000 in
theorem dCopyCont3Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hc4 : DCopyCont4Seg h userExt) :
    DCopyCont3Seg h userExt := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 bW bP cnt
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9 hoth9 hcntf hpcopy hret
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsz, wmask, winSize, _, hws', _, _, _, hwb15, hwpow, _,
    hwin2, hwinp, hwinblk, hprvp, hprvblk, _, _, ⟨insH, hbits, hsz', hmask, hshift, hblk, _, _, hhs, _, _, _, hhb16, hhpow, _, _, _, _,
    hhp, hhblk, _, hhperm, hhsize2, _, _, _⟩, ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart,
    lookahead, prevLen, maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, _, _, _, hss, _, _, _,
    _, _, _, _, hins, hslid, hhw, hins_le, _, hhw_le, _, _, _, _, _, _, _, hslid01, _⟩⟩, _⟩ := hdw.1
  rw [r_ws] at hws'; injection hws' with e; subst e
  subst hbW hbP
  rw [r_hs] at hhs; injection hhs with e; subst e
  -- frame for blocks of `mc` other than `db`
  have hl7 : DCLive mc m4 cBid [rvB, rvH, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  obtain ⟨stblk, hstb, _⟩ := hst_rw
  rw [show dcContAnn.drop 5 = (dcContAnn.drop 5).headD (.block []) :: (dcContAnn.drop 6).headD (.block []) ::
    dcContAnn.drop 7 from rfl]
  generalize hR : dcContAnn.drop 7 = R
  dsimp only [dcContAnn, dcRest4C, dcRest3C, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, dcRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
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
  rw [h.base.gEnv_lookup_none "memcpy" (by decide),
      (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
      h.prog_fnProtos_memcpy]; dsimp only
  change match (dcSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
  rw [dcSpecs_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  have hl2 : DCLive mc m2 cBid [.ptr bP 0, .ptr bW 0] :=
    ((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2
  have hW2 := (hl2.2.2.2.1 _ (.tail _ (.head _)) bW rfl)
  have hP2 := (hl2.2.2.2.1 _ (.head _) bP rfl)
  have hbW_c : bW ≠ cBid := hW2.2.2
  have hbP_c : bP ≠ cBid := hP2.2.2
  have hbW_P : bW ≠ bP := fun e => (List.pairwise_cons.mp hl2.2.2.2.2).1 _ (.head _) bP rfl (by rw [e])
  have hc9 : m9.blocks cBid = m7.blocks cBid := (hoth9 cBid (Ne.symm hbP_c)).trans (hoth8 cBid (Ne.symm hbW_c))
  have hsB9 := hsB7.of_blocks_eq hc9
  have hst9 : m9.blocks dw.stBid = mc.blocks dw.stBid := by
    have hstP : dw.stBid ≠ bP := fun e => by rw [e, hP2.2.1] at hstb; cases hstb
    have hstW : dw.stBid ≠ bW := fun e => by rw [e, hW2.2.1] at hstb; cases hstb
    rw [hoth9 _ hstP, hoth8 _ hstW]; exact hst7
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "head") rfl (by decide) List.not_mem_nil rfl rfl hsB9
    (fd := dcFd "head") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst9).trans hhp) ?_
  unfold vcCallArgs
  have hhty : (dcFd "hash_size").ty.decay = CTy.int .u32 := rfl
  have hsz2 : sizeofTy prog.tags (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))) = 2 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  obtain ⟨bH, hbH⟩ : ∃ bH, rvH = .ptr bH 0 := by
    rcases zcallocPost_rv hca3 with e | e
    · exact absurd e hH
    · exact e
  subst hbH
  obtain ⟨hbH_m2, _⟩ := zc_fresh hca3
  obtain ⟨bid3, blkH, he3, _, _, _, hbH_a3, _, hbH_p, hbH_sz, _⟩ : ∃ bid blk, Val.ptr bH 0 = .ptr bid 0 ∧
      m2.blocks bid = none ∧ m2.nextBlock ≤ bid ∧ a3.nextBlock = bid + 1 ∧ a3.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 hsize).toNat * (BitVec.ofNat 32 2).toNat) % 2 ^ 32 ∧
      True := by
    rcases hca3 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, trivial⟩
  injection he3 with e1; subst e1
  have hne2 : ∀ x, m2.blocks x ≠ none → bH ≠ x := fun x hx e => hx (e ▸ hbH_m2)
  have hbH_c : bH ≠ cBid := hne2 _ (by obtain ⟨b, h, _⟩ := hl2.1; rw [h]; exact Option.some_ne_none _)
  have hbH_W : bH ≠ bW := hne2 _ (by obtain ⟨⟨b, h, _⟩, _⟩ := hW2; rw [h]; exact Option.some_ne_none _)
  have hbH_P : bH ≠ bP := hne2 _ (by obtain ⟨⟨b, h, _⟩, _⟩ := hP2; rw [h]; exact Option.some_ne_none _)
  have hbH_d : bH ≠ db := hne2 _ (by
    obtain ⟨_, _, dblk, hdp, hdb0, _⟩ := htc_d; cases hdp
    rw [hl2.2.2.1 db hdb_ne_c (fun v hv hvd => by
      obtain ⟨_, hn, _⟩ := hl2.2.2.2.1 v hv db hvd; rw [hdb0] at hn; cases hn), hdb0]
    exact Option.some_ne_none _)
  have hbH9 : m9.blocks bH = some blkH := by
    rw [hoth9 bH hbH_P, hoth8 bH hbH_W, hmut7.2.1 bH hbH_c, hmut6.2.1 bH hbH_d, hoth5 bH hbH_d, hmut4.2.1 bH hbH_c]
    refine zc_keep hca4 ?_
    rw [hmut3.2.1 bH hbH_c]; exact hbH_a3
  have hhs_le : hsize ≤ 65536 := by
    rw [hhpow]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hhb16) (by decide)
  have hbH_size : blkH.size = 2 * hsize := by
    rw [hbH_sz]; simp only [BitVec.toNat_ofNat]; omega
  have hhd_c : dw.headBid ≠ cBid := fun e => by rw [e, hc_none] at hhblk; cases hhblk
  have hhd_d : dw.headBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hhd_W : dw.headBid ≠ bW := fun e => by rw [e, hW2.2.1] at hhblk; cases hhblk
  have hhd_P : dw.headBid ≠ bP := fun e => by rw [e, hP2.2.1] at hhblk; cases hhblk
  have hhd9 : m9.blocks dw.headBid = some hblk := by
    rw [hoth9 _ hhd_P, hoth8 _ hhd_W]; exact hkeep7 _ _ hhblk hhd_d hhd_c
  have hbH_hd : bH ≠ dw.headBid := fun e => hhd_c (by
    exfalso; have := hbH_m2; rw [e, hl2.2.2.1 _ hhd_c (fun v hv hvd => by
      obtain ⟨_, hn, _⟩ := hl2.2.2.2.1 v hv _ hvd; rw [hhblk] at hn; cases hn), hhblk] at this; cases this)
  have hhz : (BitVec.ofNat IntKind.u32.bits hsize).toNat = hsize := by
    simp only [BitVec.toNat_ofNat]; show hsize % 2 ^ 32 = hsize; omega
  iterate 20 (first
    | refine vcExprR_arrow_var_structAt (x := "ds") (fld := "hash_size") rfl (by decide) List.not_mem_nil rfl rfl hsB9
        (fd := dcFd "hash_size") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    | (simp only [hhty, hsz2]; dapi_steps)
    | dapi_steps)
  have hp : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).paramTys =
    [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
  have hv : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)).variadic =
    false := rfl
  have hd : (dcFd "head").ty.decay =
    CTy.ptr (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16)))) := rfl
  generalize hX : (BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofNat IntKind.u32.bits hsize).toNat *
    2#IntKind.u64.bits) = X
  have hXn : X.toNat = 2 * hsize := by
    rw [← hX, hhz, BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [IntKind.bits]; omega
  have hco : Sem.coerceCallArgs m9 [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [(.ptr bH 0, CTy.ptr (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))))),
       (.ptr dw.headBid 0, (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16)))).ptr),
       (.int .u64 X, .int .u64)] = some [.ptr bH 0, .ptr dw.headBid 0, .int .u64 X] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
      IntKind.bits]
    congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt X.isLt
  rw [hp, hv, hd, hco]; dsimp only
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hh_in : Mem.inBounds hblk 0 X.toNat = true := by
    rw [hXn]; exact inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simp; omega⟩
  have hbH_in : Mem.inBounds blkH 0 X.toNat = true := by
    rw [hXn]; exact inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simp; omega⟩
  have hrd : m9.readBytes dw.headBid 0 X.toNat =
      some ((List.range X.toNat).map (fun i => hblk.bytes ((0 : Int64).toInt.toNat + i))) := by
    change BitVec 64 at X
    change Mem.inBounds hblk (0 : Int64) X.toNat = true at hh_in
    unfold Mem.readBytes
    simp [hhd9, guard]
    rw [hh_in]
    rfl
  refine ⟨⟨bH, dw.headBid, 0, 0, _, _, rfl, by simp [Libc.ptrDisjointOrEq, hbH_hd],
    hrd, validWritableRange_iff.mpr ⟨blkH, hbH9, hbH_p, hbH_in⟩⟩, ?_⟩
  rintro rv10 m10 os10 ⟨bd1, bs1, od1, os1_, n1, hargs10, _, hos10, hnext10, hoth10, hwr10⟩
  subst os10
  injection hargs10 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
  injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
  injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
  obtain ⟨blkH10, hbH10, hwaH⟩ := hwr10 blkH _ hbH9 hrd
  rw [hXn] at hrd hwaH
  subst hR
  exact hc4 K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit (.ptr bW 0) (.ptr bP 0) (.ptr bH 0) rvB a1 m1
    a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 bW bP bH cnt hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb
    hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3
    hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 rfl hnext8 hoth8 hwcopy rfl hnext9
    hoth9 hcntf hpcopy rfl hnext10 hoth10 ⟨blkH, blkH10, _, hbH9, hrd, hbH10, hwaH⟩ hret

theorem deflateCopy_safe_of_cont4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hc4 : DCopyCont4Seg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_cont3 h (dCopyCont3Seg_of h userExt hc4)

end Zlib.Proof.DeflateApi
