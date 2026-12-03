import Zlib.Proof.Deflate.Api.Copy.Copy8

/-!
# `deflateCopy` success path: `zmemcpy(ds->window, ss->window, ss->high_water)` (`Zlib.Proof.DeflateApiCopy9`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem readField?_u32_of_readNatField? {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨_, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

theorem readVal_ulg_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (h : Sem.readVal tags m b off (.typedef "ulg" (.int .u64)) = some v) : ∃ bv, v = .int .u64 bv := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, guard, pure, Pure.pure, failure,
    Alternative.failure] at h
  cases hm : m.blocks b with
  | none => rw [hm] at h; cases h
  | some blk =>
    rw [hm] at h; dsimp only at h
    by_cases ha : Mem.isAligned blk off IntKind.u64.align = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)] at h; dsimp only at h
      cases hrb : m.readBytes b off IntKind.u64.bytes with
      | none => rw [hrb] at h; cases h
      | some bs =>
        rw [hrb] at h; dsimp only at h
        cases hdec : Mem.decodeInt IntKind.u64 bs with
        | none => rw [hdec] at h; cases h
        | some bv => rw [hdec] at h; dsimp only at h; injection h with hval; exact ⟨bv, hval.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)] at h; cases h

theorem readField?_ulg_of_readNatField? {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty = .typedef "ulg" (.int .u64))
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    readField? tags m (.ptr b off) stTag fld = some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v =>
    have hrv := readVal_of_readField?_schema hok hty hf hrf
    rw [hfty] at hrv
    obtain ⟨bv, rfl⟩ := readVal_ulg_shape hrv
    unfold readNatField? at hrn; rw [hrf] at hrn
    simp only [IntKind.signed, Bool.not_false, ↓reduceIte, bind, Option.bind] at hrn
    injection hrn with e; subst e
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `deflateCopy` success path after the window copy `zmemcpy(ds->window, ss->window, ss->high_water)`. -/
def DCopyCont2Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 : Mem) (bW : BlockId),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m8, os := os } (dcContAnn.drop 4)

set_option maxHeartbeats 12000000 in
theorem dCopyCont1Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hc2 : DCopyCont2Seg h userExt) :
    DCopyCont1Seg h userExt := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 hret
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsz, wmask, winSize, _, hws', _, _, _, hwb15, hwpow, _,
    hwin2, hwinp, hwinblk, _, _, _, _, _, ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead,
    prevLen, maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hhw, _, _, hhw_le, _⟩⟩, _⟩ := hdw.1
  rw [r_ws] at hws'; injection hws' with e; subst e
  obtain ⟨bW, hbW⟩ : ∃ bW, rvW = .ptr bW 0 := by
    rcases zcallocPost_rv hca1 with e | e
    · exact absurd e hW
    · exact e
  subst hbW
  -- frame for blocks of `mc` other than `db`
  have hl7 : DCLive mc m4 cBid [rvB, rvH, rvP, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  obtain ⟨stblk, hstb, _⟩ := hst_rw
  rw [show dcContAnn.drop 3 = (dcContAnn.drop 3).headD (.block []) :: (dcContAnn.drop 4).headD (.block []) ::
    dcContAnn.drop 5 from rfl]
  generalize hR : dcContAnn.drop 5 = R
  dsimp only [dcContAnn, dcRest4C, dcRest3C, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD]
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
  refine vcExprR_arrow_var_structAt (x := "ds") (fld := "window") rfl (by decide) List.not_mem_nil rfl rfl hsB7
    (fd := dcFd "window") rfl (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dapi_steps
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst7).trans hwinp) ?_
  unfold vcCallArgs
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac)
    (by decide) ((readField?_congr_block prog.tags hst7).trans
      (readField?_ulg_of_readNatField? (fd := dcFd "high_water") hok_d rfl rfl rfl hhw)) ?_
  dapi_steps
  let fmc : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hco_mc : Sem.coerceCallArgs m7 fmc.paramTys fmc.variadic
      [(.ptr bW 0, (dcFd "window").ty.decay),
       (.ptr dw.winBid 0, (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
       (.int .u64 (BitVec.ofNat IntKind.u64.bits highWater), .int .u64)] =
      some [.ptr bW 0, .ptr dw.winBid 0, .int .u64 (BitVec.ofNat IntKind.u64.bits highWater)] := by
    have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv : fmc.variadic = false := rfl
    have hd : (dcFd "window").ty.decay = CTy.ptr (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) := rfl
    rw [hp, hv, hd]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]
    congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  erw [hco_mc]; dsimp only
  -- window block of the source
  obtain ⟨wblk0, hwb0, _, _, hwsz0, _⟩ := hwinblk
  have hwin_c : dw.winBid ≠ cBid := fun e => by rw [e, hc_none] at hwb0; cases hwb0
  have hwin_d : dw.winBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hwin7 := hkeep7 _ _ hwb0 hwin_d hwin_c
  -- the new window block
  obtain ⟨hbW_mcp, blkW, hbW_a1, hbW_k⟩ := zc_fresh hca1
  obtain ⟨bid1, blkW', he1, _, _, _, hbW_a1', _, hbW_p, hbW_sz, _⟩ : ∃ bid blk, Val.ptr bW 0 = .ptr bid 0 ∧
      mcp.blocks bid = none ∧ mcp.nextBlock ≤ bid ∧ a1.nextBlock = bid + 1 ∧ a1.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 wsize).toNat * (BitVec.ofNat 32 2).toNat) % 2 ^ 32 ∧
      True := by
    rcases hca1 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, trivial⟩
  injection he1 with e1; subst e1
  rw [hbW_a1] at hbW_a1'; injection hbW_a1' with e2; subst e2
  have hbW_c : bW ≠ cBid := fun e => by rw [e, hcb] at hbW_mcp; cases hbW_mcp
  have hdb_mcp : mcp.blocks db = mc.blocks db := hoth db hdb_ne_c
  have hbW_d : bW ≠ db := fun e => by
    rw [e, hdb_mcp] at hbW_mcp; obtain ⟨_, _, dblk, hdp, hdb0, _⟩ := htc_d; cases hdp; rw [hdb0] at hbW_mcp; cases hbW_mcp
  have hbW_win : bW ≠ dw.winBid := fun e => by rw [e, hoth _ hwin_c, hwb0] at hbW_mcp; cases hbW_mcp
  have hbW7 : m7.blocks bW = some blkW := by
    rw [hmut7.2.1 bW hbW_c, hmut6.2.1 bW hbW_d, hoth5 bW hbW_d, hmut4.2.1 bW hbW_c]
    refine zc_keep hca4 ?_
    rw [hmut3.2.1 bW hbW_c]; refine zc_keep hca3 ?_
    rw [hmut2.2.1 bW hbW_c]; refine zc_keep hca2 ?_
    rw [hmut1.2.1 bW hbW_c]; exact hbW_a1
  have hws_le : wsize ≤ 32768 := by
    rw [hwpow]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hwb15) (by decide)
  have hbW_size : blkW.size = 2 * wsize := by
    rw [hbW_sz]; simp only [BitVec.toNat_ofNat]; omega
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hwin_in : Mem.inBounds wblk0 0 highWater = true :=
    inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simp; omega⟩
  have hhw64 : (BitVec.ofNat IntKind.u64.bits highWater).toNat = highWater := by
    simp only [BitVec.toNat_ofNat]; show highWater % 2 ^ 64 = highWater; omega
  have hbW_in : Mem.inBounds blkW 0 (BitVec.ofNat IntKind.u64.bits highWater).toNat = true := by
    rw [hhw64]; exact inBounds_iff.mpr ⟨by rw [h0]; exact Int.le_refl 0, by rw [h0]; simp; omega⟩
  have hrd : m7.readBytes dw.winBid 0 (BitVec.ofNat IntKind.u64.bits highWater).toNat =
      some ((List.range highWater).map (fun i => wblk0.bytes ((0 : Int64).toInt.toNat + i))) := by
    rw [hhw64]; unfold Mem.readBytes; simp [hwin7, hwin_in]
  refine ⟨⟨bW, dw.winBid, 0, 0, _, _, rfl, by simp [Libc.ptrDisjointOrEq, hbW_win],
    hrd, validWritableRange_iff.mpr ⟨blkW, hbW7, hbW_p, hbW_in⟩⟩, ?_⟩
  rintro rv8 m8 os8 ⟨bd1, bs1, od1, os1_, n1, hargs8, _, hos8, hnext8, hoth8, hwr8⟩
  subst os8
  injection hargs8 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
  injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
  injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
  obtain ⟨blkW8, hbW8, hwaW⟩ := hwr8 blkW _ hbW7 hrd
  rw [hhw64] at hrd
  subst hR
  exact hc2 K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit (.ptr bW 0) rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4
    m5 m6 m7 m8 bW hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb
    hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 rfl hnext8 hoth8 ⟨highWater, blkW, blkW8, _, hhw, hbW7, hrd, hbW8, hwaW⟩ hret

theorem deflateCopy_safe_of_cont2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hc2 : DCopyCont2Seg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_cont1 h (dCopyCont1Seg_of h userExt hc2)

end Zlib.Proof.DeflateApi
