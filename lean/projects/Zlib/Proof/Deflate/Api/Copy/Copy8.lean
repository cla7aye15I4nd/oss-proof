import Zlib.Proof.Deflate.Api.Copy.Copy7

/-!
# `deflateCopy`: reduction to the success path (`Zlib.Proof.DeflateApiCopy8`)

`deflateCopy_safe_of_contAnn` discharges the failure path with `dCopyFreeSeg_holds`; only
`DCopyContSeg` on the annotated success path `dcContAnn` remains.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dc_typedCell_of_metaEq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {t : CTy}
    {blk blk' : Block}
    (hc : TypedCell tags m (.ptr b off) t) (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hmeta : BlockMetaEq blk blk') : TypedCell tags m' (.ptr b off) t := by
  obtain ⟨b1, o1, blk1, hp, hb1, hrw, hin, hal⟩ := hc
  cases hp; rw [hb] at hb1; cases hb1
  refine ⟨b, off, blk', rfl, hb', hmeta.2.2.1.trans hrw, ?_, ?_⟩
  · simpa [Mem.inBounds, hmeta.1] using hin
  · simpa [Mem.isAligned, hmeta.2.2.2.2, hmeta.2.1] using hal

def dcContAnn : List AnnStmt := (annotateCStmtListAux {} 0 0 dcRest4C).1

theorem deflateCopy_safe_of_contAnn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hcont : DCopyContSeg h userExt dcContAnn) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract := by
  refine deflateCopy_safe_of_cont h (dCopyFreeSeg_holds h userExt) ?_
  obtain ⟨annB, annTl, e⟩ : ∃ annB annTl, dcContAnn = annB :: annTl := ⟨_, _, rfl⟩
  exact ⟨annB, annTl, by rw [← e]; rfl, e ▸ hcont⟩

/-- `deflateCopy` success path after `zmemcpy(dest, source, sizeof(z_stream))`, `dest->state = ds` and
`ds->strm = dest`: the five buffer copies, the pointer fix-ups, the copy's invariant and `return Z_OK`. -/
def DCopyCont1Seg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (db : BlockId) (doff : Int64) (sb : BlockId) (soff : Int64)
    (dw : DeflateWitness) (cBid : BlockId) (cblk : Block) (mcp : Mem) (wsize hsize lit : Nat)
    (rvW rvP rvH rvB : Val) (a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 : Mem),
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
    (∀ r m', DCopyPostCore prog gEnv m0 os0 mc os db doff r m' → K.onReturn (.int .i32 r) m' os) →
    vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) K
      { regs := [("ss", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("ds", .ptr cBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
          ("source", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
          ("dest", .ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m7, os := os } (dcContAnn.drop 3)

set_option maxHeartbeats 12000000 in
theorem dCopyContSeg_of_cont1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hc1 : DCopyCont1Seg h userExt) :
    DCopyContSeg h userExt dcContAnn := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hret
  have hok_s := zStreamLayoutOK_of_init h
  have hsz_zs : sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) = 112 := by
    rw [← sizeofTy_unqual]; exact hok_s.sizeEq
  have hl4 : DCLive mc m4 cBid [rvB, rvH, rvP, rvW] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hkeep : ∀ x blk, mc.blocks x = some blk → m4.blocks x = some blk := fun x blk hx => by
    have hxc : x ≠ cBid := fun e => by subst e; rw [hc_none] at hx; cases hx
    rw [hl4.2.2.1 x hxc (fun v hv hvx => by
      obtain ⟨_, hn, _⟩ := hl4.2.2.2.1 v hv x hvx; rw [hx] at hn; cases hn)]; exact hx
  obtain ⟨_, _, sblk, hsp, hsb0, _, hsin, _⟩ := id htc_s
  cases hsp
  obtain ⟨_, _, dblk, hdp, hdb0, hdrw, hdin, _⟩ := id htc_d
  cases hdp
  have hdb_ne_c : db ≠ cBid := fun e => by subst e; rw [hdb0] at hc_none; cases hc_none
  dsimp only [dcContAnn, dcRest4C, dcRest3C, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  rw [h.base.gEnv_lookup_none "memcpy" (by decide),
      (show Sem.enumConst? prog.tags "memcpy" = none by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)),
      h.prog_fnProtos_memcpy]; dsimp only
  change match (dcSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
  rw [dcSpecs_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dapi_steps
  rw [hsz_zs]
  let fmc : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hco_mc : Sem.coerceCallArgs m4 fmc.paramTys fmc.variadic
      [(.ptr db doff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
       (.ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))),
       (.int .u64 (BitVec.ofNat IntKind.u64.bits 112), .int .u64)] =
      some [.ptr db doff, .ptr sb soff, .int .u64 (BitVec.ofNat IntKind.u64.bits 112)] := by
    have hp : fmc.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv : fmc.variadic = false := rfl
    rw [hp, hv]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits]; try decide
  erw [hco_mc]; dsimp only
  have hzs : sizeofTy prog.tags (CTy.structTy "z_stream_s") = 112 := hok_s.sizeEq
  rw [hzs] at hsin hdin
  have hsb4 := hkeep sb sblk hsb0
  have hdb4 := hkeep db dblk hdb0
  have hrd : m4.readBytes sb soff 112 =
      some ((List.range 112).map (fun i => sblk.bytes (soff.toInt.toNat + i))) := by
    unfold Mem.readBytes; simp [hsb4, hsin]
  refine ⟨⟨db, sb, doff, soff, 112, _, rfl, by
      simp only [Libc.ptrDisjointOrEq, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
      rcases hdb_ne_sb with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1,
    hrd, validWritableRange_iff.mpr ⟨dblk, hdb4, hdrw, hdin⟩⟩, ?_⟩
  rintro rv_mc m5 os_mc ⟨bd1, bs1, od1, os1_, n1, hargs_mc1, _, hos_mc1, hnext5, hoth5, hwr5⟩
  subst os_mc
  injection hargs_mc1 with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
  injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
  injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
  obtain ⟨dblk5, hdb5, hwa5⟩ := hwr5 dblk _ hdb4 hrd
  have hsD5 := Zlib.Proof.typedCell_to_structAt_zStream h (dc_typedCell_of_metaEq htc_d hdb0 hdb5 hwa5.1)
  dapi_steps
  -- `dest->state = (struct internal_state *)ds;`
  refine vcExprDiscard_assign_arrow_var_structAt (x := "dest") (fld := "state") rfl (by decide) List.not_mem_nil rfl rfl
    hsD5 (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩) rfl (by decide) ?_
  dapi_steps
  refine hsD5.vc_write_match (fld := "state") (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
    rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .ptr cBid 0) rfl ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m6 _ hsD6 hmut6 => ?_⟩
  dsimp only
  have hc6 : m6.blocks cBid = m4.blocks cBid := (hmut6.2.1 cBid (Ne.symm hdb_ne_c)).trans (hoth5 cBid (Ne.symm hdb_ne_c))
  have hsB6 := hsB.of_blocks_eq hc6
  dapi_steps
  -- `ds->strm = dest;`
  refine vcExprDiscard_assign_arrow_var_structAt (x := "ds") (fld := "strm") rfl (by decide) List.not_mem_nil rfl rfl
    hsB6 (fd := dcFd "strm") rfl (by decide) ?_
  dapi_steps
  refine hsB6.vc_write_match (fld := "strm") (fd := dcFd "strm") rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .ptr db doff) rfl ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m7 _ hsB7 hmut7 => ?_⟩
  dsimp only
  exact hc1 K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    ⟨dblk, dblk5, _, hdb4, hrd, hdb5, hwa5⟩ hmut6 hsD6 hmut7 hsB7 hret

theorem deflateCopy_safe_of_cont1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hc1 : DCopyCont1Seg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_contAnn h (dCopyContSeg_of_cont1 h userExt hc1)

end Zlib.Proof.DeflateApi
