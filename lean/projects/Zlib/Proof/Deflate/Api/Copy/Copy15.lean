import Zlib.Proof.Deflate.Api.Copy.Copy14
import Zlib.Proof.Trees.Build

/-!
# `deflateCopy` success path: `l_desc` / `d_desc` / `bl_desc` `.dyn_tree` fix-ups and `return Z_OK`
(`Zlib.Proof.DeflateApiCopy15`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.InflateInit

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- The remaining (pure) obligation of `deflateCopy`: after the three `dyn_tree` fix-ups, the copy satisfies
`DCopyPostCore` with `Z_OK` (the copy's `DeflateStateInv`, `data_type`, ownership, `LocalEffect`). -/
def DCopyFinalInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ r : BitVec IntKind.i32.bits, r = 0 → DCopyPostCore prog gEnv m0 os0 mc os db doff r m17

set_option maxHeartbeats 20000000 in
theorem dCopyCont6Seg_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hfin : DCopyFinalInv h userExt) :
    DCopyCont6Seg h userExt := by
  intro K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 bW bP bH bB cnt pOutOff
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5
    hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9 hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout' hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14 hoth14 hscopy hret
  subst hbW hbP hbH hbB
  have hl3 : DCLive mc m3 cBid [.ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    (((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3
  have hbB_c : bB ≠ cBid := fun e => by
    obtain ⟨hn, _⟩ := zc_fresh hca4; obtain ⟨b, hb, _⟩ := hl3.1; rw [e, hb] at hn; cases hn
  have hsB14 := hsB13.of_blocks_eq (hoth14 cBid (Ne.symm hbB_c))
  obtain ⟨cb14, hcb14, hcrw14, hcin14, hcal14⟩ := hsB14.cell
  have hcsz14 : 5968 ≤ cb14.size := by
    have := (inBounds_iff.mp hcin14).2; simpa [show internalStateSchema.size = 5968 from rfl] using this
  have hcba14 : cb14.baseAddr.toNat % 8 = 0 := by
    simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at hcal14; omega
  have hrw : prog.tags = (progOfTUs Zlib.allFiles).tags := h.prog_tags_eq
  have hfd_dyn : treeDescSchema.field? "dyn_tree" = some ⟨"dyn_tree", 0, .ptr ctDataCTy, 8, 8⟩ := rfl
  have hfl_dyn : fieldLayout? prog.tags (.structTy "tree_desc_s") "dyn_tree" = some (0, .ptr ctDataCTy) := by
    rw [h.prog_tags_eq]
    exact treeDescLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hfd_dyn).1
  dsimp only [dcContAnn, dcRest4C, dcRest3C, dcRest2C, dcRestC, dcBodyList, deflateTU_fn_deflateCopy, annotateCStmtAux,
    annotateCStmtListAux, List.drop, dcRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine Zlib.Proof.TreesBuild.vcExprDiscard_treeDesc_write_ptr (v := .ptr cBid 212) h.prog_tags_eq
    (by simp [RegEnv.lookup]) hcb14 (hcrw14 rfl) hcsz14 hcba14 Zlib.Proof.TreesCore.fd_l_desc rfl hfl_dyn rfl rfl
    (by decide) (by decide) (Or.inr ⟨cBid, 212, rfl⟩)
    (Zlib.Proof.TreesBuild.vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hcb14
      Zlib.Proof.TreesCore.fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl⟩)
    (fun m15 hbm15 hld15 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨cb15, hcb15, hm15, _⟩ := hbm15.blkRel cb14 hcb14
  refine Zlib.Proof.TreesBuild.vcExprDiscard_treeDesc_write_ptr (v := .ptr cBid 2504) h.prog_tags_eq
    (by simp [RegEnv.lookup]) hcb15 (hm15.2.2.1.trans (hcrw14 rfl)) (by rw [hm15.1]; exact hcsz14)
    (by rw [hm15.2.2.2.2]; exact hcba14) Zlib.Proof.TreesCore.fd_d_desc rfl hfl_dyn rfl rfl
    (by decide) (by decide) (Or.inr ⟨cBid, 2504, rfl⟩)
    (Zlib.Proof.TreesBuild.vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hcb15
      Zlib.Proof.TreesCore.fd_dyn_dtree rfl (by decide) ⟨rfl, rfl, rfl, rfl⟩)
    (fun m16 hbm16 hld16 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨cb16, hcb16, hm16, _⟩ := hbm16.blkRel cb15 hcb15
  refine Zlib.Proof.TreesBuild.vcExprDiscard_treeDesc_write_ptr (v := .ptr cBid 2748) h.prog_tags_eq
    (by simp [RegEnv.lookup]) hcb16 (hm16.2.2.1.trans (hm15.2.2.1.trans (hcrw14 rfl)))
    (by rw [hm16.1, hm15.1]; exact hcsz14) (by rw [hm16.2.2.2.2, hm15.2.2.2.2]; exact hcba14)
    Zlib.Proof.TreesCore.fd_bl_desc rfl hfl_dyn rfl rfl
    (by decide) (by decide) (Or.inr ⟨cBid, 2748, rfl⟩)
    (Zlib.Proof.TreesBuild.vcExprR_arrow_array h.prog_tags_eq (by simp [RegEnv.lookup]) hcb16
      Zlib.Proof.TreesCore.fd_bl_tree rfl (by decide) ⟨rfl, rfl, rfl, rfl⟩)
    (fun m17 hbm17 hld17 => ?_)
  dsimp only
  dapi_steps
  exact hret _ _ (hfin mc os db doff sb soff dw cBid cblk mcp wsize hsize lit (.ptr bW 0) (.ptr bP 0) (.ptr bH 0)
    (.ptr bB 0) a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib
    htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal
    hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6
    hsD6 hmut7 hsB7 rfl hnext8 hoth8 hwcopy rfl hnext9 hoth9 hcntf hpcopy rfl hnext10 hoth10 hhcopy rfl hpout' hmut11
    hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14 hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17 _ rfl)

theorem deflateCopy_safe_of_finalInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hfin : DCopyFinalInv h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_cont6 h (dCopyCont6Seg_of h userExt hfin)

end Zlib.Proof.DeflateApi
