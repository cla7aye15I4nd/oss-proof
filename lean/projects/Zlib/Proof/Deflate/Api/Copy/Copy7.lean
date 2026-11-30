import Zlib.Proof.Deflate.Api.Copy.Copy6

/-!
# `deflateCopy` failure path (`Zlib.Proof.DeflateApiCopy7`): `dCopyFreeSeg_holds` proves `DCopyFreeSeg`
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof
  Zlib.Proof.InflateInit Zlib.Proof.InflateAux Zlib.Proof.InflateSyncCopy

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 40000000 in
theorem dCopyFreeSeg_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyFreeSeg h userExt := by
  intro _K mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 k
    hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz
    hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2 hca3 hmut3 hca4 hmut4 hsB _ hret
  have hl4 : DCLive mc m4 cBid [rvB, rvH, rvP, rvW] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  obtain ⟨sblk0, hsb0⟩ : ∃ sblk0, mc.blocks sb = some sblk0 := by
    rcases htc_s with ⟨_, _, sblk, hp, hsb, _⟩; cases hp; exact ⟨sblk, hsb⟩
  have hsb_ne : sb ≠ cBid := fun e => by subst e; rw [hsb0] at hc_none; cases hc_none
  have hsb4 : m4.blocks sb = mc.blocks sb :=
    hl4.2.2.1 sb hsb_ne (fun v hv hvs => by
      obtain ⟨_, hn, _⟩ := hl4.2.2.2.1 v hv sb hvs; rw [hsb0] at hn; cases hn)
  have hs_za := hdw.1.2.2.2.1
  have hs_zf := hdw.1.2.2.2.2.1
  obtain ⟨op0, hs_op, hop_ok⟩ := hdw.1.2.2.2.2.2.1
  have hsb_keep : ∀ (v : Val) (mA mB : Mem), mc.blocks sb = some sblk0 → (∀ x, v ≠ .ptr x 0 → mB.blocks x = mA.blocks x) →
      (∀ x, v = .ptr x 0 → mc.blocks x = none) → mB.blocks sb = mA.blocks sb := fun v mA mB _ hfr hn =>
    hfr sb (fun e => by rw [hn sb e] at hsb0; cases hsb0)
  dsimp only [dcFreeBlockAnn]
  rw [show (annotateCStmtAux {} 0 1 dcFreeBlockC).1 = AnnStmt.block (dcTryFreeAnn "pending_buf" ::
      dcTryFreeAnn "head" :: dcTryFreeAnn "prev" :: dcTryFreeAnn "window" ::
      (annotateCStmtListAux {} 0 1 (match dcFreeBlockC with
        | .block (_ :: _ :: _ :: _ :: rest) => rest | _ => [])).1) from rfl]
  rw [vcStmtGen_block_cons_mk]
  change vcStmtListGen true prog zlibPointerConfig (dcSpecs h userExt).toContracts gEnv (.int .i32) _
    { regs := dcRegs dw.stBid cBid sb soff db doff, stack := [], mem := m4, os := os } _
  have hsbn : mc.blocks sb ≠ none := by rw [hsb0]; exact Option.some_ne_none _
  have z : ∀ {m m' : Mem} {i s : BitVec 32} {rv : Val}, ZcallocPost m i s rv m' → m.nextBlock ≤ m'.nextBlock := by
    intro m m' i s rv hz
    rcases hz with ⟨_, hro, _⟩ | ⟨bid, _, _, _, hge, hnx, _⟩
    · exact hro.1
    · rw [hnx]; exact Nat.le_succ_of_le hge
  have hnb4 : mc.nextBlock ≤ m4.nextBlock := by
    refine Nat.le_trans hnb (Nat.le_trans (z hca1) (Nat.le_trans hmut1.1 ?_))
    refine Nat.le_trans (z hca2) (Nat.le_trans hmut2.1 ?_)
    exact Nat.le_trans (z hca3) (Nat.le_trans hmut3.1 (Nat.le_trans (z hca4) hmut4.1))
  have hzf4 := (readField?_congr_block prog.tags hsb4).trans hs_zf
  have hop4 := (readField?_congr_block prog.tags hsb4).trans hs_op
  refine dc_tryfree2 h userExt "pending_buf" hsB rfl (by decide) rfl (zcallocPost_rv hca4) hl4 rfl rfl
    hsbn hnb4 hzf4 hop4 hop_ok ?_
  intro m5 hl5 hc5 hs5 hn5
  refine dc_tryfree2 h userExt "head" hsB rfl (by decide) rfl (zcallocPost_rv hca3) hl5 hc5 hs5
    hsbn hn5 hzf4 hop4 hop_ok ?_
  intro m6 hl6 hc6 hs6 hn6
  refine dc_tryfree2 h userExt "prev" hsB rfl (by decide) rfl (zcallocPost_rv hca2) hl6 hc6 hs6
    hsbn hn6 hzf4 hop4 hop_ok ?_
  intro m7 hl7 hc7 hs7 hn7
  refine dc_tryfree2 h userExt "window" hsB rfl (by decide) rfl (zcallocPost_rv hca1) hl7 hc7 hs7
    hsbn hn7 hzf4 hop4 hop_ok ?_
  intro m8 hl8 hc8 hs8 hn8
  have hok_s := zStreamLayoutOK_of_init h
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dapi_steps
  rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hs8).trans hzf4) ?_
  dsimp only [CTy.decay, CTy.unqual]
  change match (dcSpecs h userExt).toContracts "zcfree" with | none => False | some spec => _
  rw [dcSpecs_zcf]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs; rw [vcExprR_arrow_paren]
  refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hs8).trans hop4) ?_
  unfold vcCallArgs; dapi_steps
  simp only [dcRegs]
  dapi_steps
  let fzcf : CallSpec prog zlibPointerConfig (zlibExt userExt) := zcfreeCallSpec h.base
  have hco_zcf : Sem.coerceCallArgs m8 fzcf.paramTys fzcf.variadic
      [(op0, .ptr .void), (.ptr cBid 0, .typedef "voidpf" (.ptr .void))] = some [op0, .ptr cBid 0] := by
    have hp : fzcf.paramTys = [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] := rfl
    have hv : fzcf.variadic = false := rfl
    rw [hp, hv]
    rcases hop_ok with rfl | ⟨ob, ooff, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  erw [hco_zcf]; dsimp only
  obtain ⟨cblk8, hcb8, hck8⟩ := hl8.1
  refine ⟨⟨op0, .ptr cBid 0, rfl, hop_ok, Or.inr ⟨cBid, cblk8, rfl, hcb8, hck8⟩⟩, ?_⟩
  rintro rv_f m_f os_f ⟨hos_f, _, hcf⟩
  subst os_f
  rcases hcf with ⟨hbad, _⟩ | ⟨cBid', _, hpeq, _, _, hnext_f, hnone_f, hoth_f⟩
  · cases hbad
  injection hpeq with e1 _; subst e1
  have hmf : ∀ x, m_f.blocks x = mc.blocks x := hl8.free_last hnone_f hoth_f
  have hro_mf : ROExt mc m_f :=
    ⟨Nat.le_trans hn8 hnext_f, fun b _ => hmf b,
     fun b blk hge hs => by exfalso; rw [hmf b, mc.fresh b hge] at hs; cases hs⟩
  have sh_d := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h (typedCell_congr_blocks hmf htc_d))
  (try vc_unfold_to_loop); symheap_write; dapi_steps
  symheap_write_null1 sh_d , "state" , ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩
  rename_i _ sh_d
  dapi_steps
  have heff_oom : LocalEffect mc sh_d.mem os os [(db, doff.toInt.toNat, doff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    (le_widen (LocalEffect.of_roExt hro_mf) (fun _ h => by cases h)).trans_same sh_d.eff
  first
    | exact ⟨⟨by decide, by decide⟩, hret _ _ ⟨sh_d.libGlobalsOk (hlib.roExt hro_mf), Or.inr ⟨by decide, heff_oom⟩⟩⟩
    | exact hret _ _ ⟨sh_d.libGlobalsOk (hlib.roExt hro_mf), Or.inr ⟨by decide, heff_oom⟩⟩

end Zlib.Proof.DeflateApi
