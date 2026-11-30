import Zlib.Proof.Deflate.Api.Params.Params24

/-!
# `deflateParams` segment 4b (`Zlib.Proof.DeflateApiParams25`): `slide_hash(s)` (old level 0, `matches == 1`)

Through `slideHashSpec` (pre: `dap_slidePre`; post: the `head` / `prev` slide maps), with
`dap_chain_after_slide` for the chains of the new (non-zero) level.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.GzlibCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem dap_ctr_slide {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) :
    (dapSpecs h userExt fd).toContracts "slide_hash" = some (slideHashSpec h userExt).spec.toCallContract := by
  have hs : (slideHashSpec h userExt).spec.sym = "slide_hash" := (slideHashSpec h userExt).sym_eq
  dsimp only [dapSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "slide_hash" ≠ "memset"; decide)]
  rw [← hs, Zlib.Proof.SpecEnv.insert_self]
  rfl

theorem dap_structAt_meta {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals}
    (hs : StructAt tags m b off schema true vals)
    (hmeta : ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk') :
    StructAt tags m' b off schema true FieldVals.empty := by
  obtain ⟨blk, hb, hrw, hin, hal⟩ := hs.cell
  obtain ⟨blk', hb', hm⟩ := hmeta blk hb
  refine ⟨hs.layoutOK, ⟨blk', hb', fun _ => hm.2.2.1.trans (hrw rfl), ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · unfold Mem.inBounds at hin ⊢; rw [hm.1]; exact hin
  · unfold Mem.isAligned at hal ⊢; rw [hm.2.2.2.2]; exact hal

theorem dapSlideHyp_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : DapSlideHyp h userExt fd := by
  intro K m mc m1 os sb soff lv st lv' dw k fnm ctx hmt1
  obtain ⟨hpre, hinv, hmu, hlibc, a1, a2, a3, a4, hlv, hk9, hmid, hl0, hnz⟩ := ctx
  obtain ⟨hpo1, hinv1, hslk1, hlib1⟩ := dap_mid_basics hpre hinv hmu hlibc hmid
  have hmA := dap_matchAvail hk9 a1 a2 hmu hinv hinv1 hlv hmid
  let sh := slideHashSpec h userExt
  dsimp only [dapSlideStmt, dapIf2, dapInnerThen, dapInnerIf, dapLevelThen, dapStmts, dapAnn, dapCfg,
    deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq,
    List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [List.drop]
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_slide_hash ?_
  dsimp only [CTy.unqual, fnDefSig, deflateTU_fn_slide_hash, List.map]
  rw [dap_ctr_slide h userExt fd]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [dapRegs3, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m1 sh.spec.paramTys sh.spec.variadic
      [(Val.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)] =
      some [Val.ptr dw.stBid 0] := by
    rw [sh.paramTys_eq, sh.variadic_eq]
    simp [deflateTU_fn_slide_hash, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  rw [hco]; dsimp only
  rw [sh.pre_eq, sh.post_eq]
  refine ⟨dap_slidePre h hlib1 hinv1, fun rv m3 os3 hpo => ?_⟩
  obtain ⟨⟨_, hos3, hlib3, dw', sP, ws, hs, hargs, hsP, rws, rhs, rprev, rhead, rslid, hfl, hpor, hnp, hhm, hpm,
    _, _, _⟩, dwB, hargsB, rprevB, rheadB, heffB⟩ := hpo
  subst os3
  injection hargs with e1 _; subst e1; injection hsP with est _
  injection hargsB with e1B _; injection e1B with estB _
  -- identify the witnesses through the `prev` / `head` fields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsc, hw, _, _, _, _, _, _, _, _, hchain, _⟩ := hinv1.1
  obtain ⟨wb, ws1, _, _, _, rws1, _, _, h9, h15, hws, _, _, _, _, rprev1, hpb, hpba, _, hhash, hpos⟩ := hw
  obtain ⟨_, _, hs1, _, _, hblk, _, _, rhs1, _, _, _, _, _, _, _, _, _, rhead1, hmb, k1, k2, k3, k4, k5, hrd⟩ := hhash
  obtain ⟨_, _, _, _, ss, _, _, _, _, _, _, _, ins, _, _, _, _, _, _, _, rss, _, _, _, _, _, _, _, rins, _⟩ := hpos
  rw [← est] at hpor
  rw [← estB] at rprevB rheadB
  rw [rws1] at rws; injection rws with e; subst e
  rw [rhs1] at rhs; injection rhs with e; subst e
  rw [rprev1] at rprev; injection rprev with e; injection e with epv _
  rw [rhead1] at rhead; injection rhead with e; injection e with ehd _
  rw [rprev1] at rprevB; injection rprevB with e; injection e with epvB _
  rw [rhead1] at rheadB; injection rheadB with e; injection e with ehdB _
  rw [← epv] at hnp hpm; rw [← ehd] at hhm
  have heff : LocalEffect m1 m3 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) := by
    refine LocalEffect.mono (fun _ _ h => h) (fun _ h => h) (fun b hb => ?_) (fun _ h => h) heffB
    rcases hb with h1 | h1 | h1
    · exact Or.inl (h1.trans estB.symm)
    · exact Or.inr (Or.inr (h1.trans epvB.symm))
    · exact Or.inr (Or.inl (h1.trans ehdB.symm))
  have hN : ∀ fld, fld ≠ "slid" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readNatField?; rw [hfl f hf]
  have hI : ∀ fld, fld ≠ "slid" → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readIntField?; rw [hfl f hf]
  have hwpos : 0 < ws1 := by rw [hws]; exact Nat.pow_pos (by decide)
  have hmeta : ∀ b, (b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid) → ∀ blk, m1.blocks b = some blk →
      ∃ blk', m3.blocks b = some blk' ∧ BlockMetaEq blk blk' := fun b hb blk hblk1 =>
    let ⟨blk', h1, h2, _⟩ := heff.2.2.2.1 b blk hblk1 (Or.inr hb) id; ⟨blk', h1, h2⟩
  have hso := (hchain 0 1 ws1 hs1 ss ins hl0 hmt1 rws1 rhs1 rss rins).2 ⟨rfl, rfl⟩
  obtain ⟨hvpc, hstr⟩ := dap_chain_after_slide (m' := m3) hwpos (fun i hi hv hrv => hhm i hi hv hrv)
    (fun j hj pv hrv => (hpm j hj).2 pv hrv) hso
  refine ⟨_, rfl, hpre, hpo1, hinv1, hslk1, hlib3, heff, fun fld hf => hfl fld (fun he => hf (he ▸ by simp [dapW])),
    fun blk hb => ?_, dap_structAt_meta (dap_stCell h hinv1) (hmeta _ (Or.inl rfl)), ⟨a1, a2, a3, a4⟩, hnz,
    ⟨1, rslid, Or.inr rfl⟩, fun w hw' => ?_, fun w hz hw' hz' => ?_, fun w hz ss' ins' f1 f2 f3 f4 => ?_,
    fun hz ss' lk' f1 f2 f3 => ?_, ?_, ?_⟩
  · obtain ⟨blk', hb', m1', m2', m3', m4', m5'⟩ := hpor.1 blk hb
    refine ⟨blk', hb', ⟨m1', m2', m3', m4', m5'⟩, fun i h1 h2 => ?_⟩
    obtain ⟨blk'', hb'', hby⟩ := hpor.2 blk hb
    rw [hb'] at hb''; injection hb'' with e; subst e
    exact hby i (Or.inl (by rw [show (Int64.ofNat 5960).toInt = 5960 from rfl]; omega))
  · rw [rws1] at hw'; injection hw' with e; subst e
    obtain ⟨pb, hpbm, pk, pp, psz, pal⟩ := hpb
    obtain ⟨pb', hpb', pm⟩ := hmeta _ (Or.inr (Or.inr rfl)) pb hpbm
    refine ⟨⟨pb', hpb', pm.2.2.2.1.trans pk, pm.2.2.1.trans pp, by rw [pm.1]; exact psz, by rw [pm.2.1]; exact pal⟩,
      fun pblk hp => ?_, hnp⟩
    rw [hpb'] at hp; injection hp with e; subst e
    rw [pm.2.2.2.2]; exact hpba pb hpbm
  · rw [rws1] at hw'; injection hw' with e; subst e
    rw [rhs1] at hz'; injection hz' with e; subst e
    obtain ⟨hb', hhb', hm'⟩ := hmeta _ (Or.inr (Or.inl rfl)) hblk hmb
    refine ⟨hb', hhb', hm'.2.2.2.1.trans k1, hm'.2.2.1.trans k2, by rw [hm'.1]; exact k3, by rw [hm'.2.1]; exact k4,
      by rw [hm'.2.2.2.2]; exact k5, fun i hi => ?_⟩
    obtain ⟨hv, hrv, hlt⟩ := hrd i hi
    refine ⟨_, hhm i hi hv hrv, ?_⟩
    by_cases hge : ws1 ≤ hv.toNat
    · have : (BitVec.ofNat 16 (hv.toNat - ws1)).toNat = hv.toNat - ws1 := by
        have hlt' : hv.toNat - ws1 < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv.isLt
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
      simp only [hge, ↓reduceIte, this]; omega
    · simp only [hge, ↓reduceIte]; simp; omega
  · rw [hN _ (by decide)] at f1 f2 f3 f4
    rw [rws1] at f1; injection f1 with e; subst e
    rw [rhs1] at f2; injection f2 with e; subst e
    rw [rss] at f3; injection f3 with e; subst e
    rw [rins] at f4; injection f4 with e; subst e
    exact ⟨hvpc, hstr⟩
  · -- head horizon after the slide: from the deferred-slide branch at the old state (`level = 0, matches = 1`)
    rw [hN _ (by decide)] at f1 f2 f3
    rw [rhs1] at f1; injection f1 with e; subst e
    obtain ⟨_, hzo⟩ := hinv1.2.2.1.2 0 1 hs1 ws1 ss' lk' hl0 hmt1 rhs1 rws1 f2 f3
    intro i hi
    obtain ⟨hv, hrv, hb⟩ := hzo ⟨rfl, rfl⟩ i hi
    refine ⟨_, hhm i hi hv hrv, ?_⟩
    by_cases hge : ws1 ≤ hv.toNat
    · have : (BitVec.ofNat 16 (hv.toNat - ws1)).toNat = hv.toNat - ws1 := by
        have hlt' : hv.toNat - ws1 < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv.isLt
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
      simp only [hge, ↓reduceIte, this]; omega
    · simp only [hge, ↓reduceIte]; exact Or.inl rfl
  · intro ml ma lk lf bs ss' ins' f1 f2 f3 f5 f6 f7 f8
    rw [hN _ (by decide)] at f1 f3 f7 f8; rw [hI _ (by decide)] at f2 f5 f6
    obtain ⟨_, _, _, _, sg1, _, _, _, _, _, _, _, rsg1, _, _⟩ := hsc
    obtain ⟨c1, c2, c3⟩ := hinv1.2.1.2.2 ml ma lk 0 sg1 lf bs ss' ins' f1 f2 f3 hl0 rsg1 f5 f6 f7 f8
    refine ⟨c1, fun hma => ?_, c3⟩
    obtain ⟨_, _, _, hlf, hbs⟩ := c2 hma
    obtain ⟨h4, hs2, hs3⟩ := hmA ma f2 hma
    exact ⟨h4, hs2, hs3, hlf, hbs⟩
  · intro lk lf bs ss' f1 f2 f3 f4
    rw [hN _ (by decide)] at f1 f4; rw [hI _ (by decide)] at f2 f3
    exact (hinv1.2.2.2 lk 0 lf bs ss' f1 hl0 f2 f3 f4).2

end Zlib.Proof.DeflateApiParams
