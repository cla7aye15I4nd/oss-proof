import Zlib.Proof.GzreadPubGets3
import Zlib.Proof.GzreadPubUngetc7

/-! # `gzgets` tail, segment 2: `if (state->again) gz_error(state, Z_OK, NULL);`; continuation
`GzrpGetsTail3Hyp` from a reached state (`GzrpUSt`) (`Zlib.Proof.GzreadPubGets4`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_g_errOk_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz b : BlockId} {o : Int64} {bv : BitVec 32}
    (hc : contracts "gz_error" = some c) (hsym : c.sym = "gz_error") (hret : c.retTy = .void)
    (hpt : c.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m os [.ptr gz 0, .int .i32 0, .null])
    (H : ∀ rv m' os', c.post m os [.ptr gz 0, .int .i32 0, .null] rv m' os' →
      K.normal { regs := gzrpGRegs gz b o bv, stack := [], mem := m', os := os' }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K
      { regs := gzrpGRegs gz b o bv, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]
  erw [gzrp_coerce_gz_error_ok_null gz]
  dsimp only
  exact ⟨hpre, fun rv m' os' hpo => H rv m' os' hpo⟩

/-- Named continuation (segment 3 on): after `if (state->again) gz_error(…)`, from a reached state. -/
def GzrpGetsTail3Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (k : ContPost)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    1 ≤ bv.toInt → Writable m (.ptr b o) (Int32.ofBitVec bv).toNatClampNeg →
    (strict = true → os1.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegs gw.gzBid b o bv, stack := [], mem := m1, os := os1 } ((gzrpGetsTail LA).drop 2)

theorem gzrp_gets_tail2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (H3 : GzrpGetsTail3Hyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGetsTail2Hyp prog gEnv m0 os0 strict contracts LA := by
  intro m os gw b o bv k hlib hgw hfresh hsv hsafe hmode hlen hwr hbud hk _
  have hst : GzReadStepPre prog gEnv m0 os0 m os gw :=
    ⟨hlib, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hgw, hmode, hfresh, hsv, hsafe⟩
  have St0 : GzrpUSt prog gEnv m0 os0 m os gw m os gw :=
    ⟨hst, Zlib.Proof.Gzread.gzr_frozenStepPost_refl hst, hgw, rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id⟩
  obtain ⟨hblk, hpath, _, ⟨ag, hag⟩, _⟩ := gzrp_ungetc_fields hgw
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  have H3' := H3 m os gw b o bv k
  unfold gzrpGetsTail at H3' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at H3' ⊢
  simp only [List.drop] at H3' ⊢
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases ha0 : ag = 0
  · subst ha0
    exact vcBranch_int_eq_zero rfl (H3' m os gw hgw hmode St0 hlen hwr hbud hk)
  · refine vcBranch_int_ne_zero (fun he => ha0 ?_) ?_
    · have := congrArg BitVec.toInt he
      have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32' ha1 ha2
      rw [e2] at this; simpa using this
    have hpE : GzErrorCorePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0, .null] := gzrp_errOk_pre hst hgw
    refine gzrp_g_errOk_stmt h hcE hsymE hretE hptE hvaE (HE _ _ _ hbud hpE).1 (fun rv m3 os3 hpo => ?_)
    have hpo' := (HE _ _ _ hbud hpE).2 rv m3 os3 hpo
    obtain ⟨St3, _⟩ := gzrp_errOk_St h hown St0 hpo'
    have hos3 : os3 = os := hpo'.2.1
    subst os3
    exact H3' m3 os _ hgw hmode St3 hlen hwr hbud hk

end Zlib.Proof.GzreadPub
