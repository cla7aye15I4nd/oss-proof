import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc6

/-! # `gzungetc` tail, segment 3 VC and discharge; continuation `GzrpUngetcTail4Hyp` (`Zlib.Proof.GzreadPubUngetc7`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_coerce_gz_error_ok_null {m : Mem} (gzBid : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] =
      some [.ptr gzBid 0, .int .i32 0, .null] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

/-- `gz_error(state, Z_OK, NULL);` with the `gzungetc` registers. -/
theorem gzrp_u_errOk_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {cv : Val}
    (hc : contracts "gz_error" = some c) (hsym : c.sym = "gz_error") (hret : c.retTy = .void)
    (hpt : c.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m os [.ptr gz 0, .int .i32 0, .null])
    (H : ∀ rv m' os', c.post m os [.ptr gz 0, .int .i32 0, .null] rv m' os' →
      K.normal { regs := gzrpURegs gz cv, stack := [], mem := m', os := os' }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]
  erw [gzrp_coerce_gz_error_ok_null gz]
  dsimp only
  exact ⟨hpre, fun rv m' os' hpo => H rv m' os' hpo⟩

/-- Named continuation (segment 4 on): after `if (state->again) gz_error(…)`. -/
def GzrpUngetcTail4Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cv : Val) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    (∃ cb : BitVec 32, cv = .int .i32 cb) → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0) →
    (strict = true → os1.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os [cv, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid cv, stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 3)

theorem gzrp_ungetc_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (H4 : GzrpUngetcTail4Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail3Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cv gw k m1 os1 gw1 hcv hgw hmode St hpos hbud hk
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, _, ⟨ag, hag⟩, _⟩ := gzrp_ungetc_fields St.2.2.1
  rw [hg1] at hblk hpath hag
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  have H4' := H4 m os cv gw k
  unfold gzrpUngetcTail at H4' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at H4' ⊢
  simp only [List.drop] at H4' ⊢
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases ha0 : ag = 0
  · subst ha0
    exact vcBranch_int_eq_zero rfl (H4' m1 os1 gw1 hcv hgw hmode St hpos hbud hk)
  · refine vcBranch_int_ne_zero (fun he => ha0 ?_) ?_
    · have := congrArg BitVec.toInt he
      have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32 ha1 ha2
      rw [e2] at this; simpa using this
    have hpE : GzErrorCorePre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .i32 0, .null] := by
      rw [← hg1]; exact gzrp_errOk_pre St.1 St.2.2.1
    refine gzrp_u_errOk_stmt h hcE hsymE hretE hptE hvaE (HE _ _ _ hbud hpE).1 (fun rv m3 os3 hpo => ?_)
    have hpo' := (HE _ _ _ hbud hpE).2 rv m3 os3 hpo
    rw [← hg1] at hpo'
    obtain ⟨St3, hfr3⟩ := gzrp_errOk_St h hown St hpo'
    have hos3 : os3 = os1 := hpo'.2.1
    subst os3
    refine H4' m3 os1 _ hcv hgw hmode St3 (fun sz hs => hpos sz ?_) hbud hk
    unfold readNatField? at hs ⊢; rw [← hg1, ← hfr3 "size" _ (by gz_schema_field_tac) (by decide), hg1]; exact hs

end Zlib.Proof.GzreadPub
