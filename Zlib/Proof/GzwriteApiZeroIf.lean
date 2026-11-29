import Zlib.Proof.GzwriteApiErrOk
import Zlib.Proof.GzwriteWrInit

/-! # `if (state->skip && gz_zero(state) == -1) <t>` as a reusable segment (`Zlib.Proof.GzwriteApiZeroIf`)

For any registers holding `state` and any `then` statement: against a coherent `gz_zero` spec (`GzZeroPostC`), the
`then` statement runs after a failed `gz_zero`, the continuation after `skip == 0` or a successful `gz_zero`, both
with a coherent write step from the entry witness. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzwaZeroCond : CExpr :=
  ((CExpr.var "state").arrow "skip").logAnd
    (CExpr.binary BinOp.eq ((CExpr.var "gz_zero").call [CExpr.var "state"]) (CExpr.unary UnOp.neg (CExpr.lit 1)))

theorem gzwa_zeroIf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwriteWr.GzZeroPostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_zero" = some Zc.spec.toCallContract)
    {retTy : CTy} {k : ContPost} {R : RegEnv} {stk : Env} {t r1 : AnnStmt} {rest : List AnnStmt}
    {m : Mem} {os : OSState} {gw : GzWitness} {m3 : Mem} {os3 : OSState} {gw3 : GzWitness}
    (hR : R.lookup "state" = some (.ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hRz : R.lookup "gz_zero" = none)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os3 gw3)
    (Ht : ∀ (k' : ContPost), k'.onReturn = k.onReturn → ∀ m4 os4 gw4,
      FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4 →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k'
        { regs := R, stack := stk, mem := m4, os := os4 } t)
    (Hc : ∀ m4 os4 gw4, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4 →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := R, stack := stk, mem := m4, os := os4 } (r1 :: rest))
    (hSz : List.lookup "gz_zero" stk = none := by rfl) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := R, stack := stk, mem := m3, os := os3 } (.ifStmt gzwaZeroCond t none :: r1 :: rest) := by
  have F0 := F
  obtain ⟨⟨hlib3, _, _, hb3, _, hinv3, hmode3, hfresh3, _, hsv3, _, _, _, _, hms3⟩, _⟩ := F
  have hpre3 : GzWriteStepPre prog gEnv m0 os0 m3 os3 gw3 := ⟨hlib3, hinv3, hmode3, hfresh3, hsv3, hms3⟩
  have hinv3' := hinv3
  rcases hinv3' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, skip, _, _, _,
    _, _, _, _, _, _, _, _, _, f10, _, _, _, _⟩
  rw [hb3] at hgz_blk hpath_f f10
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨_, _, hsv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
  have hsat : StructAt prog.tags m3 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) hsv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hs0 : BitVec.ofInt 64 skip = 0
  · exact vcBranch_int_eq_zero hs0 (vcBranch_int_eq_zero rfl (Hc m3 os3 gw3 F0))
  · refine vcBranch_int_ne_zero hs0 ?_
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    simp only [hRz, hSz]
    dsimp only [List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_zero ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨Zc.sym_eq, Zc.retTy_eq.symm, by rw [Zc.paramTys_eq], Zc.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hR, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m3 Zc.spec.paramTys Zc.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gw.gzBid 0] := by
      rw [Zc.paramTys_eq, Zc.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [Zc.pre_eq]
    refine ⟨⟨gw3, by rw [hb3], hpre3⟩, fun rv m4 os4 hpo => ?_⟩
    rw [Zc.post_eq] at hpo
    obtain ⟨gw4, _, F4, _⟩ := hpo.2 gw3 (by rw [hb3]) hpre3
    have F34 := gzw_frozenStepPost_trans F0 F4
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [Zc.retTy_eq]
    refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
    by_cases hr : r = BitVec.ofInt 32 (-1)
    · subst hr
      simp only [decide_true, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      refine Ht _ ?_ m4 os4 gw4 F34; rfl
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (Hc m4 os4 gw4 F34))

end Zlib.Proof.GzwriteApi
