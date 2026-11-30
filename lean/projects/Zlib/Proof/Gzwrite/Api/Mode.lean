import Zlib.Proof.Gzwrite.Api.Step
import Zlib.Proof.Gzlib.SeekRew

/-! # The common mode / error test of the public write functions (`Zlib.Proof.GzwriteApiMode`)

`if (state->mode != GZ_WRITE || (state->err != Z_OK && !state->again)) <t>` for any registers holding `state`:
`<t>` from any state (the early return is effect-free), the fall-through with `mode = GZ_WRITE` and
`err = 0 ∨ again ≠ 0`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzwaModeCond : CExpr :=
  (CExpr.binary BinOp.ne ((CExpr.var "state").arrow "mode") (CExpr.lit 31153)).logOr
    ((CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err") (CExpr.lit 0)).logAnd
      (CExpr.unary UnOp.logNot ((CExpr.var "state").arrow "again"))).paren

private theorem gzwa_i32_toInt' {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzwa_modeTest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {kNorm kb kc : SymState → Prop} {kr : Val → Mem → OSState → Prop} {kg : String → SymState → Prop}
    {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {gw : GzWitness} {t : AnnStmt}
    (hR : R.lookup "state" = some (.ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hinv : GzStateInv prog.tags gEnv m gw)
    (Ht : vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy
      { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
      { regs := R, stack := stk, mem := m, os := os } t)
    (Hc : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
      (∀ e a, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "err" = some e →
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "again" = some a → e = 0 ∨ a ≠ 0) →
      kNorm { regs := R, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy
      { normal := kNorm, onBreak := kb, onContinue := kc, onReturn := kr, onGoto := kg }
      { regs := R, stack := stk, mem := m, os := os } (.ifStmt gzwaModeCond t none) := by
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, again, _, _, _, _, err, _, _,
    f1, _, _, _, _, f6, _, _, _, _, f11, _, _, b1, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, hev⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11
  obtain ⟨ha1, ha2, hav⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6
  have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
      (((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set
        "again" (.int .i32 (BitVec.ofInt 32 again))) :=
    (((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
      (by gz_schema_field_tac) hev).withField (by gz_schema_field_tac) hav
  have hei := gzwa_i32_toInt' he1 he2
  have hai := gzwa_i32_toInt' ha1 ha2
  rcases b1 with rfl | rfl
  · refine vcStmt_if_logOr_pure (P := true) (Q := false) ?_ (fun hc => by cases hc) (fun _ => Ht)
      (fun hc => by cases hc)
    unfold vcExprR
    refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by decide, rfl⟩
  · refine vcStmt_if_logOr_pure (P := false) (Q := decide (err ≠ 0) && decide (again = 0)) ?_ (fun _ => ?_)
      (fun _ => Ht) (fun _ hQ => ?_)
    · unfold vcExprR
      refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by decide, rfl⟩
    · rw [vcExprR_paren_mk, vcExprR_logAnd_mk]
      unfold vcExprR
      refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      unfold vcExprR; refine vcBinary_i32_ne ?_
      dsimp only [IntKind.bits]; rw [hei, show (BitVec.ofInt 32 0).toInt = 0 by decide]
      by_cases he0 : err = 0
      · subst he0; exact vcBranch_int_eq_zero rfl ⟨by simp, rfl⟩
      · simp only [he0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        refine vcBranch_int_ne_zero (by decide) ?_
        rw [vcExprR_unary_mk]
        refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
          (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        refine (vcUnary_int_mk .logNot .i32 (BitVec.ofInt 32 again) _).mpr ⟨trivial, ?_⟩
        dsimp only [vcUnBody]
        by_cases ha0 : again = 0
        · subst ha0; exact vcBranch_int_ne_zero (by decide) ⟨by simp, rfl⟩
        · have hne : BitVec.ofInt 32 again ≠ 0 := fun hz => ha0 (by
            have := congrArg BitVec.toInt hz; rw [hai] at this; simpa using this)
          split
          · rename_i hz; exact absurd (beq_iff_eq.mp hz) hne
          · exact vcBranch_int_eq_zero rfl ⟨by simp [ha0], rfl⟩
    · exact Hc f1 (fun e a he ha => by
        rw [f11] at he; cases he; rw [f6] at ha; cases ha
        by_cases h0 : err = 0
        · exact Or.inl h0
        · exact Or.inr (fun ha0 => by simp [h0, ha0] at hQ))

end Zlib.Proof.GzwriteApi
