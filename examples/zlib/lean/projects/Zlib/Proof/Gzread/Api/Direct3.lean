import Zlib.Proof.Gzread.Api.Direct2

/-! # `gzdirect`: the test `state->mode == GZ_READ && state->how == LOOK && state->x.have == 0`
(`Zlib.Proof.GzreadApiDirect3`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

abbrev gzraDirCond : CExpr :=
  ((CExpr.binary BinOp.eq ((CExpr.var "state").arrow "mode") (CExpr.lit (Int.ofNat 7247))).logAnd
      (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "how")
        (CExpr.lit (Int.ofNat 0) IntKind.i32 LitSuffix.none LitRadix.dec (some "LOOK")))).logAnd
    (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit (Int.ofNat 0)))

theorem gzra_direct_if {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {pv : Val}
    {mode : Int} {xHave : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hmode : readIntField? prog.tags m (.ptr gz 0) "gz_state" "mode" = some mode)
    (hhv : readNatField? prog.tags m (.ptr gz 0) "gzFile_s" "have" = some xHave)
    (hhow : mode = 7247 → ∃ how, readIntField? prog.tags m (.ptr gz 0) "gz_state" "how" = some how)
    (HT : mode = 7247 → readIntField? prog.tags m (.ptr gz 0) "gz_state" "how" = some 0 → xHave = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzraDirRegs gz, stack := [], mem := m, os := os } thn)
    (HF : ¬ (mode = 7247 ∧ readIntField? prog.tags m (.ptr gz 0) "gz_state" "how" = some 0 ∧ xHave = 0) →
      K.normal { regs := gzraDirRegs gz, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzraDirRegs gz, stack := [], mem := m, os := os } (.ifStmt gzraDirCond thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  obtain ⟨hm1, hm2, hmrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hmode
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hsatM := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _) hmrv
  have hxlt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatM (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  rw [gzra_toInt32 hm1 hm2]
  refine gzra_vcBranch_ite (fun hc => ?_) (fun hc => ?_)
  · have hm : mode = 7247 := by
      have := of_decide_eq_true hc; rw [show (BitVec.ofInt 32 (Int.ofNat 7247)).toInt = 7247 by decide] at this; exact this
    obtain ⟨how, hhw⟩ := hhow hm
    obtain ⟨hh1, hh2, hhrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hhw
    have hsatH := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) hhrv
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsatH (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_eq ?_
    rw [gzra_toInt32 hh1 hh2]
    refine gzra_vcBranch_ite (fun hc2 => ?_) (fun hc2 => ?_)
    · have hw0 : how = 0 := by
        have := of_decide_eq_true hc2; rw [show (BitVec.ofInt 32 (Int.ofNat 0)).toInt = 0 by decide] at this; exact this
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcExprR_binary_mk]
      refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      rw [vcExprR_lit_mk]
      refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hxlt (by decide) rfl ?_
      by_cases hx0 : xHave = 0
      · subst hx0
        refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
        exact HT hm (by rw [hhw, hw0]) rfl
      · have hcmp : Sem.cmpOrd .eq (xHave : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, hx0]
        rw [hcmp]
        exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF (fun ⟨_, _, h3⟩ => hx0 h3)))
    · refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF (fun ⟨_, h2, _⟩ => hc2 ?_)))
      rw [hhw] at h2; cases h2; decide
  · refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF (fun ⟨h1, _, _⟩ => hc ?_)))
    subst h1; decide

end Zlib.Proof.GzreadApi
