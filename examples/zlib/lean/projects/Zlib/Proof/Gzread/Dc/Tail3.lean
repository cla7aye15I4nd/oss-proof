import Zlib.Proof.Gzread.Dc.Tail2

/-! # `gz_decomp` tail (3): `if (ret == Z_STREAM_END) { state->junk = 0; state->how = LOOK; return 0; }`
`return ret != Z_OK ? -1 : 0;` (`Zlib.Proof.GzreadDcTail3`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- T3 + T4. -/
theorem gzd_tailRet {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {had : Val} {r : BitVec 32}
    {m : Mem} {os : OSState} {vals : FieldVals}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (HE : r.toInt = 1 → ∀ m1, StructAt prog.tags m1 gz 0 gzStateSchema true
        (vals.set "junk" (.int .i32 (BitVec.ofInt 32 0))) → MemMutRange m m1 gz 68 72 →
      ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true
        ((vals.set "junk" (.int .i32 (BitVec.ofInt 32 0))).set "how" (.int .i32 (BitVec.ofInt 32 0))) →
        MemMutRange m1 m2 gz 72 76 → K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m2 os)
    (HM : r.toInt ≠ 1 → r.toInt ≠ 0 → K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m os)
    (HZ : r.toInt = 0 → K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m os) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } (gzdTailList.drop 2) := by
  dsimp only [gzdTailList, gzrDecompBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrDecompCfg,
    gzreadTU_fn_gz_decomp]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_) (gzd_ret_eq_lit (n := 1) (r := r))
  subst hv hs1
  by_cases h1 : r.toInt = 1
  · have : decide (r.toInt = (BitVec.ofInt 32 1).toInt) = true := by simp [h1]
    rw [this]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
      (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat
      (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_i32 ⟨vst_int _, fun m1 _ hsat1 hmm1 => ?_⟩
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
      (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat1
      (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_i32 ⟨vst_int _, fun m2 _ hsat2 hmm2 => ?_⟩
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact HE h1 m1 hsat1 hmm1 m2 hsat2 hmm2
  · have : decide (r.toInt = (BitVec.ofInt 32 1).toInt) = false := by simp [h1]
    rw [this]
    refine vcBranch_int_eq_zero rfl ?_
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk]
    unfold vcExprR
    unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_ne (a' := r) (ha := ⟨rfl⟩) ?_
    by_cases h0 : r.toInt = 0
    · have : decide (r.toInt ≠ (BitVec.ofInt 32 0).toInt) = false := by simp [h0]
      rw [this]
      refine vcBranch_int_eq_zero rfl ?_
      rw [vcExprR_lit_mk]
      refine vcReturn_i32 ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact HZ h0
    · have : decide (r.toInt ≠ (BitVec.ofInt 32 0).toInt) = true := by simp [h0]
      rw [this]
      refine vcBranch_int_ne_zero (by decide) ?_
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      simp only [SymState.exitFn_of_stack_nil]
      exact HM h1 h0

end Zlib.Proof.GzreadDc
