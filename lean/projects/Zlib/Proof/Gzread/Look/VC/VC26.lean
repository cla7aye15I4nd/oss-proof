import Zlib.Proof.Gzread.Look.VC.VC25

/-! # `gz_look`, `direct == -1 || junk == 0` branch tail:
`inflateReset(strm); how = GZIP; junk = junk != -1; direct = 0; return 0;` (`Zlib.Proof.GzreadLookVC26`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLook_djTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (hc : contracts "inflateReset" = some c) (hsym : c.sym = "inflateReset") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = Zlib.Inflate.inflateTU_fn_inflateReset.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m os [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))])
    (HP : ∀ rv m1 os1, c.post m os [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] rv m1 os1 →
      ∃ (vals1 : FieldVals) (jv : BitVec 32), StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        vals1 "junk" = some (.int .i32 jv) ∧
        ∀ m4 vals4, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 →
          vals4 = ((vals1.set "how" (.int .i32 (BitVec.ofInt 32 2))).set "junk"
            (.int .i32 (if decide (jv.toInt ≠ (BitVec.ofInt 32 (-1)).toInt) then 1 else 0))).set
            "direct" (.int .i32 (BitVec.ofInt 32 0)) →
          MemMutRange m1 m4 gz 64 76 →
          K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m4 os1) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookDJList.drop 1) := by
  dsimp only [gzLookDJList, gzLookDJBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateReset ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_inflateReset]
  dsimp only
  refine ⟨hpre, fun rv m1 os1 hpo => ?_⟩
  obtain ⟨vals1, jv, hsat1, hvj, Hk⟩ := HP rv m1 os1 hpo
  try dsimp only
  -- how = GZIP
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat1
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
  try dsimp only
  -- junk = junk != -1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) (by decide) ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat2 (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)
    (by decide) (fun _ hp => by cases hp) ((FieldVals.set_ne _ _ (by decide)).trans hvj) ?_
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcBinary_i32_ne (a' := jv) (ha := ⟨rfl⟩) ?_
  refine gzState_vc_write hsat2
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun m3 _ hsat3 hmut3 => ?_⟩
  try dsimp only
  -- direct = 0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat3
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun m4 _ hsat4 hmut4 => ?_⟩
  try dsimp only
  -- return 0
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  refine Hk m4 _ hsat4 rfl ?_
  exact gzL_memMut_trans (gzL_memMut_trans (lo := 68) (hi := 76) hmut2 hmut3 (by decide) (by decide) (by decide) (by decide)) hmut4
    (by decide) (by decide) (by decide) (by decide)

end Zlib.Proof
