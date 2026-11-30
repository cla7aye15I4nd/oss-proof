import Zlib.Proof.Gzread.Look.VC.VC13
import Zlib.Proof.Gzread.Look.VC.VC19

/-! # `gz_look`, setup segment: the `strm` stores with their memory frame
(`Zlib.Proof.GzreadLookStoresM`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Program point after `state->size = state->want` and the five `strm` stores: only `size`
(bytes `[40,44)`) and the embedded `z_stream` (bytes `[136,248)`) of the `gz_state` block changed. -/
def GzLookAfterStores (tags : TypeEnv) (m4 : Mem) (gz : BlockId) (vals : FieldVals) (w : BitVec 32) (m5 : Mem) : Prop :=
  ∃ m', StructAt tags m' gz 0 gzStateSchema true (vals.set "size" (.int .u32 w)) ∧
    MemMutRange m4 m' gz 40 44 ∧ MemMutRange m' m5 gz 136 248 ∧
    StructAt tags m5 gz 136 zStreamSchema true (gzLookStrmVals FieldVals.empty)

theorem gzLook_strmStoresM {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {zvals : FieldVals}
    (hz : StructAt prog.tags m gz 136 zStreamSchema true zvals)
    (H : ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals zvals) → MemMutRange m m5 gz 136 248 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m5, os := os } (gzLookSetupList.drop 6)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookSetupList.drop 1) := by
  dsimp only [gzLookSetupList, gzLookInitBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at H ⊢
  simp only [List.drop] at H ⊢
  have h0 : Sem.ofIntCast .i32 0 = .int .i32 0 := rfl
  -- zalloc
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "zalloc" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m, os := os }) hz
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "zalloc" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine gzL_vcCast_zero_fnPtr rfl ⟨Or.inl rfl, fun m1 _ hz1 hr1 => ?_⟩
  -- zfree
  dsimp only at hr1 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m1, os := os }) hz1
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine gzL_vcCast_zero_fnPtr rfl ⟨Or.inl rfl, fun m2 _ hz2 hr2 => ?_⟩
  -- opaque
  dsimp only at hr2 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m2, os := os }) hz2
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_zero_ptr rfl ⟨Or.inl rfl, fun m3 _ hz3 hr3 => ?_⟩
  -- avail_in
  dsimp only at hr3 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m3, os := os }) hz3
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m4 _ hz4 hr4 => ?_⟩
  -- next_in
  dsimp only at hr4 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m4, os := os }) hz4
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_zero_ptr rfl ⟨Or.inl rfl, fun m5 _ hz5 hr5 => ?_⟩
  dsimp only at hr5 ⊢
  have r12 := gzL_memMut_trans hr1 hr2 (lo := 136) (hi := 248) (by decide) (by decide) (by decide) (by decide)
  have r123 := gzL_memMut_trans r12 hr3 (lo := 136) (hi := 248) (by decide) (by decide) (by decide) (by decide)
  have r1234 := gzL_memMut_trans r123 hr4 (lo := 136) (hi := 248) (by decide) (by decide) (by decide) (by decide)
  exact H m5 hz5 (gzL_memMut_trans r1234 hr5 (lo := 136) (hi := 248) (by decide) (by decide) (by decide) (by decide))

end Zlib.Proof
