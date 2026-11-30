import Zlib.Proof.Gzread.Look.VC.VC12
import Zlib.Proof.Gzread.StrmLayout

/-! # `gz_look`, setup segment: the five `state->strm` stores (`Zlib.Proof.GzreadLookVC13`)

`zalloc = zfree = opaque = Z_NULL; avail_in = 0; next_in = Z_NULL;` via the generic
`z_stream` layout library `Zlib.Proof.GzreadStrmLayout`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_vcCast_zero_fnPtr {m : Mem} {ty r : CTy} {ps : List CTy} {va : Bool}
    (hu : ty.unqual = .fnPtr r ps va) {K : Val → CTy → Prop} (hk : K .null ty) :
    vcCast m ty (.int .i32 0) K := by
  unfold vcCast vcPureCast?
  simp [hu, CTy.isVoid, CTy.intKind?]
  exact hk

abbrev gzLookStrmVals (zvals : FieldVals) : FieldVals :=
  ((((zvals.set "zalloc" .null).set "zfree" .null).set "opaque" .null).set "avail_in"
    (.int .u32 (BitVec.ofInt 32 0))).set "next_in" .null

theorem gzLook_strmStores {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {zvals : FieldVals}
    (hz : StructAt prog.tags m gz 136 zStreamSchema true zvals)
    (H : ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals zvals) →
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
  refine gzL_vcCast_zero_fnPtr rfl ⟨Or.inl rfl, fun m1 _ hz1 _ => ?_⟩
  -- zfree
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m1, os := os }) hz1
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "zfree" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine gzL_vcCast_zero_fnPtr rfl ⟨Or.inl rfl, fun m2 _ hz2 _ => ?_⟩
  -- opaque
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m2, os := os }) hz2
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "opaque" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_zero_ptr rfl ⟨Or.inl rfl, fun m3 _ hz3 _ => ?_⟩
  -- avail_in
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m3, os := os }) hz3
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m4 _ hz4 _ => ?_⟩
  -- next_in
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk, h0]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m4, os := os }) hz4
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_zero_ptr rfl ⟨Or.inl rfl, fun m5 _ hz5 _ => ?_⟩
  dsimp only
  exact H m5 hz5

end Zlib.Proof
