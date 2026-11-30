import Zlib.Proof.Gzread.Look.VC.VC4

/-! # `gz_look`, setup segment: `state->size = state->want;` (`Zlib.Proof.GzreadLookVC12`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLook_setSize {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (H : ∀ m', StructAt prog.tags m' gz 0 gzStateSchema true (vals.set "size" (.int .u32 w)) →
      MemMutRange m m' gz 40 44 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os } (gzLookSetupList.drop 1)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookSetupList := by
  dsimp only [gzLookSetupList, gzLookInitBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at H ⊢
  simp only [List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) (by decide) ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "want" = some _)
    (by decide) (fun _ hp => by cases hp) hvw ?_
  refine gzState_vc_write hsat
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  apply vcCast_u32
  refine ⟨vst_int _, fun m1 _ hsat1 hmut1 => ?_⟩
  exact H m1 hsat1 hmut1

end Zlib.Proof
