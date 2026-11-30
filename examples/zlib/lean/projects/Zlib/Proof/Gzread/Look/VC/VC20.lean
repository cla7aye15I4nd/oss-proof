import Zlib.Proof.Gzread.Look.VC.VC4
import Zlib.Proof.Gzread.StrmLayout

/-! # `gz_look`, raw-copy tail: `strm->avail_in = 0; state->how = COPY; return 0;`
(`Zlib.Proof.GzreadLookVC20`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- VC of `strm->fld op= rhs` through the local `z_streamp strm = &state->strm`. -/
theorem vcExprDiscard_assign_arrow_strmVar {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env} {op : AssignOp} {r : RegEnv} {stk : Env}
    {m : Mem} {os : OSState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x : String} {rhs : CExpr}
    {b : BlockId} {off : Int64} {fld : String} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} (h : InitLibzAllProps prog gEnv m0 os0)
    (hf : zStreamSchema.field? fld = some fd) (hna : isAggTy fd.ty = false)
    (hx : r.lookup x = some (.ptr b off, gzLookStrmTy)) (hnmv : x ∉ mv)
    (hrhs : vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh rhs
      fun rval rty s2 mv2 mh2 => vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + fd.off))
        fd.ty rval rty (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.assign op (.arrow (.var x) fld) rhs) K := by
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [gzStrm_fieldLayout h hf]
  dsimp only; simp only [hna, Bool.false_eq_true, ↓reduceIte]; exact hrhs

theorem gzLook_copyTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    {zvals : FieldVals}
    (hz : StructAt prog.tags m gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true zvals)
    (H : ∀ m1, StructAt prog.tags m1 gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true
        (zvals.set "avail_in" (.int .u32 (BitVec.ofInt 32 0))) →
      MemMutRange m m1 gz 144 148 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true (vals1.set "how" (.int .i32 (BitVec.ofInt 32 1))) →
          MemMutRange m1 m2 gz 72 76 →
          K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m2 os) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 10) := by
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_strmVar h (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m, os := os }) hz
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m1 _ hz1 hmm1 => ?_⟩
  obtain ⟨vals1, hsat1, Hk⟩ := H m1 hz1 hmm1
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
  exact Hk m2 hsat2 hmm2

end Zlib.Proof
