import Zlib.Proof.Gzwrite.Zero.Pos

/-! # `gz_zero`, loop body statement 9:
`if (ret == -1) { strm->avail_in = 0; strm->next_in = state->in; return -1; }` (`Zlib.Proof.GzwriteZeroRet`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzZero_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nv fv : Val} {r : BitVec 32}
    {vals vz : FieldVals} {ib : BlockId}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvi : vals "in" = some (.ptr ib 0))
    (hst : StructAt prog.tags m gz 136 zStreamSchema true vz)
    (H0 : r ≠ BitVec.ofInt 32 (-1) →
      K.normal { regs := gzZeroRegsV gz nv (.int .i32 r) fv, stack := [], mem := m, os := os })
    (H1 : r = BitVec.ofInt 32 (-1) → ∀ m1 v m2, StructAt prog.tags m1 gz 136 zStreamSchema true (vz.set "avail_in" v) →
      v = Sem.ofIntCast .u32 (valIntNum .i32 (BitVec.ofInt 32 0)) → MemMutRange m m1 gz 144 148 →
      StructAt prog.tags m2 gz 136 zStreamSchema true ((vz.set "avail_in" v).set "next_in" (.ptr ib 0)) →
      MemMutRange m1 m2 gz 136 144 →
      K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz nv (.int .i32 r) fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 8) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl0]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcBinary_i32_cmpne_w (Or.inr rfl) ?_
  refine vcBranch_ite_i32 (fun he => ?_) (fun he => H0 (fun h' => he ((cmpOrd_eq_toInt _ _).mpr h')))
  have hr := (cmpOrd_eq_toInt _ _).mp he
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (fd := gzwAvailInFd) rfl rfl List.not_mem_nil rfl rfl hst
    gzw_field_avail_in rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fd := gzwAvailInFd) hst gzw_field_avail_in rfl rfl (fun _ hp => by cases hp) ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m1 _ hst1 hmut1 => ?_⟩
  have e : (Int64.toInt 136).toNat = 136 := by decide
  rw [e] at hmut1
  have hsat1 := hsat.of_memMut_field hmut1 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (fd := gzwNextInFd) rfl rfl List.not_mem_nil rfl rfl hst1
    gzw_field_next_in rfl ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat1 (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) (fun _ hp => by cases hp) (by rw [FieldVals.clear_ne _ (by decide)]; exact hvi) ?_
  refine StructAt.vc_write_match_at (fd := gzwNextInFd) hst1 gzw_field_next_in rfl rfl (fun _ hp => by cases hp) ?_
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwNextInFd.ty (Val.ptr ib 0) = some (Val.ptr ib 0) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by simp [ValScalarTyped, gzwNextInFd, CTy.unqual], fun m2 _ hst2 hmut2 => ?_⟩
  rw [e] at hmut2
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact H1 hr m1 _ m2 hst1 rfl hmut1 hst2 hmut2

end Zlib.Proof
