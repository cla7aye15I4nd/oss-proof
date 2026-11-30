import Zlib.Proof.Gzwrite.Zero.First
import Zlib.Proof.Gzwrite.Comp.DirNext

/-! # `gz_zero`, loop body statements 3-4: `strm->avail_in = n;` and `strm->next_in = state->in;`
(`Zlib.Proof.GzwriteZeroStores`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzZero_storeAvail {prog : Prog} {gEnv : Env}
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nb : BitVec 32} {rv fv : Val}
    {vz : FieldVals}
    (hst : StructAt prog.tags m gz 136 zStreamSchema true vz)
    (H : ∀ m1 (v : Val), StructAt prog.tags m1 gz 136 zStreamSchema true (vz.set "avail_in" v) →
      v = Sem.ofIntCast .u32 (valIntNum .u32 nb) →
      MemMutRange m m1 gz 144 148 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m1, os := os } ((gzZeroIterList cfg).drop 3)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 2) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (fd := gzwAvailInFd) rfl rfl List.not_mem_nil rfl rfl hst
    gzw_field_avail_in rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_write_match_at (fd := gzwAvailInFd) hst gzw_field_avail_in rfl rfl (fun _ hp => by cases hp) ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m1 _ hst1 hmut1 => ?_⟩
  have e : (Int64.toInt 136).toNat = 136 := by decide
  rw [e] at hmut1
  exact H m1 _ hst1 rfl hmut1

end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzZero_storeNext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nb : BitVec 32} {rv fv : Val}
    {vals vz : FieldVals} {ib : BlockId}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvi : vals "in" = some (.ptr ib 0))
    (hst : StructAt prog.tags m gz 136 zStreamSchema true vz)
    (H : ∀ m2, StructAt prog.tags m2 gz 136 zStreamSchema true (vz.set "next_in" (.ptr ib 0)) →
      MemMutRange m m2 gz 136 144 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m2, os := os } ((gzZeroIterList cfg).drop 4)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 3) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (fd := gzwNextInFd) rfl rfl List.not_mem_nil rfl rfl hst
    gzw_field_next_in rfl ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) (fun _ hp => by cases hp) hvi ?_
  refine StructAt.vc_write_match_at (fd := gzwNextInFd) hst gzw_field_next_in rfl rfl (fun _ hp => by cases hp) ?_
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwNextInFd.ty (Val.ptr ib 0) = some (Val.ptr ib 0) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by simp [ValScalarTyped, gzwNextInFd, CTy.unqual], fun m2 _ hst2 hmut2 => ?_⟩
  have e : (Int64.toInt 136).toNat = 136 := by decide
  rw [e] at hmut2
  exact H m2 hst2 hmut2

end Zlib.Proof
