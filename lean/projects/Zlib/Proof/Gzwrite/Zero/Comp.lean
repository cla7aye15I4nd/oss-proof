import Zlib.Proof.Gzwrite.Zero.Stores
import Zlib.Proof.Gzwrite.Zero.VC2
import Zlib.Proof.Gzwrite.StoreU32

/-! # `gz_zero`, loop body statements 5-6: `ret = gz_comp(state, Z_NO_FLUSH); n -= strm->avail_in;`
(`Zlib.Proof.GzwriteZeroComp`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem ofIntCast_i32_val_w (r : BitVec 32) : Sem.ofIntCast .i32 (valIntNum .i32 r) = .int .i32 r := by
  show Val.int .i32 (BitVec.ofInt 32 r.toInt) = _
  rw [BitVec.ofInt_toInt]

theorem gzZero_comp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some C.spec.toCallContract)
    {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nb : BitVec 32} {rv fv : Val}
    (hpreC : GzCompPre prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0])
    (H : ∀ (r : BitVec 32) m1 os1, GzCompPostC prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] (.int .i32 r) m1 os1 →
      ∃ (vz : FieldVals) (a : BitVec 32), StructAt prog.tags m1 gz 136 zStreamSchema true vz ∧
        vz "avail_in" = some (.int .u32 a) ∧
        vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
          { regs := gzZeroRegsV gz (.int .u32 (nb - a)) (.int .i32 r) fv, stack := [], mem := m1, os := os1 }
          ((gzZeroIterList cfg).drop 6)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 4) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨C.sym_eq, C.retTy_eq.symm, by rw [C.paramTys_eq], C.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [coerceCallArgs_gz_comp_w C gz]
  dsimp only
  rw [C.pre_eq]
  refine ⟨hpreC, fun rv' m1 os1 hpo => ?_⟩
  rw [C.post_eq] at hpo
  obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv' = .int .i32 r := by
    obtain ⟨⟨⟨⟨_, _, r, _, _, hrv, _⟩, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
  subst hrv
  obtain ⟨vz, a, hsz, hva, Hk⟩ := H r m1 os1 hpo
  rw [C.retTy_eq]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
  refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
  subst hbv
  try dsimp only
  -- n -= strm->avail_in;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  refine sh_vcExprR_arrow hsz rfl rfl List.not_mem_nil rfl rfl gzw_field_avail_in rfl
    (fun _ hp => by cases hp) hva ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  refine vcBinary_u32_sub_t rfl rfl ?_
  refine vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩
  subst hbv
  try dsimp only
  have e3 : (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 r) : BitVec 32) = r := BitVec.ofInt_toInt
  erw [bv_ofInt_valIntNum_u32, e3]
  exact Hk

end Zlib.Proof
