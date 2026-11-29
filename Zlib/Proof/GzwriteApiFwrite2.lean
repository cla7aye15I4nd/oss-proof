import Zlib.Proof.GzwriteApiFwrite
import Zlib.Proof.GzwriteApiWrite3

/-! # `gzfwrite` body, segment 3 (`Zlib.Proof.GzwriteApiFwrite2`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_fwrite_probe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} (hX : False) :
    GzwaFwriteTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw bufPtr size nitems k m3 hpre hbufT hinv0 hmode hlib3 F he hk
  dsimp only [gzwaFwriteTail, gzwriteTU_fn_gzfwrite, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBinary
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, vcIntBinOp, valIntNum, Sem.ofIntCast]
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, vcCast_int rfl ?_⟩
  simp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨_, rfl⟩, vcBindVal_u64 fun bv hbv => ?_⟩
  subst hbv
  simp only [string_beq_eq_decide, decide_true, decide_false, ↓reduceIte, RegEnv.set, String.reduceEq,
    Bool.false_eq_true]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  by_cases hs0 : size = 0
  · subst hs0
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine vcBranch_int_eq_zero BitVec.mul_zero ?_
    rw [vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
    exact ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
      cases gzWitness_eq_of_inv hb0 hi0 hinv0; exact ⟨_, F⟩⟩⟩
  · refine vcBranch_int_ne_zero hs0 ?_
    rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    unfold vcBinary
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, vcIntBinOp, valIntNum, Sem.ofIntCast]
    rw [hua]
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hsN : (size.toNat : Int) ≠ 0 := by
      intro h0; apply hs0; apply BitVec.eq_of_toNat_eq
      have : size.toNat = 0 := by omega
      rw [this]; rfl
    refine ⟨⟨hsN, trivial⟩, ?_⟩
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual, CTy.intKind?]
    simp only [hua, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, true_and,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    trace_state
  exact hX.elim

end Zlib.Proof.GzwriteApi
