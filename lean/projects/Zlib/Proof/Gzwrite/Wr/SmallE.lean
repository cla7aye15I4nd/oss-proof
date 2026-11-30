import Zlib.Proof.Gzwrite.Wr.SmallD

/-! # `gz_write`, small-write loop body, part 5 (`Zlib.Proof.GzwriteWrSmallE`)

`buf = (const char *)buf + copy; len -= copy;` (`copy ≤ len` readable user bytes). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzww_vcBindVal_ptr {b : BlockId} {off : Int64} {K : Val → Prop}
    (hk : ∀ off' : Int64, off' = off → K (.ptr b off')) : vcBindVal (.ptr b off) K := hk

def gzwwSmallBodyRest10 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwSmallBody L with
  | .block ss => ss.drop 10
  | _ => []

theorem gzww_small_s8 {prog : Prog} {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {l len : BitVec 64} {roomV : Val} {m4 : Mem} {oss : OSState} {k' : ContPost}
    {gz bb : BlockId} {bblk : Block} {X : Nat} {hv cp : BitVec 32}
    (hbblk : m4.blocks bb = some bblk) (hbin : X + cp.toNat ≤ bblk.size) (hcl : cp.toNat ≤ l.toNat)
    (H10 : ∀ l2 : BitVec 64, l2.toNat = l.toNat - cp.toNat →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := gzwwSRegs gz (.ptr bb (Int64.ofNat (X + cp.toNat))) l2 len roomV (.int .u32 hv) (.int .u32 cp),
          stack := [], mem := m4, os := oss } (gzwwSmallBodyRest10 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := gzwwSRegs gz (.ptr bb (Int64.ofNat X)) l len roomV (.int .u32 hv) (.int .u32 cp), stack := [],
        mem := m4, os := oss } (gzwwSmallBodyRest8 L) := by
  unfold gzwwSmallBodyRest10 gzwwSmallBody gzwwSmall at H10
  unfold gzwwSmallBodyRest8 gzwwSmallBody gzwwSmall
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H10 ⊢
  simp only [hl0, List.drop] at H10 ⊢
  -- buf = (const char *)buf + copy;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_ptr_ptr ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcBinary_ptr_add_byte_u32 rfl (by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .i8)) = 1; rw [sizeofTy_int]; rfl) hbblk hbin ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, vcCast_ptr_ptr ⟨Or.inr ⟨_, _, rfl⟩, gzww_vcBindVal_ptr fun off' hoff' => ?_⟩⟩
  subst hoff'
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  -- len -= copy;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, Val.noConfusion, gzww_vcBinary_u64_u32_sub rfl ?_⟩
  refine vcCast_u64 ⟨vst_int _, vcBindVal_u64 fun l2 hl2 => ?_⟩
  have hl2N : l2.toNat = l.toNat - cp.toNat := by
    have key : ∀ (L C : Nat), C ≤ L → L < 2 ^ 64 → C < 2 ^ 32 → (2 ^ 64 - C % 2 ^ 64 + L) % 2 ^ 64 = L - C := by
      intros; omega
    rw [hl2, BitVec.toNat_sub, BitVec.toNat_setWidth]; exact key _ _ hcl l.isLt cp.isLt
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  exact H10 l2 hl2N

end Zlib.Proof.GzwriteWr
