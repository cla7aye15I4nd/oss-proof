import Zlib.Proof.Gzwrite.Wr.LargeB
import Zlib.Proof.Gzwrite.Wr.InvT
import Zlib.Proof.Gzwrite.Api.Puts2

/-! # `gz_write`, large-write loop body, part 1 (`Zlib.Proof.GzwriteWrLargeC`)

`unsigned n = (unsigned)-1; if (n > len) n = (unsigned)len;` gives `n = min(len, UINT_MAX)`; continuation
`GzwwLargeB3Hyp` (from `state->strm.avail_in = n;` on, with the block-local register `n`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzww_vcBindVal_u32 {bv : BitVec 32} {K : Val → Prop}
    (hk : ∀ bv' : BitVec 32, bv' = bv → K (.int .u32 bv')) : vcBindVal (.int .u32 bv) K := hk

theorem gzww_vcCast_u32_u32 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .u32) {v : BitVec 32}
    {K : Val → CTy → Prop} (hk : K (.int .u32 v) ty) : vcCast m ty (.int .u32 v) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true,
    ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hk)

theorem gzww_vcBinary_u32_u64_gt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32} {b : BitVec 64}
    {t2 : CTy} (ht2 : t2.intKind? = some .u64) {K : Val → CTy → Prop}
    (h1 : b.toNat < a.toNat → K (.int .i32 1) (.int .i32)) (h0 : a.toNat ≤ b.toNat → K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .u32 a) (.int .u32) (.int .u64 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; rw [ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨trivial, ?_⟩
  have e : (BitVec.setWidth 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  rw [e]
  by_cases hc : b.toNat < a.toNat
  · simp only [Sem.cmpOrd, show decide ((a.toNat : Int) > (b.toNat : Int)) = true from by simpa using hc, ↓reduceIte]
    exact h1 hc
  · simp only [Sem.cmpOrd, show decide ((a.toNat : Int) > (b.toNat : Int)) = false from by simpa using hc,
      Bool.false_eq_true, ↓reduceIte]
    exact h0 (by omega)

/-- The large-loop body statements after the two `n` statements. -/
def gzwwLargeBodyRest (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwLargeBody L with
  | .block ss => ss.drop 2
  | _ => []

theorem gzww_large_n {prog : Prog} {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl1 : L 1 = some (gzwwLargeAnn P))
    {gz : BlockId} {bufPtr : Val} {l len : BitVec 64} {roomV rt : Val} {mm : Mem} {oss : OSState} {kk : ContPost}
    (HA : ∀ nb : BitVec 32, nb.toNat = min l.toNat (2 ^ 32 - 1) → ∀ k' : ContPost, k'.onReturn = kk.onReturn →
      (∀ s, kk.normal (s.exitBlock 6 0) → k'.normal s) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := ("n", .int .u32 nb, .int .u32) :: gzwwRegs gz bufPtr l len roomV rt, stack := [], mem := mm, os := oss }
        (gzwwLargeBodyRest L)) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
      { regs := gzwwRegs gz bufPtr l len roomV rt, stack := [], mem := mm, os := oss } (gzwwLargeBody L) := by
  unfold gzwwLargeBodyRest at HA
  unfold gzwwLargeBody gzwwLargeList gzwwLarge at HA ⊢
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at HA ⊢
  simp only [hl1, Nat.zero_add, List.contains, List.elem, Bool.false_eq_true, ↓reduceIte] at HA ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_cast_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcCast_i32_to_u32 ?_
  refine gzww_vcCast_u32_u32 rfl ?_
  refine ⟨by gz_decls, by gz_decls, rfl, vst_int _, gzww_vcBindVal_u32 fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk]
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  have hm1 : (BitVec.ofInt 32 (-1)).toNat = 2 ^ 32 - 1 := by decide
  refine gzww_vcBinary_u32_u64_gt rfl (fun hlt => ?_) (fun hge => ?_)
  · refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine GzwriteApi.gzwa_vcCast_u64_u32 rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, gzww_vcCast_u32_u32 rfl ⟨vst_int _, gzww_vcBindVal_u32 fun v1 hv1 => ?_⟩⟩
    subst hv1
    dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine HA _ ?_ _ rfl (fun s h => h)
    rw [hm1] at hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · refine vcBranch_int_eq_zero rfl ?_
    refine HA _ ?_ _ rfl (fun s h => h)
    rw [hm1] at hge ⊢; omega

end Zlib.Proof.GzwriteWr
