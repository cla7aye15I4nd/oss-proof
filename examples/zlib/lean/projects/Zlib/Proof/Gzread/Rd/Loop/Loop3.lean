import Zlib.Proof.Gzread.Rd.Loop.Loop2

/-! # `gz_read` loop: `n = (unsigned)-1; if (n > len) n = (unsigned)len;` (`Zlib.Proof.GzreadRdLoop3`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_vcBinary_u32_u64_gt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32} {b : BitVec 64}
    {t2 : CTy} (ht2 : t2.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .gt (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .u32 a) (.int .u32) (.int .u64 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; rw [ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨trivial, ?_⟩
  have h3 : (BitVec.setWidth 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
  rw [h3]; exact hk

theorem gzrd_m1_toNat : (BitVec.ofInt 32 (-Int.ofNat 1)).toNat = 2 ^ 32 - 1 := by
  rw [BitVec.toNat_ofInt]; rfl

/-- `n = (unsigned)-1;` -/
theorem gzrd_read_s1 {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {R : RegEnv} {bid : BlockId} {m1 : Mem} {os1 : OSState} {s2 : AnnStmt} {rest : List AnnStmt}
    (hR : R.lookup "n" = none) (hs : GzrdSlotOK m1 bid)
    (H : ∀ m', Sem.writeVal m1 bid 0 (.int .u32) (.int .u32 (BitVec.ofInt 32 (-Int.ofNat 1))) = some m' →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
        { regs := R, stack := [("n", bid, .int .u32)], mem := m', os := os1 } (s2 :: rest)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := R, stack := [("n", bid, .int .u32)], mem := m1, os := os1 } (gzrdS1 :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrd_nWrite hR ?_
  rw [vcExprR_cast_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcCast_i32_to_u32 ?_
  exact gzrd_nFinish hs (fun mA hwA => H mA hwA)

end Zlib.Proof.GzreadRd
