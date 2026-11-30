import Zlib.Proof.Gzread.Load.VC9

/-! # `gz_load` post-loop statements (`Zlib.Proof.GzreadLoadVC10`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_i32_cmp2_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .lt ∨ op = .eq) {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op a.toInt b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  rcases hop with rfl | rfl <;>
  · unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
    simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt]
    exact ⟨trivial, hk⟩

theorem exitFn_nil (r : RegEnv) (m : Mem) (os : OSState) : (SymState.mk r [] m os).exitFn = m := by
  cases m; simp [SymState.exitFn, Mem.freeStack]

/-- `return 0;` -/
theorem gzLoad_return0 {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {k : ContPost}
    {r : RegEnv} {mc : Mem} {osc : OSState} (H : k.onReturn (.int .i32 0) mc osc) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k (SymState.mk r [] mc osc)
      (.returnStmt (some (.lit 0))) := by
  rw [show (SymState.mk r [] mc osc) = { regs := r, stack := [], mem := mc, os := osc } from rfl,
    vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  simp only [Sem.ofIntCast]
  refine vcReturn_i32 ?_
  rw [exitFn_nil]; exact H

end Zlib.Proof
