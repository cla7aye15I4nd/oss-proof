import Zlib.Proof.Infback.Main.Main14
import Zlib.Proof.Infback.Callbacks

/-!
# `Zlib.Proof.InfbackMain15` — generic VCs for the prologue statements 15..24
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `x = 0;` for an integer register `x`. -/
theorem vc_reg_lit0 {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {x : String}
    {old : Val} {k : IntKind}
    (hlu : regs.lookup x = some (old, .int k))
    (hk : kp.normal ⟨regs.set x (.int k (BitVec.ofInt k.bits 0)) (.int k), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      (.expr (CExpr.assign AssignOp.eq (CExpr.var x) (CExpr.lit 0))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [hlu]
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro bv' hbv'
  subst hbv'
  exact hk

end Zlib.Proof.Infback
