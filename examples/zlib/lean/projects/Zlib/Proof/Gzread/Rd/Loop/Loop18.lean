import Zlib.Proof.Gzread.Rd.Loop.Loop17

/-! # `gz_read` loop: the exit facts, the exit obligation (loop tail and function post), and the back edge
through `while (len && !err)` (`Zlib.Proof.GzreadRdLoop18`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Facts at a loop exit: the loop-head facts with the tight `GzStateInv` and without `len > 0`. -/
def GzrdReadExitFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (bb : BlockId) (boff : Int64)
    (len0 : BitVec 64) (bid : BlockId) (m2 : Mem) (os2 : OSState) (gw2 : GzWitness)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) (got len : BitVec 64) (boffC : Int64) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 (fun b => b = bb ∨ b = bid) m1 os1 gw1 ∧
  (∀ rb, os2.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os2.readBudget.isSome = true → os1.readBudget.isSome = true) ∧
  (GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m1 gw1) ∧
  got.toNat + len.toNat = len0.toNat ∧ boffC.toInt = boff.toInt + got.toNat ∧
  (got.toNat = 0 ∨ Readable m1 (.ptr bb boff) got.toNat) ∧
  PreservesOutsideRange m2 m1 bb boff len0.toNat ∧
  ¬ (bb ∈ gw1.ownedList ∨ bb = os1.errnoBlk ∨ os1.strerrorBlk = some bb ∨ bb = bid) ∧
  GzrdSlotOK m1 bid ∧ (m1.blocks bb).isSome = true ∧ GzrdSkipHaveOK prog.tags m1 gw1.gzBid

/-- The loop tail `if (len && state->eof) state->past = 1; return got;` and the function post, at a loop exit. -/
def GzrdReadExitObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    Prop :=
  ∀ m os (gw : GzWitness) (bb : BlockId) (boff : Int64) len bid mA m2 os2 gw2,
    GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2 →
    ∀ (gwX : GzWitness) (gotX lenX : BitVec 64) (boffX : Int64) (errX : BitVec 32) (mX : Mem) (osX : OSState),
      GzrdReadExitFacts prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
          stack := [("n", bid, .int .u32)], mem := mX, os := osX } gzrdReadTail

theorem gzrd_logNot_i32 (bv : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcUnary .logNot (.int .i32 bv) K = (True ∧ K (.int .i32 (if bv == 0 then 1 else 0)) (.int .i32)) := rfl

/-- The condition `len && !err`. -/
theorem gzrd_readCond {prog : Prog} {gEnv : Env} {contracts : ContractEnv} {gz : BlockId} {buf : Val}
    {len got : BitVec 64} {e : BitVec 32} {stk : Env} {m : Mem} {os : OSState} {P Q : SymState → Prop}
    (HP : len ≠ 0 → e = 0 →
      P { regs := gzrdReadRegs gz buf len (.int .u64 got) (.int .i32 0), stack := stk, mem := m, os := os })
    (HQ : (len = 0 ∨ e ≠ 0) →
      Q { regs := gzrdReadRegs gz buf len (.int .u64 got) (.int .i32 e), stack := stk, mem := m, os := os }) :
    vcExprR prog zlibPointerConfig contracts gEnv
      { regs := gzrdReadRegs gz buf len (.int .u64 got) (.int .i32 e), stack := stk, mem := m, os := os } [] []
      gzrdReadCond (fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)) := by
  rw [vcExprR_logAnd_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  by_cases hl : len = 0
  · subst hl
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HQ (Or.inl rfl)))
  refine vcBranch_int_ne_zero hl ?_
  rw [vcExprR_unary_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  erw [gzrd_logNot_i32]
  refine ⟨trivial, ?_⟩
  by_cases he : e = 0
  · subst he
    exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HP hl rfl))
  · exact vcBranch_int_eq_zero (by rw [ite_eq_right_iff]; intro hc; exact absurd (beq_iff_eq.mp hc) he)
      (vcBranch_int_eq_zero rfl (HQ (Or.inr he)))

end Zlib.Proof.GzreadRd
