import Libpsl.Proof.LookupCalls

/-! Short-circuit conditions in the DAFSA walk. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem walk_branch_one {A B : Prop} (h : A) : vcBranch (.int .i32 1) A B := by
  rw [vcBranch_int]
  exact ⟨fun _ => h, fun hf => False.elim (hf (by decide))⟩

theorem walk_branch_zero {A B : Prop} (h : B) : vcBranch (.int .i32 0) A B := by
  simpa [vcBranch_int] using h

abbrev walkKey : CExpr := .binary .ne (.var "key") (.var "key_end")
abbrev walkEOL : CExpr := .unary .logNot eolCall

/-- The two tests short-circuit in opposite orders. Either successful guard puts the key
strictly before its end, and both tests preserve the caller's memory. -/
theorem walk_guard {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) (keyFirst : Bool)
    {m : Mem} {os : OSState} {p o j : Nat} {mb : Val} (hst : V.State bt m p o j mb)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (ht : ∀ m', MemUnchanged m m' → j < V.KL →
      K (.int .i32 1) (.int .i32) {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] [])
    (hf : ∀ m', MemUnchanged m m' →
      K (.int .i32 0) (.int .i32) {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] []
      (if keyFirst then walkKey.logAnd walkEOL else walkEOL.logAnd walkKey) K := by
  cases keyFirst
  · rw [ite_eq_right (by decide), vcExprR_logAnd_mk, walkEOL, vcExprR_unary_mk]
    apply eol_call hP hno hS V dc hst
    intro r m' hm
    rw [vcUnary_int_mk]
    refine ⟨trivial, ?_⟩
    by_cases hr : r = 0
    · simp only [vcUnBody, hr, beq_self_eq_true, ↓reduceIte]
      apply walk_branch_one
      apply key_test V dc (hst.of_blocks (fun b _ => hm.2 b)) false
      by_cases he : j = V.KL
      · rw [show decide (j = V.KL) = true from decide_eq_true he]
        exact walk_branch_zero (hf _ hm)
      · rw [decide_eq_false he]
        have hj := hst.2.2.2.2.2.2.2.2.2.2
        exact walk_branch_one (ht _ hm (by omega))
    · simp only [vcUnBody, beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ↓reduceIte]
      exact walk_branch_zero (hf _ hm)
  · rw [ite_eq_left rfl, vcExprR_logAnd_mk]
    apply key_test V dc hst false
    by_cases he : j = V.KL
    · rw [decide_eq_true he]
      exact walk_branch_zero (hf _ ⟨Nat.le_refl _, fun _ => rfl⟩)
    · have hj := hst.2.2.2.2.2.2.2.2.2.2
      simp only [decide_eq_false he, beq_self_eq_true, ↓reduceIte]
      apply walk_branch_one
      rw [walkEOL, vcExprR_unary_mk]
      apply eol_call hP hno hS V dc hst
      intro r m' hm
      rw [vcUnary_int_mk]
      refine ⟨trivial, ?_⟩
      by_cases hr : r = 0
      · simp only [vcUnBody, hr, beq_self_eq_true, ↓reduceIte]
        exact walk_branch_one (ht _ hm (by omega))
      · simp only [vcUnBody, beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ↓reduceIte]
        exact walk_branch_zero (hf _ hm)

/-- A successful match permits the next graph read and cursor advance. -/
theorem match_guard {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) (last : Bool)
    {m : Mem} {os : OSState} {p o j : Nat} {mb : Val} (hst : V.State bt m p o j mb) (hj : j < V.KL)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hmiss : ∀ m', MemUnchanged m m' →
      K (.int .i32 1) (.int .i32) {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] [])
    (hhit : ∀ m', MemUnchanged m m' → o < V.L →
      K (.int .i32 0) (.int .i32) {regs := V.bregs dc, stack := V.stk, mem := m', os := os} [] []) :
    vcExprR prog strictPointerConfig specs.toContracts baseEnv
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} [] []
      (.unary .logNot (if last then iecmCall else isMatchCall)) K := by
  rw [vcExprR_unary_mk]
  apply match_call hP hno hS V dc last hst hj
  intro r m' hm bound
  rw [vcUnary_int_mk]
  refine ⟨trivial, ?_⟩
  by_cases hr : r = 0
  · simp only [vcUnBody, hr, beq_self_eq_true, ↓reduceIte]
    exact hmiss _ hm
  · simp only [vcUnBody, beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ↓reduceIte]
    exact hhit _ hm (bound hr)

end Libpsl.Proof
