import Libpsl.Proof.Spec
import C99.Proof

/-!
# Capacity arithmetic for the loader-owned suffix vector

The text loader allocates its suffix vector with `8 * 1024` entries.  A
successful `vector_add` growth doubles `max`, but first returns `-1` when
`max > 2147483647 / 2`.  This module records the exact capacity history that
the loader can produce and derives the signed-int bounds needed by
`vector_find`'s `(l + r) / 2` expression.  These facts are deliberately
separate from `vectorReadable`: readability alone does not encode allocation
provenance or the history of `vector_add`.
-/

namespace Libpsl.Proof.Queries

def suffixVectorInitialCapacity : Nat := 8 * 1024
def vectorAddGrowLimit : Nat := 2147483647 / 2
def vectorFindCapacityLimit : Nat := 2 ^ 30

/-- Capacity effect of the source guard followed by `v->max *= 2`; `none`
means the guard returns `-1` before allocation or reallocation. -/
def vectorAddGrowOutcome (cap : Nat) : Option Nat :=
  if cap > vectorAddGrowLimit then none else some (2 * cap)

/-- The guard statement extracted from the actual `vector_add` function AST. -/
def vectorAddGrowGuardStmt : Option C99.CStmt :=
  match Libpsl.Psl.pslTU_fn_vector_add.body with
  | .block ((.ifStmt _ (.block (_ :: guard :: _)) _) :: _) => some guard
  | _ => none

theorem actual_vector_add_grow_guard_stmt :
    vectorAddGrowGuardStmt = some (C99.CStmt.ifStmt
      ((C99.CExpr.binary .eq (.arrow (.var "v") "cur") (.arrow (.var "v") "max")).logAnd
        (C99.CExpr.binary .gt (.arrow (.var "v") "max")
          (C99.CExpr.binary .div (.lit 2147483647) (.lit 2))))
      (C99.CStmt.returnStmt (some (.unary .neg (.lit 1)))) none) := by
  simp [vectorAddGrowGuardStmt, Libpsl.Psl.pslTU_fn_vector_add]

/-- The suffix-vector allocation statement in the actual text-loader AST. -/
def loadFpVectorAllocStmt : Option C99.CStmt :=
  match Libpsl.Psl.pslTU_fn_psl_load_fp.body with
  | .block ss => ss[17]?
  | _ => none

theorem actual_load_fp_vector_alloc_is_8192 :
    loadFpVectorAllocStmt = some (.expr
      (.assign .eq (C99.CExpr.arrow (.var "psl") "suffixes")
        ((C99.CExpr.var "vector_alloc").call
          [C99.CExpr.binary .mul (.lit 8) (.lit 1024), C99.CExpr.var "suffix_compare_array"]))) := by
  simp [loadFpVectorAllocStmt, Libpsl.Psl.pslTU_fn_psl_load_fp]

theorem vector_alloc_initial_capacity_is_8192 : suffixVectorInitialCapacity = 8192 := by
  decide

/-- The exact source guard rejects a grow request at 2^30, before it can
double the signed `int` capacity. -/
theorem vector_add_source_guard_rejects_at_limit :
    vectorAddGrowOutcome vectorFindCapacityLimit = none := by
  decide

/-- Exact successful-capacity history for repeated calls to `vector_add`.
Failed allocation leaves the capacity unchanged, so it need not be represented
as a step. -/
inductive LoaderVectorCapacity : Nat → Prop
  | initial : LoaderVectorCapacity suffixVectorInitialCapacity
  | grow {cap : Nat} : LoaderVectorCapacity cap → cap ≤ vectorAddGrowLimit →
      LoaderVectorCapacity (2 * cap)

theorem loaderVectorCapacity_pow {cap : Nat} (h : LoaderVectorCapacity cap) :
    ∃ k, cap = suffixVectorInitialCapacity * 2 ^ k ∧ k ≤ 17 := by
  induction h with
  | initial => exact ⟨0, by simp [suffixVectorInitialCapacity], by omega⟩
  | @grow cap hcap hguard ih =>
      obtain ⟨k, rfl, hk⟩ := ih
      refine ⟨k + 1, ?_, ?_⟩
      · simp [suffixVectorInitialCapacity, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
      · have hk' : k ≤ 16 := by
          by_cases hk17 : k = 17
          · subst k
            simp [suffixVectorInitialCapacity, vectorAddGrowLimit] at hguard
          · have hklt : k < 17 := Nat.lt_of_le_of_ne hk hk17
            omega
        exact Nat.succ_le_succ hk'

theorem loaderVectorCapacity_le_limit {cap : Nat} (h : LoaderVectorCapacity cap) :
    cap ≤ vectorFindCapacityLimit := by
  obtain ⟨k, rfl, hk⟩ := loaderVectorCapacity_pow h
  have hp : 2 ^ k ≤ 2 ^ 17 := by
    exact Nat.pow_le_pow_right (by omega) hk
  change suffixVectorInitialCapacity * 2 ^ k ≤ 2 ^ 30
  calc
    suffixVectorInitialCapacity * 2 ^ k ≤ suffixVectorInitialCapacity * 2 ^ 17 :=
      Nat.mul_le_mul_left _ hp
    _ = 2 ^ 30 := by decide

/-- At the final reachable capacity, the source's `max > INT_MAX / 2` guard
fires before allocation/reallocation. -/
theorem vector_add_rejects_growth_at_limit :
    vectorFindCapacityLimit > vectorAddGrowLimit := by
  decide

/-- A successful grow preserves the loader provenance invariant. -/
theorem vector_add_successful_grow_preserves {cap : Nat}
    (hcap : LoaderVectorCapacity cap) (hguard : cap ≤ vectorAddGrowLimit) :
    LoaderVectorCapacity (2 * cap) :=
  .grow hcap hguard

/-- Every non-rejected source grow doubles a reachable loader capacity while
preserving its capacity-history invariant. -/
theorem vector_add_source_success_preserves {cap next : Nat}
    (hcap : LoaderVectorCapacity cap)
    (hresult : vectorAddGrowOutcome cap = some next) :
    LoaderVectorCapacity next := by
  simp only [vectorAddGrowOutcome] at hresult
  split at hresult
  · simp at hresult
  · have heq : next = 2 * cap := by simpa using hresult.symm
    rw [heq]
    apply vector_add_successful_grow_preserves hcap
    omega

/-- For a loader-created vector, every pair of nonnegative binary-search
indices below `cur` can be added without signed-32 overflow. -/
theorem vector_find_midpoint_sum_no_i32_overflow {cap cur l r : Nat}
    (hcap : LoaderVectorCapacity cap) (hcur : cur ≤ cap)
    (hl : l < cur) (hr : r < cur) :
    l + r < 2 ^ 31 := by
  have hbound := loaderVectorCapacity_le_limit hcap
  change cap ≤ 2 ^ 30 at hbound
  omega

/-- The concrete loader capacity limit also bounds `l + r` by `INT_MAX`.
This is the signed range needed before evaluating the actual C addition. -/
theorem vector_find_midpoint_sum_le_int_max {cap cur l r : Nat}
    (hcap : LoaderVectorCapacity cap) (hcur : cur ≤ cap)
    (hl : l < cur) (hr : r < cur) :
    l + r ≤ 2147483647 := by
  have hbound := loaderVectorCapacity_le_limit hcap
  change cap ≤ 2 ^ 30 at hbound
  omega

/-- If `cur` is only bounded by the signed `int` maximum, the actual
`vector_find` midpoint addition can overflow.  This witnesses why
`vectorReadable` by itself is not enough to justify the source expression. -/
theorem vector_find_readable_bound_alone_not_enough :
    ∃ cur l r : Nat, cur ≤ 2147483647 ∧ l < cur ∧ r < cur ∧
      2147483647 < l + r := by
  refine ⟨2147483647, 2147483646, 2147483646, by omega, by omega, by omega, ?_⟩
  omega

end Libpsl.Proof.Queries
