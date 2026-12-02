import Libpsl.Proof.Spec
import SepLogic.Tactic

/-!
# Null-argument exits of the public suffix predicates

The configured C bodies return `1` when both pointer arguments are null. These proofs
run the actual C function bodies from their parameter slots; they do not assume a
postcondition for `is_public_suffix` or any of its callees because this path returns
before making a call.
-/

namespace Libpsl.Proof.Queries

open C99 Machine C99.Sem C99.Spec C99.Logic Libpsl.Psl
open scoped SepLogic.Stepper

private def nullSuffixSpec (fn : FnDef) : FnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := Unit
  pre := fun _ args => hpure (args = List.replicate fn.params.length Val.null)
  ro := fun _ _ _ => True
  post := fun _ _ rv => hpure (rv = .int .i32 (BitVec.ofInt 32 1))

private def nullSuffix2Spec (fn : FnDef) : FnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := Unit
  pre := fun _ args => hpure (∃ ty, args = [.null, .null, .int .i32 ty])
  ro := fun _ _ _ => True
  post := fun _ _ rv => hpure (rv = .int .i32 (BitVec.ofInt 32 1))

/-- A null predicate call follows the actual early return in `psl_is_public_suffix`. -/
theorem psl_is_public_suffix_null_body {prog : Prog} {G : PMem} {n : Nat}
    :
    BodyValid prog strictPointerConfig libcExt G n "psl_is_public_suffix"
      pslTU_fn_psl_is_public_suffix (nullSuffixSpec pslTU_fn_psl_is_public_suffix) := by
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  have hnull : args = [Val.null, Val.null] := by
    obtain ⟨hp, hh⟩ := hpre
    subst h
    simpa [nullSuffixSpec, pslTU_fn_psl_is_public_suffix] using hp
  subst args
  have hparams : pslTU_fn_psl_is_public_suffix.params.map (·.ty) =
      (nullSuffixSpec pslTU_fn_psl_is_public_suffix).paramTys := rfl
  have hscalar : AllScalar pslTU_fn_psl_is_public_suffix.params := by
    simp only [pslTU_fn_psl_is_public_suffix, AllScalar]
    refine ⟨⟨ScalarKind.ptr, rfl⟩, ⟨ScalarKind.ptr, rfl⟩, True.intro⟩
  have hheap : sepList [] h := by
    obtain ⟨_, hh⟩ := hpre
    subst h
    rfl
  apply body_enter hparams rfl hscalar hco hH hheap
  intro m1 hS
  simp only [pslTU_fn_psl_is_public_suffix] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv] at ⊢
  c_steps
  all_goals c_exit (by
    intro h' hsep
    simp only [nullSuffixSpec, hpure]
    constructor
    · rfl
    · simpa [sepList, emp, removeAt] using hsep)

/-- The three-argument public predicate has the same null-argument early return. -/
theorem psl_is_public_suffix2_null_body {prog : Prog} {G : PMem} {n : Nat}
    :
    BodyValid prog strictPointerConfig libcExt G n "psl_is_public_suffix2"
      pslTU_fn_psl_is_public_suffix2 (nullSuffix2Spec pslTU_fn_psl_is_public_suffix2) := by
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  have hnull : ∃ ty, args = [Val.null, Val.null, .int .i32 ty] := by
    obtain ⟨hp, hh⟩ := hpre
    subst h
    exact hp
  obtain ⟨ty, hnull⟩ := hnull
  subst args
  have hparams : pslTU_fn_psl_is_public_suffix2.params.map (·.ty) =
      (nullSuffix2Spec pslTU_fn_psl_is_public_suffix2).paramTys := rfl
  have hscalar : AllScalar pslTU_fn_psl_is_public_suffix2.params := by
    simp only [pslTU_fn_psl_is_public_suffix2, AllScalar]
    refine ⟨⟨ScalarKind.ptr, rfl⟩, ⟨ScalarKind.ptr, rfl⟩, ⟨ScalarKind.int .i32, rfl⟩, True.intro⟩
  have hheap : sepList [] h := by
    obtain ⟨_, hh⟩ := hpre
    subst h
    rfl
  apply body_enter hparams rfl hscalar hco hH hheap
  intro m1 hS
  simp only [pslTU_fn_psl_is_public_suffix2] at hS ⊢
  simp [paramSlotsC] at hS
  simp [paramEnv] at ⊢
  c_steps
  all_goals c_exit (by
    intro h' hsep
    simp only [nullSuffix2Spec, hpure]
    constructor
    · rfl
    · simpa [sepList, emp, removeAt] using hsep)

end Libpsl.Proof.Queries
