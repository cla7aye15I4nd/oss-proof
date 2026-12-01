import Libpsl
import SepLogic

/-! A small SafeN body proof against the actual `psl.c` translation. -/

namespace Libpsl.Proof

open Machine C99 C99.Sem C99.Proof C99.Logic

private def pslIdnaCloseFn : FnDef := Libpsl.Psl.pslTU_fn_psl_idna_close

private def pslIdnaCloseSpec : FnSpec where
  paramTys := pslIdnaCloseFn.params.map (·.ty)
  retTy := .void
  pre := fun _ _ => emp
  post := fun _ _ _ => emp

/-- The `(void)idna` helper body from the imported `src/psl.c` is safe for every
step index under the empty ownership precondition. -/
theorem pslIdnaClose_body_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n pslIdnaCloseFn.name pslIdnaCloseFn pslIdnaCloseSpec := by
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  have hCoerced : Coerced m pslIdnaCloseSpec.paramTys args := coerce_inv hco
  change Coerced m [CTy.ptr (CTy.typedef "psl_idna_t" (CTy.ptr CTy.void))] args at hCoerced
  have hArgs : ∃ a, args = [a] := by
    cases args with
    | nil => simp [Coerced] at hCoerced
    | cons a rest =>
      cases rest with
      | nil => exact ⟨a, rfl⟩
      | cons b rest => simp [Coerced] at hCoerced
  obtain ⟨arg, rfl⟩ := hArgs
  have hparams : pslIdnaCloseFn.params.map (·.ty) = pslIdnaCloseSpec.paramTys := rfl
  have hvar : pslIdnaCloseSpec.variadic = false := rfl
  have hscalar : AllScalar pslIdnaCloseFn.params := by
    change (∃ sk, scalarKind? (CTy.ptr (CTy.typedef "psl_idna_t" (CTy.ptr CTy.void))) = some sk) ∧ True
    exact ⟨⟨.ptr, rfl⟩, trivial⟩
  have hEmpty : h = PMem.empty := hpre
  have hl : sepList [] h := by simpa [sepList, emp] using hEmpty
  refine body_enter (prog := prog) (cfg := cfg) (ext := ext) (n := n)
    (f := pslIdnaCloseFn.name) (fn := pslIdnaCloseFn)
    (S := pslIdnaCloseSpec) (K := .callFrame env blks pslIdnaCloseFn.retTy
      pslIdnaCloseFn.body fs ctx k) (atoms0 := []) hparams hvar hscalar hco hH hl ?_
  intro m1 hS
  c_logic_steps
  all_goals c_exit (fun _ hOwned => by
    simpa [pslIdnaCloseSpec, pslIdnaCloseFn, Libpsl.Psl.pslTU_fn_psl_idna_close,
      paramSlotsC, removeAt, sepList, emp] using hOwned)

end Libpsl.Proof
