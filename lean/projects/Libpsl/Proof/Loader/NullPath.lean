import Libpsl.Code.src.«psl.c»
import C99.Spec
import VCGen.Call
import VCGen.AutoCore

namespace Libpsl.Proof.Loader

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen Libpsl.Psl

private def loaderCfg : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

private abbrev loaderExt : ExtHandler := Libc.ExtStep

private abbrev loaderNoSpecs (prog : Prog) : SpecEnv prog loaderCfg loaderExt :=
  SpecEnv.empty prog loaderCfg loaderExt

/-- The null-pointer early return of the actual `suffix_merge_duplicates` body is safe. -/
theorem suffixMerge_null_vcFn (prog : Prog) :
    vcFn prog loaderCfg (loaderNoSpecs prog)
      pslTU_fn_suffix_merge_duplicates
      (annotateCStmt {} pslTU_fn_suffix_merge_duplicates.body)
      (fun _ _ args => args = [.null])
      (fun m os _ _ m' os' => m' = m ∧ os' = os) := by
  intro m os args htyped hlen hpre
  cases args with
  | nil => simp [pslTU_fn_suffix_merge_duplicates] at hlen
  | cons arg rest =>
    cases rest with
    | cons arg2 rest => simp [pslTU_fn_suffix_merge_duplicates] at hlen
    | nil =>
      have harg : arg = .null := by simpa using hpre
      subst arg
      dsimp only [pslTU_fn_suffix_merge_duplicates, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons,
        List.length_nil, List.take_succ_cons, List.take_zero, List.zip,
        List.zipWith, List.reverse, List.reverseAux, List.map]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      vc_unfold
      all_goals simp [sizeofTy, alignofTy, ValScalarTyped] <;> decide

end Libpsl.Proof.Loader
