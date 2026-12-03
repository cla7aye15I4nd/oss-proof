import Krb5.Code.src.lib.kadm5.«logger.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/kadm5/logger.c`: bodies proved under an inferred footprint

`krb5_klog_set_context`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKadm5Logger

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_klog_set_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_klog_set_context_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibKadm5.Logger.sourceTU_fn_krb5_klog_set_context.params.map (·.ty)
  retTy := Krb5.LibKadm5.Logger.sourceTU_fn_krb5_klog_set_context.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5.Logger.sourceTU_fn_krb5_klog_set_context.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))

theorem krb5_klog_set_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "krb5_klog_set_context" ++ prog.globalEnv).lookup "err_context" = some (b1, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))) :
    PCMBodyValid prog cfg ext n "krb5_klog_set_context" Krb5.LibKadm5.Logger.sourceTU_fn_krb5_klog_set_context (krb5_klog_set_context_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKadm5Logger
