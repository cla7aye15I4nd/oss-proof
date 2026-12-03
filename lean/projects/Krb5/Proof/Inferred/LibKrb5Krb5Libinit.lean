import Krb5.Code.src.lib.krb5.«krb5_libinit.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb5_libinit.c`: bodies proved under an inferred footprint

`krb5int_cleanup_library`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5Krb5Libinit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_cleanup_library`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_cleanup_library_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5.Krb5Libinit.sourceTU_fn_krb5int_cleanup_library.params.map (·.ty)
  retTy := Krb5.LibKrb5.Krb5Libinit.sourceTU_fn_krb5int_cleanup_library.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5.Krb5Libinit.sourceTU_fn_krb5int_cleanup_library.retTy rv⌝

theorem krb5int_cleanup_library_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5int_cleanup_library" Krb5.LibKrb5.Krb5Libinit.sourceTU_fn_krb5int_cleanup_library (krb5int_cleanup_library_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5Krb5Libinit
