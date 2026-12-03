import Krb5.Code.src.lib.crypto.krb.«enc_rc4.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/crypto/krb/enc_rc4.c`: bodies proved under an inferred footprint

`krb5int_arcfour_translate_usage`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibCryptoKrbEncRc4

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_arcfour_translate_usage`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_arcfour_translate_usage_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.EncRc4.sourceTU_fn_krb5int_arcfour_translate_usage.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.EncRc4.sourceTU_fn_krb5int_arcfour_translate_usage.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.EncRc4.sourceTU_fn_krb5int_arcfour_translate_usage.retTy rv⌝

theorem krb5int_arcfour_translate_usage_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5int_arcfour_translate_usage" Krb5.LibCryptoKrb.EncRc4.sourceTU_fn_krb5int_arcfour_translate_usage (krb5int_arcfour_translate_usage_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred.LibCryptoKrbEncRc4
