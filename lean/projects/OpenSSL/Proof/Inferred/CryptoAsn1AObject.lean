import OpenSSL.Code.crypto.asn1.«a_object.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/a_object.c`: bodies proved under an inferred footprint

`ASN1_OBJECT_new`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1AObject

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_OBJECT_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_OBJECT_new_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AObject.sourceTU_fn_ASN1_OBJECT_new.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AObject.sourceTU_fn_ASN1_OBJECT_new.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AObject.sourceTU_fn_ASN1_OBJECT_new.retTy rv⌝

theorem ASN1_OBJECT_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ASN1_OBJECT_new" OpenSSL.CryptoAsn1.AObject.sourceTU_fn_ASN1_OBJECT_new (ASN1_OBJECT_new_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1AObject
