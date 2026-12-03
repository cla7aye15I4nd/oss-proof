import OpenSSL.Code.crypto.asn1.«a_mbstr.c»
import OpenSSL.Proof.Inferred.CryptoAsn1AMbstr
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/a_mbstr.c`: bodies that call functions

`is_unicode_valid`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoAsn1AMbstr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_unicode_valid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `is_unicode_surrogate`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_unicode_valid_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_valid.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_valid.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_valid.retTy rv⌝

theorem is_unicode_valid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "is_unicode_valid" ++ prog.globalEnv).lookup "is_unicode_surrogate" = none)
    (hce0 : enumConst? prog.tags "is_unicode_surrogate" = none)
    (hcp0 : prog.fnProtos "is_unicode_surrogate" = some ((OpenSSL.Proof.Inferred.CryptoAsn1AMbstr.is_unicode_surrogate_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoAsn1AMbstr.is_unicode_surrogate_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoAsn1AMbstr.is_unicode_surrogate_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "is_unicode_surrogate" (OpenSSL.Proof.Inferred.CryptoAsn1AMbstr.is_unicode_surrogate_inferred_spec prog.tags))
    (hen0 : enumConst? prog.tags "UNICODE_MAX" = some 1114111)
    (hgl0 : (prog.fnStatics "is_unicode_valid" ++ prog.globalEnv).lookup "UNICODE_MAX" = none) :
    PCMBodyValid prog cfg ext n "is_unicode_valid" OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_valid (is_unicode_valid_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoAsn1AMbstr
