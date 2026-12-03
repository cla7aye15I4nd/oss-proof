import OpenSSL.Code.crypto.bio.«bio_lib.c»
import OpenSSL.Proof.Inferred.CryptoAsn1AD2iFp
import OpenSSL.Proof.Inferred.CryptoBioBioLib
import OpenSSL.Proof.Inferred.CryptoBioBssSock
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bio_lib.c`: bodies that call functions

`BIO_err_is_non_fatal`.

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

namespace OpenSSL.Proof.Inferred2.CryptoBioBioLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_err_is_non_fatal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BIO_sock_non_fatal_error`, `ERR_GET_REASON`, `ERR_GET_LIB`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_err_is_non_fatal_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_err_is_non_fatal.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_err_is_non_fatal.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_err_is_non_fatal.retTy rv⌝

theorem BIO_err_is_non_fatal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BIO_err_is_non_fatal" ++ prog.globalEnv).lookup "BIO_sock_non_fatal_error" = none)
    (hce0 : enumConst? prog.tags "BIO_sock_non_fatal_error" = none)
    (hcp0 : prog.fnProtos "BIO_sock_non_fatal_error" = some ((OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_sock_non_fatal_error_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_sock_non_fatal_error_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_sock_non_fatal_error_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIO_sock_non_fatal_error" (OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_sock_non_fatal_error_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "BIO_err_is_non_fatal" ++ prog.globalEnv).lookup "ERR_GET_REASON" = none)
    (hce1 : enumConst? prog.tags "ERR_GET_REASON" = none)
    (hcp1 : prog.fnProtos "ERR_GET_REASON" = some ((OpenSSL.Proof.Inferred.CryptoAsn1AD2iFp.ERR_GET_REASON_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoAsn1AD2iFp.ERR_GET_REASON_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoAsn1AD2iFp.ERR_GET_REASON_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ERR_GET_REASON" (OpenSSL.Proof.Inferred.CryptoAsn1AD2iFp.ERR_GET_REASON_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "BIO_err_is_non_fatal" ++ prog.globalEnv).lookup "ERR_GET_LIB" = none)
    (hce2 : enumConst? prog.tags "ERR_GET_LIB" = none)
    (hcp2 : prog.fnProtos "ERR_GET_LIB" = some ((OpenSSL.Proof.Inferred.CryptoBioBioLib.ERR_GET_LIB_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoBioBioLib.ERR_GET_LIB_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoBioBioLib.ERR_GET_LIB_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ERR_GET_LIB" (OpenSSL.Proof.Inferred.CryptoBioBioLib.ERR_GET_LIB_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "BIO_err_is_non_fatal" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_err_is_non_fatal (BIO_err_is_non_fatal_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoBioBioLib
