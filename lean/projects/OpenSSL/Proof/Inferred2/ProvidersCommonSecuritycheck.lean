import OpenSSL.Code.providers.common.«securitycheck.c»
import OpenSSL.Proof.Inferred.ProvidersCommonSecuritycheck
import SepLogic.PCM.AutoSegment

/-!
# `providers/common/securitycheck.c`: bodies that call functions

`ossl_mac_check_key_size`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersCommonSecuritycheck

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_mac_check_key_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_kdf_check_key_size`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_mac_check_key_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.Securitycheck.sourceTU_fn_ossl_mac_check_key_size.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.Securitycheck.sourceTU_fn_ossl_mac_check_key_size.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersCommon.Securitycheck.sourceTU_fn_ossl_mac_check_key_size.retTy rv⌝

theorem ossl_mac_check_key_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_mac_check_key_size" ++ prog.globalEnv).lookup "ossl_kdf_check_key_size" = none)
    (hce0 : enumConst? prog.tags "ossl_kdf_check_key_size" = none)
    (hcp0 : prog.fnProtos "ossl_kdf_check_key_size" = some ((OpenSSL.Proof.Inferred.ProvidersCommonSecuritycheck.ossl_kdf_check_key_size_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersCommonSecuritycheck.ossl_kdf_check_key_size_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersCommonSecuritycheck.ossl_kdf_check_key_size_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_kdf_check_key_size" (OpenSSL.Proof.Inferred.ProvidersCommonSecuritycheck.ossl_kdf_check_key_size_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_mac_check_key_size" OpenSSL.ProvidersCommon.Securitycheck.sourceTU_fn_ossl_mac_check_key_size (ossl_mac_check_key_size_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersCommonSecuritycheck
