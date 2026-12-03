import OpenSSL.Code.providers.implementations.ciphers.«cipher_aria_gcm_hw.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/cipher_aria_gcm_hw.c`: bodies proved under an inferred footprint

`ossl_prov_aria_hw_gcm`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherAriaGcmHw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_aria_hw_gcm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_aria_hw_gcm_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherAriaGcmHw.sourceTU_fn_ossl_prov_aria_hw_gcm.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherAriaGcmHw.sourceTU_fn_ossl_prov_aria_hw_gcm.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherAriaGcmHw.sourceTU_fn_ossl_prov_aria_hw_gcm.retTy rv⌝

theorem ossl_prov_aria_hw_gcm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_aria_hw_gcm" ++ prog.globalEnv).lookup "aria_gcm" = some (b1, (.const_ (.typedef "PROV_GCM_HW" (.structTy "prov_gcm_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_aria_hw_gcm" OpenSSL.ProvidersImplementationsCiphers.CipherAriaGcmHw.sourceTU_fn_ossl_prov_aria_hw_gcm (ossl_prov_aria_hw_gcm_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherAriaGcmHw
