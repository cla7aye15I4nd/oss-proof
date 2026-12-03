import OpenSSL.Code.crypto.evp.«legacy_mdc2.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/legacy_mdc2.c`: bodies proved under an inferred footprint

`EVP_mdc2`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpLegacyMdc2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_mdc2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_mdc2_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacyMdc2.sourceTU_fn_EVP_mdc2.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacyMdc2.sourceTU_fn_EVP_mdc2.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacyMdc2.sourceTU_fn_EVP_mdc2.retTy rv⌝

theorem EVP_mdc2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_mdc2" ++ prog.globalEnv).lookup "mdc2_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_mdc2" OpenSSL.CryptoEvp.LegacyMdc2.sourceTU_fn_EVP_mdc2 (EVP_mdc2_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpLegacyMdc2
