import OpenSSL.Code.crypto.evp.«legacy_md5_sha1.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/legacy_md5_sha1.c`: bodies proved under an inferred footprint

`EVP_md5_sha1`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpLegacyMd5Sha1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_md5_sha1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_md5_sha1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacyMd5Sha1.sourceTU_fn_EVP_md5_sha1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacyMd5Sha1.sourceTU_fn_EVP_md5_sha1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacyMd5Sha1.sourceTU_fn_EVP_md5_sha1.retTy rv⌝

theorem EVP_md5_sha1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_md5_sha1" ++ prog.globalEnv).lookup "md5_sha1_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_md5_sha1" OpenSSL.CryptoEvp.LegacyMd5Sha1.sourceTU_fn_EVP_md5_sha1 (EVP_md5_sha1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpLegacyMd5Sha1
