import OpenSSL.Code.crypto.evp.«legacy_blake2.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/legacy_blake2.c`: bodies proved under an inferred footprint

`EVP_blake2b512`, `EVP_blake2s256`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpLegacyBlake2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_blake2b512`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_blake2b512_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2b512.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2b512.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2b512.retTy rv⌝

theorem EVP_blake2b512_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_blake2b512" ++ prog.globalEnv).lookup "blake2b_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_blake2b512" OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2b512 (EVP_blake2b512_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_blake2s256`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_blake2s256_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2s256.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2s256.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2s256.retTy rv⌝

theorem EVP_blake2s256_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_blake2s256" ++ prog.globalEnv).lookup "blake2s_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_blake2s256" OpenSSL.CryptoEvp.LegacyBlake2.sourceTU_fn_EVP_blake2s256 (EVP_blake2s256_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpLegacyBlake2
