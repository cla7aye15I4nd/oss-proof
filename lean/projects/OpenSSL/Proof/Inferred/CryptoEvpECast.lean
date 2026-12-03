import OpenSSL.Code.crypto.evp.«e_cast.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/e_cast.c`: bodies proved under an inferred footprint

`EVP_cast5_cbc`, `EVP_cast5_cfb64`, `EVP_cast5_ecb`, `EVP_cast5_ofb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpECast

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_cast5_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_cast5_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cbc.retTy rv⌝

theorem EVP_cast5_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_cast5_cbc" ++ prog.globalEnv).lookup "cast5_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_cast5_cbc" OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cbc (EVP_cast5_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_cast5_cfb64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_cast5_cfb64_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cfb64.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cfb64.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cfb64.retTy rv⌝

theorem EVP_cast5_cfb64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_cast5_cfb64" ++ prog.globalEnv).lookup "cast5_cfb64" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_cast5_cfb64" OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_cfb64 (EVP_cast5_cfb64_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_cast5_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_cast5_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ecb.retTy rv⌝

theorem EVP_cast5_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_cast5_ecb" ++ prog.globalEnv).lookup "cast5_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_cast5_ecb" OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ecb (EVP_cast5_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_cast5_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_cast5_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ofb.retTy rv⌝

theorem EVP_cast5_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_cast5_ofb" ++ prog.globalEnv).lookup "cast5_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_cast5_ofb" OpenSSL.CryptoEvp.ECast.sourceTU_fn_EVP_cast5_ofb (EVP_cast5_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpECast
