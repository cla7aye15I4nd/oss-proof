import OpenSSL.Code.crypto.evp.«e_aes_cbc_hmac_sha1.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/e_aes_cbc_hmac_sha1.c`: bodies proved under an inferred footprint

`EVP_aes_128_cbc_hmac_sha1`, `EVP_aes_256_cbc_hmac_sha1`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEAesCbcHmacSha1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_aes_128_cbc_hmac_sha1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_aes_128_cbc_hmac_sha1_inferred_spec (tags : TypeEnv) (b0 : BlockId) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_128_cbc_hmac_sha1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_128_cbc_hmac_sha1.retTy
  ghost := Frac × BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 4 g.1 (.int .u32) (.int .u32 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_128_cbc_hmac_sha1.retTy rv⌝ ∗
    PointsTo tags b0 4 g.1 (.int .u32) (.int .u32 g.2)

theorem EVP_aes_128_cbc_hmac_sha1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_aes_128_cbc_hmac_sha1" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b0, (.array (.int .u32) none)))
    (hgv1 : (prog.fnStatics "EVP_aes_128_cbc_hmac_sha1" ++ prog.globalEnv).lookup "aesni_128_cbc_hmac_sha1_cipher" = some (b1, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_aes_128_cbc_hmac_sha1" OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_128_cbc_hmac_sha1 (EVP_aes_128_cbc_hmac_sha1_inferred_spec prog.tags b0 b1) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_aes_256_cbc_hmac_sha1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_aes_256_cbc_hmac_sha1_inferred_spec (tags : TypeEnv) (b0 : BlockId) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_256_cbc_hmac_sha1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_256_cbc_hmac_sha1.retTy
  ghost := Frac × BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 4 g.1 (.int .u32) (.int .u32 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_256_cbc_hmac_sha1.retTy rv⌝ ∗
    PointsTo tags b0 4 g.1 (.int .u32) (.int .u32 g.2)

theorem EVP_aes_256_cbc_hmac_sha1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_aes_256_cbc_hmac_sha1" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b0, (.array (.int .u32) none)))
    (hgv1 : (prog.fnStatics "EVP_aes_256_cbc_hmac_sha1" ++ prog.globalEnv).lookup "aesni_256_cbc_hmac_sha1_cipher" = some (b1, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_aes_256_cbc_hmac_sha1" OpenSSL.CryptoEvp.EAesCbcHmacSha1.sourceTU_fn_EVP_aes_256_cbc_hmac_sha1 (EVP_aes_256_cbc_hmac_sha1_inferred_spec prog.tags b0 b1) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEAesCbcHmacSha1
