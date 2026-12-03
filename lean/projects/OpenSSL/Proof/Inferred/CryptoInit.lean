import OpenSSL.Code.crypto.«init.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/init.c`: bodies proved under an inferred footprint

`OPENSSL_cleanup`, `ossl_init_no_add_all_ciphers`, `ossl_init_no_add_all_digests`,
`ossl_init_no_load_crypto_strings`, `ossl_init_no_load_ssl_strings`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_cleanup_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_OPENSSL_cleanup.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_OPENSSL_cleanup.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_OPENSSL_cleanup.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem OPENSSL_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OPENSSL_cleanup" ++ prog.globalEnv).lookup "do_global_cleanup" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OPENSSL_cleanup" OpenSSL.Crypto.Init.sourceTU_fn_OPENSSL_cleanup (OPENSSL_cleanup_inferred_spec prog.tags b0) := by
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_add_all_ciphers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_init_no_add_all_ciphers_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers.retTy rv⌝

theorem ossl_init_no_add_all_ciphers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_init_no_add_all_ciphers" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers (ossl_init_no_add_all_ciphers_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_add_all_digests`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_init_no_add_all_digests_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests.retTy rv⌝

theorem ossl_init_no_add_all_digests_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_init_no_add_all_digests" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests (ossl_init_no_add_all_digests_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_load_crypto_strings`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_init_no_load_crypto_strings_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings.retTy rv⌝

theorem ossl_init_no_load_crypto_strings_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_init_no_load_crypto_strings" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings (ossl_init_no_load_crypto_strings_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_load_ssl_strings`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_init_no_load_ssl_strings_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings.retTy rv⌝

theorem ossl_init_no_load_ssl_strings_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_init_no_load_ssl_strings" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings (ossl_init_no_load_ssl_strings_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoInit
