import OpenSSL.Code.crypto.«init.c»
import OpenSSL.Proof.Inferred.CryptoInit
import SepLogic.PCM.AutoSegment

/-!
# `crypto/init.c`: bodies that call functions

`ossl_init_no_add_all_ciphers_ossl_`, `ossl_init_no_add_all_digests_ossl_`,
`ossl_init_no_load_crypto_strings_ossl_`, `ossl_init_no_load_ssl_strings_ossl_`.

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

namespace OpenSSL.Proof.Inferred2.CryptoInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_add_all_ciphers_ossl_`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_init_no_add_all_ciphers`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_init_no_add_all_ciphers_ossl__inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers_ossl_.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers_ossl_.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers_ossl_.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem ossl_init_no_add_all_ciphers_ossl__inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hcl0 : (prog.fnStatics "ossl_init_no_add_all_ciphers_ossl_" ++ prog.globalEnv).lookup "ossl_init_no_add_all_ciphers" = none)
    (hce0 : enumConst? prog.tags "ossl_init_no_add_all_ciphers" = none)
    (hcp0 : prog.fnProtos "ossl_init_no_add_all_ciphers" = some ((OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_ciphers_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_ciphers_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_ciphers_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_init_no_add_all_ciphers" (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_ciphers_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "ossl_init_no_add_all_ciphers_ossl_" ++ prog.globalEnv).lookup "ossl_init_add_all_ciphers_ossl_ret_" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_init_no_add_all_ciphers_ossl_" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_ciphers_ossl_ (ossl_init_no_add_all_ciphers_ossl__inferred_spec prog.tags b0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_add_all_digests_ossl_`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_init_no_add_all_digests`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_init_no_add_all_digests_ossl__inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests_ossl_.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests_ossl_.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests_ossl_.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem ossl_init_no_add_all_digests_ossl__inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hcl0 : (prog.fnStatics "ossl_init_no_add_all_digests_ossl_" ++ prog.globalEnv).lookup "ossl_init_no_add_all_digests" = none)
    (hce0 : enumConst? prog.tags "ossl_init_no_add_all_digests" = none)
    (hcp0 : prog.fnProtos "ossl_init_no_add_all_digests" = some ((OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_digests_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_digests_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_digests_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_init_no_add_all_digests" (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_add_all_digests_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "ossl_init_no_add_all_digests_ossl_" ++ prog.globalEnv).lookup "ossl_init_add_all_digests_ossl_ret_" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_init_no_add_all_digests_ossl_" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_add_all_digests_ossl_ (ossl_init_no_add_all_digests_ossl__inferred_spec prog.tags b0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_load_crypto_strings_ossl_`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_init_no_load_crypto_strings`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_init_no_load_crypto_strings_ossl__inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings_ossl_.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings_ossl_.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings_ossl_.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem ossl_init_no_load_crypto_strings_ossl__inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hcl0 : (prog.fnStatics "ossl_init_no_load_crypto_strings_ossl_" ++ prog.globalEnv).lookup "ossl_init_no_load_crypto_strings" = none)
    (hce0 : enumConst? prog.tags "ossl_init_no_load_crypto_strings" = none)
    (hcp0 : prog.fnProtos "ossl_init_no_load_crypto_strings" = some ((OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_crypto_strings_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_crypto_strings_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_crypto_strings_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_init_no_load_crypto_strings" (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_crypto_strings_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "ossl_init_no_load_crypto_strings_ossl_" ++ prog.globalEnv).lookup "ossl_init_load_crypto_strings_ossl_ret_" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_init_no_load_crypto_strings_ossl_" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_crypto_strings_ossl_ (ossl_init_no_load_crypto_strings_ossl__inferred_spec prog.tags b0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_init_no_load_ssl_strings_ossl_`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_init_no_load_ssl_strings`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_init_no_load_ssl_strings_ossl__inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings_ossl_.params.map (·.ty)
  retTy := OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings_ossl_.retTy
  pre := fun _ args =>
    ⌜args = []⌝ ∗
    PointsToAny tags b0 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings_ossl_.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.int .i32)

theorem ossl_init_no_load_ssl_strings_ossl__inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hcl0 : (prog.fnStatics "ossl_init_no_load_ssl_strings_ossl_" ++ prog.globalEnv).lookup "ossl_init_no_load_ssl_strings" = none)
    (hce0 : enumConst? prog.tags "ossl_init_no_load_ssl_strings" = none)
    (hcp0 : prog.fnProtos "ossl_init_no_load_ssl_strings" = some ((OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_ssl_strings_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_ssl_strings_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_ssl_strings_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_init_no_load_ssl_strings" (OpenSSL.Proof.Inferred.CryptoInit.ossl_init_no_load_ssl_strings_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "ossl_init_no_load_ssl_strings_ossl_" ++ prog.globalEnv).lookup "ossl_init_load_ssl_strings_ossl_ret_" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_init_no_load_ssl_strings_ossl_" OpenSSL.Crypto.Init.sourceTU_fn_ossl_init_no_load_ssl_strings_ossl_ (ossl_init_no_load_ssl_strings_ossl__inferred_spec prog.tags b0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoInit
