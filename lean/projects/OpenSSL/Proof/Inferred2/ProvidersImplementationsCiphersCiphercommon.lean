import OpenSSL.Code.providers.implementations.ciphers.«ciphercommon.c»
import OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/ciphercommon.c`: bodies that call functions

`ossl_cipher_generic_initkey`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsCiphersCiphercommon

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_cipher_generic_initkey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_ctx_get0_libctx`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_cipher_generic_initkey_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.Ciphercommon.sourceTU_fn_ossl_cipher_generic_initkey.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.Ciphercommon.sourceTU_fn_ossl_cipher_generic_initkey.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 64 × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u64 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 184 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 108) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.ptr (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))) ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.Ciphercommon.sourceTU_fn_ossl_cipher_generic_initkey.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 108) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.ptr (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st")))) ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ossl_cipher_generic_initkey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_cipher_generic_initkey" ++ prog.globalEnv).lookup "ossl_prov_ctx_get0_libctx" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_ctx_get0_libctx" = none)
    (hcp0 : prog.fnProtos "ossl_prov_ctx_get0_libctx" = some ((OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_ctx_get0_libctx" (OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "inverse_cipher" = some (108, (.bitField (.int .u32) 1 6)))
    (hfl1 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "variable_keylength" = some (108, (.bitField (.int .u32) 1 5)))
    (hfl2 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "pad" = some (108, (.bitField (.int .u32) 1 0)))
    (hfl3 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "keylen" = some (72, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "ivlen" = some (80, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "hw" = some (168, (.ptr (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))))
    (hfl6 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "mode" = some (64, (.int .u32)))
    (hfl7 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "blocksize" = some (88, (.typedef "size_t" (.int .u64))))
    (hfl8 : fieldLayout? prog.tags (.structTy "prov_cipher_ctx_st") "libctx" = some (184, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_cipher_generic_initkey" OpenSSL.ProvidersImplementationsCiphers.Ciphercommon.sourceTU_fn_ossl_cipher_generic_initkey (ossl_cipher_generic_initkey_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4, _x5, b6, o6, b7, o7, q, v0, v6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha6
  subst _ha7
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsCiphersCiphercommon
