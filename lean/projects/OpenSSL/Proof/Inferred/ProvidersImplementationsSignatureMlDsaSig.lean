import OpenSSL.Code.providers.implementations.signature.«ml_dsa_sig.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/signature/ml_dsa_sig.c`: bodies proved under an inferred footprint

`ml_dsa_gettable_ctx_params`, `ml_dsa_settable_ctx_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsSignatureMlDsaSig

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ml_dsa_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ml_dsa_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_gettable_ctx_params.retTy rv⌝

theorem ml_dsa_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "ml_dsa_gettable_ctx_params" ++ prog.globalEnv).lookup "ml_dsa_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "ml_dsa_gettable_ctx_params" OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_gettable_ctx_params (ml_dsa_gettable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ml_dsa_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ml_dsa_settable_ctx_params_inferred_spec (tags : TypeEnv) (_b2 : BlockId) (_b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 604 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 604) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_settable_ctx_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 604) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ml_dsa_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("key", (.ptr (.typedef "ML_DSA_KEY" (.structTy "ml_dsa_key_st")))), ("libctx", (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))), ("context_string", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 255))), ("context_string_len", (.typedef "size_t" (.int .u64))), ("test_entropy", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32))), ("test_entropy_len", (.typedef "size_t" (.int .u64))), ("msg_encode", (.int .i32)), ("deterministic", (.int .i32)), ("evp_type", (.int .i32)), ("aid_buf", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 256))), ("aid_len", (.typedef "size_t" (.int .u64))), ("mu", (.int .i32)), ("operation", (.int .i32)), ("md_ctx", (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))), ("sig", (.ptr (.int .u8))), ("siglen", (.typedef "size_t" (.int .u64)))]) "operation" = some (604, (.int .i32)))
    (hgv2 : (prog.fnStatics "ml_dsa_settable_ctx_params" ++ prog.globalEnv).lookup "ml_dsa_verifymsg_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 7))))
    (hgv3 : (prog.fnStatics "ml_dsa_settable_ctx_params" ++ prog.globalEnv).lookup "ml_dsa_set_ctx_params_list" = some (b3, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 6)))) :
    PCMBodyValid prog cfg ext n "ml_dsa_settable_ctx_params" OpenSSL.ProvidersImplementationsSignature.MlDsaSig.sourceTU_fn_ml_dsa_settable_ctx_params (ml_dsa_settable_ctx_params_inferred_spec prog.tags b2 b3) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsSignatureMlDsaSig
