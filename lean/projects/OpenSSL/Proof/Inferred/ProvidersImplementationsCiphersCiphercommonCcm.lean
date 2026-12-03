import OpenSSL.Code.providers.implementations.ciphers.«ciphercommon_ccm.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/ciphercommon_ccm.c`: bodies proved under an inferred footprint

`ccm_get_ivlen`, `ossl_ccm_gettable_ctx_params`, `ossl_ccm_initctx`,
`ossl_ccm_settable_ctx_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCiphercommonCcm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ccm_get_ivlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ccm_get_ivlen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ccm_get_ivlen.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ccm_get_ivlen.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ccm_get_ivlen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ccm_get_ivlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "l" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ccm_get_ivlen" OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ccm_get_ivlen (ccm_get_ivlen_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ccm_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_ccm_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_gettable_ctx_params.retTy rv⌝

theorem ossl_ccm_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "ossl_ccm_gettable_ctx_params" ++ prog.globalEnv).lookup "ossl_cipher_ccm_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 8)))) :
    PCMBodyValid prog cfg ext n "ossl_ccm_gettable_ctx_params" OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_gettable_ctx_params (ossl_ccm_gettable_ctx_params_inferred_spec prog.tags b2) := by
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

/-- `ossl_ccm_initctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ccm_initctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_initctx.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_initctx.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.ptr (.const_ (.typedef "PROV_CCM_HW" (.structTy "prov_ccm_hw_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_initctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.ptr (.const_ (.typedef "PROV_CCM_HW" (.structTy "prov_ccm_hw_st"))))

theorem ossl_ccm_initctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "keylen" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "key_set" = some (0, (.bitField (.int .u32) 1 1)))
    (hfl2 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "iv_set" = some (0, (.bitField (.int .u32) 1 2)))
    (hfl3 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "tag_set" = some (0, (.bitField (.int .u32) 1 3)))
    (hfl4 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "len_set" = some (0, (.bitField (.int .u32) 1 4)))
    (hfl5 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "l" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "m" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl7 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "tls_aad_len" = some (32, (.typedef "size_t" (.int .u64))))
    (hfl8 : fieldLayout? prog.tags (.structTy "prov_ccm_st") "hw" = some (144, (.ptr (.const_ (.typedef "PROV_CCM_HW" (.structTy "prov_ccm_hw_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_ccm_initctx" OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_initctx (ossl_ccm_initctx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ccm_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_ccm_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_settable_ctx_params.retTy rv⌝

theorem ossl_ccm_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "ossl_ccm_settable_ctx_params" ++ prog.globalEnv).lookup "ossl_cipher_ccm_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 5)))) :
    PCMBodyValid prog cfg ext n "ossl_ccm_settable_ctx_params" OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm.sourceTU_fn_ossl_ccm_settable_ctx_params (ossl_ccm_settable_ctx_params_inferred_spec prog.tags b2) := by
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

end OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCiphercommonCcm
