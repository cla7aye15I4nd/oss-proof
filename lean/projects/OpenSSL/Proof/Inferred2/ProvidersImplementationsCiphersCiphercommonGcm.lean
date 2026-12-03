import OpenSSL.Code.providers.implementations.ciphers.«ciphercommon_gcm.c»
import OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/ciphercommon_gcm.c`: bodies that call functions

`ossl_gcm_initctx`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsCiphersCiphercommonGcm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_gcm_initctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_ctx_get0_libctx`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_gcm_initctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CiphercommonGcm.sourceTU_fn_ossl_gcm_initctx.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CiphercommonGcm.sourceTU_fn_ossl_gcm_initctx.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × Val × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 240 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 84) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 232) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 240) (.ptr (.const_ (.typedef "PROV_GCM_HW" (.structTy "prov_gcm_hw_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CiphercommonGcm.sourceTU_fn_ossl_gcm_initctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 84) (.int .u8) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 232) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 240) (.ptr (.const_ (.typedef "PROV_GCM_HW" (.structTy "prov_gcm_hw_st"))))

theorem ossl_gcm_initctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_gcm_initctx" ++ prog.globalEnv).lookup "ossl_prov_ctx_get0_libctx" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_ctx_get0_libctx" = none)
    (hcp0 : prog.fnProtos "ossl_prov_ctx_get0_libctx" = some ((OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_ctx_get0_libctx" (OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx.ossl_prov_ctx_get0_libctx_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "pad" = some (84, (.bitField (.int .u32) 1 1)))
    (hfl1 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "mode" = some (0, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "taglen" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "tls_aad_len" = some (40, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "ivlen" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "keylen" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "hw" = some (240, (.ptr (.const_ (.typedef "PROV_GCM_HW" (.structTy "prov_gcm_hw_st"))))))
    (hfl7 : fieldLayout? prog.tags (.structTy "prov_gcm_ctx_st") "libctx" = some (232, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_gcm_initctx" OpenSSL.ProvidersImplementationsCiphers.CiphercommonGcm.sourceTU_fn_ossl_gcm_initctx (ossl_gcm_initctx_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v7, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsCiphersCiphercommonGcm
