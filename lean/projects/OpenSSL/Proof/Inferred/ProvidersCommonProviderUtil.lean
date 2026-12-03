import OpenSSL.Code.providers.common.«provider_util.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/common/provider_util.c`: bodies proved under an inferred footprint

`ossl_prov_cipher_cipher`, `ossl_prov_digest_md`, `set_propq`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersCommonProviderUtil

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_cipher_cipher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_cipher_cipher.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_cipher_cipher.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_cipher_cipher.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) g.2.2.2

theorem ossl_prov_cipher_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("cipher", (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))), ("alloc_cipher", (.ptr (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))]) "cipher" = some (0, (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_cipher" OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_cipher_cipher (ossl_prov_cipher_cipher_inferred_spec prog.tags) := by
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

/-- `ossl_prov_digest_md`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_digest_md_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_digest_md.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_digest_md.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_digest_md.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2

theorem ossl_prov_digest_md_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("md", (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))), ("alloc_md", (.ptr (.typedef "EVP_MD" (.structTy "evp_md_st"))))]) "md" = some (0, (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_digest_md" OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_ossl_prov_digest_md (ossl_prov_digest_md_inferred_spec prog.tags) := by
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

/-- `set_propq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def set_propq_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_set_propq.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_set_propq.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .i8)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_set_propq.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .i8)))

theorem set_propq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_param_st") "data_type" = some (8, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_param_st") "data" = some (16, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "set_propq" OpenSSL.ProvidersCommon.ProviderUtil.sourceTU_fn_set_propq (set_propq_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersCommonProviderUtil
