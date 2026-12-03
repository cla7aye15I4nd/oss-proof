import OpenSSL.Code.crypto.x509.«x509_vfy.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_vfy.c`: bodies proved under an inferred footprint

`X509_STORE_CTX_get0_cert`, `X509_STORE_CTX_get0_chain`, `X509_STORE_CTX_get0_current_crl`,
`X509_STORE_CTX_get0_current_issuer`, `X509_STORE_CTX_get0_param`,
`X509_STORE_CTX_get0_parent_ctx`, `X509_STORE_CTX_get0_policy_tree`, `X509_STORE_CTX_get0_rpk`,
`X509_STORE_CTX_get0_untrusted`, `X509_STORE_CTX_get_cert_crl`, `X509_STORE_CTX_get_check_crl`,
`X509_STORE_CTX_get_check_issued`, `X509_STORE_CTX_get_check_policy`,
`X509_STORE_CTX_get_check_revocation`, `X509_STORE_CTX_get_cleanup`,
`X509_STORE_CTX_get_current_cert`, `X509_STORE_CTX_get_error`, `X509_STORE_CTX_get_error_depth`,
`X509_STORE_CTX_get_explicit_policy`, `X509_STORE_CTX_get_get_crl`,
`X509_STORE_CTX_get_get_issuer`, `X509_STORE_CTX_get_lookup_certs`,
`X509_STORE_CTX_get_lookup_crls`, `X509_STORE_CTX_get_num_untrusted`,
`X509_STORE_CTX_get_verify`, `X509_STORE_CTX_get_verify_cb`, `X509_STORE_CTX_set0_crls`,
`X509_STORE_CTX_set0_dane`, `X509_STORE_CTX_set0_rpk`, `X509_STORE_CTX_set0_untrusted`,
`X509_STORE_CTX_set_cert`, `X509_STORE_CTX_set_current_cert`,
`X509_STORE_CTX_set_current_reasons`, `X509_STORE_CTX_set_error`,
`X509_STORE_CTX_set_error_depth`, `X509_STORE_CTX_set_get_crl`, `X509_STORE_CTX_set_ocsp_resp`,
`X509_STORE_CTX_set_verify`, `X509_STORE_CTX_set_verify_cb`, `null_callback`,
`ossl_check_X509_NAME_compfunc_type`, `ossl_check_X509_NAME_freefunc_type`,
`ossl_check_X509_NAME_sk_type`, `ossl_check_X509_NAME_type`, `ossl_check_const_X509_NAME_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Vfy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_STORE_CTX_get0_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_cert.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_cert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "cert" = some (8, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_cert" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_cert (X509_STORE_CTX_get0_cert_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_chain`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_chain_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_chain.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_chain.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.structTy "stack_st_X509")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_chain.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.structTy "stack_st_X509")) g.2.2.2

theorem X509_STORE_CTX_get0_chain_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "chain" = some (160, (.ptr (.structTy "stack_st_X509")))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_chain" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_chain (X509_STORE_CTX_get0_chain_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_current_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_current_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 208 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.1 (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.1 (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_current_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "current_crl" = some (208, (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_current_crl" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_crl (X509_STORE_CTX_get0_current_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_current_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_current_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_issuer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 200 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_current_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "current_issuer" = some (200, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_current_issuer" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_current_issuer (X509_STORE_CTX_get0_current_issuer_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_param`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_param_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_param.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_param.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_param.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_param_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "param" = some (40, (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_param" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_param (X509_STORE_CTX_get0_param_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_parent_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_parent_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_parent_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_parent_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_parent_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_parent_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "parent" = some (224, (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_parent_ctx" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_parent_ctx (X509_STORE_CTX_get0_parent_ctx_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_policy_tree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_policy_tree_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_policy_tree.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_policy_tree.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.typedef "X509_POLICY_TREE" (.structTy "X509_POLICY_TREE_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_policy_tree.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.typedef "X509_POLICY_TREE" (.structTy "X509_POLICY_TREE_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_policy_tree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "tree" = some (168, (.ptr (.typedef "X509_POLICY_TREE" (.structTy "X509_POLICY_TREE_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_policy_tree" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_policy_tree (X509_STORE_CTX_get0_policy_tree_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_rpk`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_rpk_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_rpk.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_rpk.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 264 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 264) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_rpk.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 264) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_rpk_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "rpk" = some (264, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_rpk" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_rpk (X509_STORE_CTX_get0_rpk_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_untrusted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_untrusted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_untrusted.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_untrusted.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_X509")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_untrusted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_X509")) g.2.2.2

theorem X509_STORE_CTX_get0_untrusted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "untrusted" = some (16, (.ptr (.structTy "stack_st_X509")))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_untrusted" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get0_untrusted (X509_STORE_CTX_get0_untrusted_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_cert_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_cert_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cert_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cert_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cert_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_cert_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "cert_crl" = some (112, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_cert_crl" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cert_crl (X509_STORE_CTX_get_cert_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_check_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_check_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_check_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "check_crl" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_check_crl" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_crl (X509_STORE_CTX_get_check_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_check_issued`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_check_issued_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_issued.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_issued.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_issued.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2

theorem X509_STORE_CTX_get_check_issued_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "check_issued" = some (80, (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_check_issued" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_issued (X509_STORE_CTX_get_check_issued_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_check_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_check_policy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_policy.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_policy.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_policy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_check_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "check_policy" = some (120, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_check_policy" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_policy (X509_STORE_CTX_get_check_policy_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_check_revocation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_check_revocation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_revocation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_revocation.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_revocation.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_check_revocation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "check_revocation" = some (88, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_check_revocation" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_check_revocation (X509_STORE_CTX_get_check_revocation_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_cleanup_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cleanup.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cleanup.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "cleanup" = some (144, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_cleanup" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_cleanup (X509_STORE_CTX_get_cleanup_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_current_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_current_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_current_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_current_cert.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_current_cert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem X509_STORE_CTX_get_current_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "current_cert" = some (192, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_current_cert" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_current_cert (X509_STORE_CTX_get_current_cert_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_STORE_CTX_get_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "error" = some (184, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_error" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error (X509_STORE_CTX_get_error_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_error_depth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_error_depth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error_depth.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error_depth.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 180 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 180) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error_depth.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 180) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_STORE_CTX_get_error_depth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "error_depth" = some (180, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_error_depth" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_error_depth (X509_STORE_CTX_get_error_depth_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_explicit_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_explicit_policy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_explicit_policy.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_explicit_policy.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_explicit_policy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_STORE_CTX_get_explicit_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "explicit_policy" = some (176, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_explicit_policy" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_explicit_policy (X509_STORE_CTX_get_explicit_policy_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_get_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_get_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_get_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "get_crl" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_get_crl" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_crl (X509_STORE_CTX_get_get_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_get_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_get_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_issuer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2

theorem X509_STORE_CTX_get_get_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "get_issuer" = some (72, (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_get_issuer" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_get_issuer (X509_STORE_CTX_get_get_issuer_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_lookup_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_lookup_certs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_certs.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_certs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_certs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2

theorem X509_STORE_CTX_get_lookup_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "lookup_certs" = some (128, (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_lookup_certs" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_certs (X509_STORE_CTX_get_lookup_certs_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_lookup_crls`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_lookup_crls_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_crls.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_crls.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_crls.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2

theorem X509_STORE_CTX_get_lookup_crls_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "lookup_crls" = some (136, (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_lookup_crls" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_lookup_crls (X509_STORE_CTX_get_lookup_crls_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_num_untrusted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_num_untrusted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_num_untrusted.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_num_untrusted.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 156 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 156) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_num_untrusted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 156) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_STORE_CTX_get_num_untrusted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "num_untrusted" = some (156, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_num_untrusted" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_num_untrusted (X509_STORE_CTX_get_num_untrusted_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "verify" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_verify" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify (X509_STORE_CTX_get_verify_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get_verify_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get_verify_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_CTX_get_verify_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "verify_cb" = some (64, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get_verify_cb" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_get_verify_cb (X509_STORE_CTX_get_verify_cb_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set0_crls`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set0_crls_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_crls.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_crls.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.structTy "stack_st_X509_CRL"))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_crls.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.structTy "stack_st_X509_CRL"))

theorem X509_STORE_CTX_set0_crls_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "crls" = some (24, (.ptr (.structTy "stack_st_X509_CRL")))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set0_crls" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_crls (X509_STORE_CTX_set0_crls_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set0_dane`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set0_dane_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_dane.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_dane.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 248 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.ptr (.typedef "SSL_DANE" (.structTy "ssl_dane_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_dane.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.ptr (.typedef "SSL_DANE" (.structTy "ssl_dane_st")))

theorem X509_STORE_CTX_set0_dane_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "dane" = some (248, (.ptr (.typedef "SSL_DANE" (.structTy "ssl_dane_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set0_dane" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_dane (X509_STORE_CTX_set0_dane_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set0_rpk`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set0_rpk_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_rpk.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_rpk.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 264 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 264) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_rpk.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 264) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))

theorem X509_STORE_CTX_set0_rpk_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "rpk" = some (264, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set0_rpk" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_rpk (X509_STORE_CTX_set0_rpk_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set0_untrusted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set0_untrusted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_untrusted.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_untrusted.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "stack_st_X509"))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_untrusted.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "stack_st_X509"))

theorem X509_STORE_CTX_set0_untrusted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "untrusted" = some (16, (.ptr (.structTy "stack_st_X509")))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set0_untrusted" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set0_untrusted (X509_STORE_CTX_set0_untrusted_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_cert.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "X509" (.structTy "x509_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_cert.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "X509" (.structTy "x509_st")))

theorem X509_STORE_CTX_set_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "cert" = some (8, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_cert" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_cert (X509_STORE_CTX_set_cert_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set_current_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_current_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_cert.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.ptr (.typedef "X509" (.structTy "x509_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_cert.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.ptr (.typedef "X509" (.structTy "x509_st")))

theorem X509_STORE_CTX_set_current_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "current_cert" = some (192, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_current_cert" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_cert (X509_STORE_CTX_set_current_cert_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set_current_reasons`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_current_reasons_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_reasons.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_reasons.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 220 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 220) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_reasons.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 220) (.int .u32)

theorem X509_STORE_CTX_set_current_reasons_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "current_reasons" = some (220, (.int .u32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_current_reasons" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_current_reasons (X509_STORE_CTX_set_current_reasons_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_STORE_CTX_set_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.int .i32)

theorem X509_STORE_CTX_set_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "error" = some (184, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_error" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error (X509_STORE_CTX_set_error_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_STORE_CTX_set_error_depth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_error_depth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error_depth.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error_depth.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 180 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 180) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error_depth.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 180) (.int .i32)

theorem X509_STORE_CTX_set_error_depth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "error_depth" = some (180, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_error_depth" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_error_depth (X509_STORE_CTX_set_error_depth_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_STORE_CTX_set_get_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_get_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_get_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_get_crl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_get_crl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false)

theorem X509_STORE_CTX_set_get_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "get_crl" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_get_crl" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_get_crl (X509_STORE_CTX_set_get_crl_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_STORE_CTX_set_ocsp_resp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_ocsp_resp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_ocsp_resp.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_ocsp_resp.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.structTy "stack_st_OCSP_RESPONSE"))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_ocsp_resp.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.structTy "stack_st_OCSP_RESPONSE"))

theorem X509_STORE_CTX_set_ocsp_resp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "ocsp_resp" = some (32, (.ptr (.structTy "stack_st_OCSP_RESPONSE")))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_ocsp_resp" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_ocsp_resp (X509_STORE_CTX_set_ocsp_resp_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_set_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_CTX_set_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "verify" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_verify" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify (X509_STORE_CTX_set_verify_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_STORE_CTX_set_verify_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_set_verify_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_CTX_set_verify_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "verify_cb" = some (64, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_set_verify_cb" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_X509_STORE_CTX_set_verify_cb (X509_STORE_CTX_set_verify_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `null_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def null_callback_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_null_callback.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_null_callback.retTy
  ghost := BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_null_callback.retTy rv⌝

theorem null_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "null_callback" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_null_callback (null_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_NAME_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_compfunc_type.retTy rv⌝

theorem ossl_check_X509_NAME_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_compfunc_type" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_compfunc_type (ossl_check_X509_NAME_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_NAME_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_freefunc_type.retTy rv⌝

theorem ossl_check_X509_NAME_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_freefunc_type" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_freefunc_type (ossl_check_X509_NAME_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_sk_type.retTy rv⌝

theorem ossl_check_X509_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_sk_type" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_sk_type (ossl_check_X509_NAME_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_NAME_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_type.retTy rv⌝

theorem ossl_check_X509_NAME_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_type" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_X509_NAME_type (ossl_check_X509_NAME_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_X509_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_const_X509_NAME_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_const_X509_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_const_X509_NAME_sk_type.retTy rv⌝

theorem ossl_check_const_X509_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_NAME_sk_type" OpenSSL.CryptoX509.X509Vfy.sourceTU_fn_ossl_check_const_X509_NAME_sk_type (ossl_check_const_X509_NAME_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Vfy
