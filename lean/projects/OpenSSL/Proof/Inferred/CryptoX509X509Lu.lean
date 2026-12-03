import OpenSSL.Code.crypto.x509.«x509_lu.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_lu.c`: bodies proved under an inferred footprint

`X509_LOOKUP_get_method_data`, `X509_LOOKUP_get_store`, `X509_LOOKUP_set_method_data`,
`X509_OBJECT_get0_X509`, `X509_OBJECT_get0_X509_CRL`, `X509_OBJECT_get_type`,
`X509_STORE_CTX_get0_store`, `X509_STORE_get0_param`, `X509_STORE_get_cert_crl`,
`X509_STORE_get_check_crl`, `X509_STORE_get_check_issued`, `X509_STORE_get_check_policy`,
`X509_STORE_get_check_revocation`, `X509_STORE_get_cleanup`, `X509_STORE_get_get_crl`,
`X509_STORE_get_get_issuer`, `X509_STORE_get_lookup_certs`, `X509_STORE_get_lookup_crls`,
`X509_STORE_get_verify`, `X509_STORE_get_verify_cb`, `X509_STORE_set_cert_crl`,
`X509_STORE_set_check_crl`, `X509_STORE_set_check_issued`, `X509_STORE_set_check_policy`,
`X509_STORE_set_check_revocation`, `X509_STORE_set_cleanup`, `X509_STORE_set_get_crl`,
`X509_STORE_set_get_issuer`, `X509_STORE_set_lookup_certs`, `X509_STORE_set_lookup_crls`,
`X509_STORE_set_verify`, `X509_STORE_set_verify_cb`, `ossl_check_X509_LOOKUP_sk_type`,
`ossl_check_X509_LOOKUP_type`, `ossl_check_X509_OBJECT_compfunc_type`,
`ossl_check_X509_OBJECT_copyfunc_type`, `ossl_check_X509_OBJECT_freefunc_type`,
`ossl_check_const_X509_LOOKUP_sk_type`, `ossl_htable_x509_objs_hash_eq`,
`ossl_htable_x509_objs_num_buckets`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Lu

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_LOOKUP_get_method_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_get_method_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_method_data.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_method_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_method_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr .void) g.2.2.2

theorem X509_LOOKUP_get_method_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_st") "method_data" = some (16, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_get_method_data" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_method_data (X509_LOOKUP_get_method_data_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_get_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_get_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_store.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_store.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_store.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2

theorem X509_LOOKUP_get_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_st") "store_ctx" = some (24, (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_get_store" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_get_store (X509_LOOKUP_get_store_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_set_method_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_set_method_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_set_method_data.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_set_method_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_set_method_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr .void)

theorem X509_LOOKUP_set_method_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_st") "method_data" = some (16, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_set_method_data" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_LOOKUP_set_method_data (X509_LOOKUP_set_method_data_inferred_spec prog.tags) := by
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

/-- `X509_OBJECT_get0_X509`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_OBJECT_get0_X509_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "X509_LOOKUP_TYPE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "X509_LOOKUP_TYPE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2

theorem X509_OBJECT_get0_X509_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_object_st") "type" = some (0, (.typedef "X509_LOOKUP_TYPE" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_object_st") "data" = some (8, (.anonUnion [("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))))]) "x509" = some (0, (.ptr (.typedef "X509" (.structTy "x509_st")))))
    (hen0 : enumConst? prog.tags "X509_LU_X509" = some 1)
    (hgl0 : (prog.fnStatics "X509_OBJECT_get0_X509" ++ prog.globalEnv).lookup "X509_LU_X509" = none) :
    PCMBodyValid prog cfg ext n "X509_OBJECT_get0_X509" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509 (X509_OBJECT_get0_X509_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_OBJECT_get0_X509_CRL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_OBJECT_get0_X509_CRL_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509_CRL.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509_CRL.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "X509_LOOKUP_TYPE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509_CRL.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "X509_LOOKUP_TYPE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) g.2.2.2.2

theorem X509_OBJECT_get0_X509_CRL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_object_st") "type" = some (0, (.typedef "X509_LOOKUP_TYPE" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_object_st") "data" = some (8, (.anonUnion [("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))))]) "crl" = some (0, (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))))
    (hen0 : enumConst? prog.tags "X509_LU_CRL" = some 2)
    (hgl0 : (prog.fnStatics "X509_OBJECT_get0_X509_CRL" ++ prog.globalEnv).lookup "X509_LU_CRL" = none) :
    PCMBodyValid prog cfg ext n "X509_OBJECT_get0_X509_CRL" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get0_X509_CRL (X509_OBJECT_get0_X509_CRL_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_OBJECT_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_OBJECT_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "X509_LOOKUP_TYPE" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "X509_LOOKUP_TYPE" (.int .u32)) (.int .u32 g.2.2.2)

theorem X509_OBJECT_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_object_st") "type" = some (0, (.typedef "X509_LOOKUP_TYPE" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "X509_OBJECT_get_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_OBJECT_get_type (X509_OBJECT_get_type_inferred_spec prog.tags) := by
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

/-- `X509_STORE_CTX_get0_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_CTX_get0_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_CTX_get0_store.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_CTX_get0_store.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_CTX_get0_store.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))) g.2.2.2

theorem X509_STORE_CTX_get0_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_ctx_st") "store" = some (0, (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_CTX_get0_store" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_CTX_get0_store (X509_STORE_CTX_get0_store_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get0_param`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get0_param_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get0_param.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get0_param.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get0_param.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))) g.2.2.2

theorem X509_STORE_get0_param_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "param" = some (32, (.ptr (.typedef "X509_VERIFY_PARAM" (.structTy "X509_VERIFY_PARAM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get0_param" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get0_param (X509_STORE_get0_param_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_cert_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_cert_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cert_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cert_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cert_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2

theorem X509_STORE_get_cert_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "cert_crl" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_cert_crl" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cert_crl (X509_STORE_get_cert_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_check_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_check_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false) g.2.2.2

theorem X509_STORE_get_check_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_crl" = some (88, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_check_crl" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_crl (X509_STORE_get_check_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_check_issued`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_check_issued_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_issued.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_issued.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_issued.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2

theorem X509_STORE_get_check_issued_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_issued" = some (64, (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_check_issued" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_issued (X509_STORE_get_check_issued_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_check_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_check_policy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_policy.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_policy.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_policy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_get_check_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_policy" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_check_policy" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_policy (X509_STORE_get_check_policy_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_check_revocation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_check_revocation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_revocation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_revocation.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_revocation.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_get_check_revocation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_revocation" = some (72, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_check_revocation" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_check_revocation (X509_STORE_get_check_revocation_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_cleanup_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cleanup.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cleanup.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_get_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "cleanup" = some (128, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_cleanup" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_cleanup (X509_STORE_get_cleanup_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_get_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_get_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_crl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_crl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false) g.2.2.2

theorem X509_STORE_get_get_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "get_crl" = some (80, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_get_crl" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_crl (X509_STORE_get_get_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_get_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_get_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_issuer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)) g.2.2.2

theorem X509_STORE_get_get_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "get_issuer" = some (56, (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_get_issuer" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_get_issuer (X509_STORE_get_get_issuer_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_lookup_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_lookup_certs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_certs.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_certs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_certs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2

theorem X509_STORE_get_lookup_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "lookup_certs" = some (112, (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_lookup_certs" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_certs (X509_STORE_get_lookup_certs_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_lookup_crls`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_lookup_crls_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_crls.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_crls.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_crls.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false) g.2.2.2

theorem X509_STORE_get_lookup_crls_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "lookup_crls" = some (120, (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_lookup_crls" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_lookup_crls (X509_STORE_get_lookup_crls_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_get_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "verify" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_verify" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify (X509_STORE_get_verify_inferred_spec prog.tags) := by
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

/-- `X509_STORE_get_verify_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_get_verify_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false) g.2.2.2

theorem X509_STORE_get_verify_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "verify_cb" = some (48, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_get_verify_cb" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_get_verify_cb (X509_STORE_get_verify_cb_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_cert_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_cert_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cert_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cert_crl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cert_crl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false)

theorem X509_STORE_set_cert_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "cert_crl" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_cert_crl" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cert_crl (X509_STORE_set_cert_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_check_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_check_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_crl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_crl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false)

theorem X509_STORE_set_check_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_crl" = some (88, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_check_crl" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_crl (X509_STORE_set_check_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_check_issued`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_check_issued_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_issued.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_issued.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_issued.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false))

theorem X509_STORE_set_check_issued_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_issued" = some (64, (.typedef "X509_STORE_CTX_check_issued_fn" (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st")))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_check_issued" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_issued (X509_STORE_set_check_issued_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_check_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_check_policy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_policy.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_policy.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_policy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_set_check_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_policy" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_check_policy" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_policy (X509_STORE_set_check_policy_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_check_revocation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_check_revocation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_revocation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_revocation.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_revocation.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_set_check_revocation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "check_revocation" = some (72, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_check_revocation" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_check_revocation (X509_STORE_set_check_revocation_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_cleanup_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cleanup.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cleanup.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_set_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "cleanup" = some (128, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_cleanup" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_cleanup (X509_STORE_set_cleanup_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_get_crl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_get_crl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_crl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_crl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_crl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false)

theorem X509_STORE_set_get_crl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "get_crl" = some (80, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), (.ptr (.typedef "X509" (.structTy "x509_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_get_crl" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_crl (X509_STORE_set_get_crl_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_get_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_get_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_issuer.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_issuer.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false))

theorem X509_STORE_set_get_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "get_issuer" = some (56, (.typedef "X509_STORE_CTX_get_issuer_fn" (.fnPtr (.int .i32) [(.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st"))), (.ptr (.const_ (.typedef "X509" (.structTy "x509_st"))))] false)))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_get_issuer" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_get_issuer (X509_STORE_set_get_issuer_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_lookup_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_lookup_certs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_certs.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_certs.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_certs.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false)

theorem X509_STORE_set_lookup_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "lookup_certs" = some (112, (.fnPtr (.ptr (.structTy "stack_st_X509")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_lookup_certs" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_certs (X509_STORE_set_lookup_certs_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_lookup_crls`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_lookup_crls_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_crls.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_crls.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_crls.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false)

theorem X509_STORE_set_lookup_crls_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "lookup_crls" = some (120, (.fnPtr (.ptr (.structTy "stack_st_X509_CRL")) [(.ptr (.const_ (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st"))))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_lookup_crls" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_lookup_crls (X509_STORE_set_lookup_crls_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_set_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "verify" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_verify" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify (X509_STORE_set_verify_inferred_spec prog.tags) := by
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

/-- `X509_STORE_set_verify_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_STORE_set_verify_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false)

theorem X509_STORE_set_verify_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_store_st") "verify_cb" = some (48, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.typedef "X509_STORE_CTX" (.structTy "x509_store_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_STORE_set_verify_cb" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_X509_STORE_set_verify_cb (X509_STORE_set_verify_cb_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_LOOKUP_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_LOOKUP_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_sk_type.retTy rv⌝

theorem ossl_check_X509_LOOKUP_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_LOOKUP_sk_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_sk_type (ossl_check_X509_LOOKUP_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_LOOKUP_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_LOOKUP_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_type.retTy rv⌝

theorem ossl_check_X509_LOOKUP_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_LOOKUP_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_LOOKUP_type (ossl_check_X509_LOOKUP_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_OBJECT_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_OBJECT_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_compfunc_type.retTy rv⌝

theorem ossl_check_X509_OBJECT_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_OBJECT_compfunc_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_compfunc_type (ossl_check_X509_OBJECT_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_OBJECT_copyfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_OBJECT_copyfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_copyfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_copyfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_copyfunc_type.retTy rv⌝

theorem ossl_check_X509_OBJECT_copyfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_OBJECT_copyfunc_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_copyfunc_type (ossl_check_X509_OBJECT_copyfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_OBJECT_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_OBJECT_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_freefunc_type.retTy rv⌝

theorem ossl_check_X509_OBJECT_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_OBJECT_freefunc_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_X509_OBJECT_freefunc_type (ossl_check_X509_OBJECT_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_X509_LOOKUP_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_LOOKUP_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_const_X509_LOOKUP_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_const_X509_LOOKUP_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_const_X509_LOOKUP_sk_type.retTy rv⌝

theorem ossl_check_const_X509_LOOKUP_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_LOOKUP_sk_type" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_check_const_X509_LOOKUP_sk_type (ossl_check_const_X509_LOOKUP_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_htable_x509_objs_hash_eq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_htable_x509_objs_hash_eq_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_hash_eq.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_hash_eq.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_hash_eq.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem ossl_htable_x509_objs_hash_eq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_object_st") "ossl_htable_hash_x509_objs" = some (32, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_htable_x509_objs_hash_eq" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_hash_eq (ossl_htable_x509_objs_hash_eq_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_htable_x509_objs_num_buckets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_htable_x509_objs_num_buckets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_num_buckets.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_num_buckets.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_num_buckets.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_htable_x509_objs_num_buckets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_htable_x509_objs_st") "mask" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_htable_x509_objs_num_buckets" OpenSSL.CryptoX509.X509Lu.sourceTU_fn_ossl_htable_x509_objs_num_buckets (ossl_htable_x509_objs_num_buckets_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Lu
