import OpenSSL.Code.crypto.store.«store_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/store/store_lib.c`: bodies proved under an inferred footprint

`OSSL_STORE_INFO_get0_CERT`, `OSSL_STORE_INFO_get0_CRL`, `OSSL_STORE_INFO_get0_NAME`,
`OSSL_STORE_INFO_get0_NAME_description`, `OSSL_STORE_INFO_get0_PARAMS`,
`OSSL_STORE_INFO_get0_PKEY`, `OSSL_STORE_INFO_get0_PUBKEY`, `OSSL_STORE_INFO_get0_SKEY`,
`OSSL_STORE_INFO_get0_data`, `OSSL_STORE_INFO_get_type`, `OSSL_STORE_SEARCH_get0_bytes`,
`OSSL_STORE_SEARCH_get0_digest`, `OSSL_STORE_SEARCH_get0_name`, `OSSL_STORE_SEARCH_get0_serial`,
`OSSL_STORE_SEARCH_get0_string`, `OSSL_STORE_SEARCH_get_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoStoreStoreLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_STORE_INFO_get0_CERT`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_CERT_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CERT.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CERT.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CERT.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_CERT_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "x509" = some (0, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_CERT" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CERT (OSSL_STORE_INFO_get0_CERT_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_CRL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_CRL_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CRL.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CRL.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CRL.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_CRL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "crl" = some (0, (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_CRL" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_CRL (OSSL_STORE_INFO_get0_CRL_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_NAME`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_NAME_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_NAME_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))]) "name" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_NAME" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME (OSSL_STORE_INFO_get0_NAME_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_NAME_description`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_NAME_description_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME_description.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME_description.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME_description.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_NAME_description_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))]) "desc" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_NAME_description" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_NAME_description (OSSL_STORE_INFO_get0_NAME_description_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_PARAMS`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_PARAMS_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PARAMS.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PARAMS.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PARAMS.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_PARAMS_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "params" = some (0, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_PARAMS" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PARAMS (OSSL_STORE_INFO_get0_PARAMS_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_PKEY`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_PKEY_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PKEY.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PKEY.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PKEY.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_PKEY_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "pkey" = some (0, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_PKEY" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PKEY (OSSL_STORE_INFO_get0_PKEY_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_PUBKEY`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_PUBKEY_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PUBKEY.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PUBKEY.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PUBKEY.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_PUBKEY_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "pubkey" = some (0, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_PUBKEY" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_PUBKEY (OSSL_STORE_INFO_get0_PUBKEY_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_SKEY`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_SKEY_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_SKEY.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_SKEY.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_SKEY.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))) g.2.2.2.2

theorem OSSL_STORE_INFO_get0_SKEY_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "skey" = some (0, (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_SKEY" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_SKEY (OSSL_STORE_INFO_get0_SKEY_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_INFO_get0_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get0_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_data.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_data.retTy
  ghost := BitVec 32 × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 8) g.2.2.2.1 (.ptr .void) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_data.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 8) g.2.2.2.1 (.ptr .void) g.2.2.2.2.2

theorem OSSL_STORE_INFO_get0_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "_" = some (8, (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("data", (.ptr .void)), ("name", (.anonStruct [("name", (.ptr (.int .i8))), ("desc", (.ptr (.int .i8)))])), ("params", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pubkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("pkey", (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))), ("x509", (.ptr (.typedef "X509" (.structTy "x509_st")))), ("crl", (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))), ("skey", (.ptr (.typedef "EVP_SKEY" (.structTy "evp_skey_st"))))]) "data" = some (0, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get0_data" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get0_data (OSSL_STORE_INFO_get0_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_STORE_INFO_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_INFO_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get_type.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem OSSL_STORE_INFO_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_info_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_INFO_get_type" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_INFO_get_type (OSSL_STORE_INFO_get_type_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_SEARCH_get0_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_SEARCH_get0_bytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_bytes.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_bytes.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_bytes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem OSSL_STORE_SEARCH_get0_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "stringlength" = some (40, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "string" = some (32, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_SEARCH_get0_bytes" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_bytes (OSSL_STORE_SEARCH_get0_bytes_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0⟩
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

/-- `OSSL_STORE_SEARCH_get0_digest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_SEARCH_get0_digest_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_digest.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_digest.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_digest.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2

theorem OSSL_STORE_SEARCH_get0_digest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "digest" = some (24, (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_SEARCH_get0_digest" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_digest (OSSL_STORE_SEARCH_get0_digest_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_SEARCH_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_SEARCH_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))) g.2.2.2

theorem OSSL_STORE_SEARCH_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "name" = some (8, (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_SEARCH_get0_name" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_name (OSSL_STORE_SEARCH_get0_name_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_SEARCH_get0_serial`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_SEARCH_get0_serial_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_serial.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_serial.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_serial.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) g.2.2.2

theorem OSSL_STORE_SEARCH_get0_serial_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "serial" = some (16, (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_SEARCH_get0_serial" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_serial (OSSL_STORE_SEARCH_get0_serial_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_SEARCH_get0_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_SEARCH_get0_string_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_string.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_string.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_string.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2

theorem OSSL_STORE_SEARCH_get0_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "string" = some (32, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_SEARCH_get0_string" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get0_string (OSSL_STORE_SEARCH_get0_string_inferred_spec prog.tags) := by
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

/-- `OSSL_STORE_SEARCH_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_STORE_SEARCH_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get_type.params.map (·.ty)
  retTy := OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem OSSL_STORE_SEARCH_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_store_search_st") "search_type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OSSL_STORE_SEARCH_get_type" OpenSSL.CryptoStore.StoreLib.sourceTU_fn_OSSL_STORE_SEARCH_get_type (OSSL_STORE_SEARCH_get_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoStoreStoreLib
