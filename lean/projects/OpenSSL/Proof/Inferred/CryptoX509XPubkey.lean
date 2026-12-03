import OpenSSL.Code.crypto.x509.«x_pubkey.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x_pubkey.c`: bodies proved under an inferred footprint

`X509_PUBKEY_INTERNAL_it`, `X509_PUBKEY_get0_param`, `X509_PUBKEY_it`, `X509_get0_pubkey_bitstr`,
`ossl_x509_PUBKEY_get0_libctx`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509XPubkey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_PUBKEY_INTERNAL_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_PUBKEY_INTERNAL_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_INTERNAL_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_INTERNAL_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_INTERNAL_it.retTy rv⌝

theorem X509_PUBKEY_INTERNAL_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_PUBKEY_INTERNAL_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_PUBKEY_INTERNAL_it" OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_INTERNAL_it (X509_PUBKEY_INTERNAL_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_PUBKEY_get0_param`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_PUBKEY_get0_param_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_get0_param.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_get0_param.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_get0_param.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem X509_PUBKEY_get0_param_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_pubkey_st") "algor" = some (0, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_algor_st") "algorithm" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_pubkey_st") "public_key" = some (8, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_PUBKEY_get0_param" OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_get0_param (X509_PUBKEY_get0_param_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, b6, o6, q, v1, v6, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_PUBKEY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_PUBKEY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_it.retTy rv⌝

theorem X509_PUBKEY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_PUBKEY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_PUBKEY_it" OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_PUBKEY_it (X509_PUBKEY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get0_pubkey_bitstr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_pubkey_bitstr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_get0_pubkey_bitstr.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_get0_pubkey_bitstr.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_get0_pubkey_bitstr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2

theorem X509_get0_pubkey_bitstr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "key" = some (80, (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_pubkey_st") "public_key" = some (8, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get0_pubkey_bitstr" OpenSSL.CryptoX509.XPubkey.sourceTU_fn_X509_get0_pubkey_bitstr (X509_get0_pubkey_bitstr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_x509_PUBKEY_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_x509_PUBKEY_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_ossl_x509_PUBKEY_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XPubkey.sourceTU_fn_ossl_x509_PUBKEY_get0_libctx.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XPubkey.sourceTU_fn_ossl_x509_PUBKEY_get0_libctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2

theorem ossl_x509_PUBKEY_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_pubkey_st") "libctx" = some (24, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_pubkey_st") "propq" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "ossl_x509_PUBKEY_get0_libctx" OpenSSL.CryptoX509.XPubkey.sourceTU_fn_ossl_x509_PUBKEY_get0_libctx (ossl_x509_PUBKEY_get0_libctx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509XPubkey
