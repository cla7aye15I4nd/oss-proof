import OpenSSL.Code.crypto.x509.«x509cset.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509cset.c`: bodies proved under an inferred footprint

`X509_CRL_get0_extensions`, `X509_CRL_get0_lastUpdate`, `X509_CRL_get0_nextUpdate`,
`X509_CRL_get0_signature`, `X509_CRL_get0_tbs_sigalg`, `X509_CRL_get_REVOKED`,
`X509_CRL_get_issuer`, `X509_CRL_get_lastUpdate`, `X509_CRL_get_nextUpdate`,
`X509_REVOKED_get0_extensions`, `X509_REVOKED_get0_revocationDate`,
`X509_REVOKED_get0_serialNumber`, `ossl_check_X509_REVOKED_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509cset

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_CRL_get0_extensions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get0_extensions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_extensions.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_extensions.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_extensions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2

theorem X509_CRL_get0_extensions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "extensions" = some (56, (.ptr (.structTy "stack_st_X509_EXTENSION")))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get0_extensions" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_extensions (X509_CRL_get0_extensions_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get0_lastUpdate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get0_lastUpdate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_lastUpdate.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_lastUpdate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_lastUpdate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_CRL_get0_lastUpdate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "lastUpdate" = some (32, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get0_lastUpdate" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_lastUpdate (X509_CRL_get0_lastUpdate_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get0_nextUpdate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get0_nextUpdate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_nextUpdate.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_nextUpdate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_nextUpdate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_CRL_get0_nextUpdate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "nextUpdate" = some (40, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get0_nextUpdate" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_nextUpdate (X509_CRL_get0_nextUpdate_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get0_signature`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get0_signature_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_signature.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_signature.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_signature.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))

theorem X509_CRL_get0_signature_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "signature" = some (104, (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_st") "sig_alg" = some (88, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get0_signature" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_signature (X509_CRL_get0_signature_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_CRL_get0_tbs_sigalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_CRL_get0_tbs_sigalg_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_tbs_sigalg.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_tbs_sigalg.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_tbs_sigalg.retTy rv⌝

theorem X509_CRL_get0_tbs_sigalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "sig_alg" = some (8, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get0_tbs_sigalg" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get0_tbs_sigalg (X509_CRL_get0_tbs_sigalg_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get_REVOKED`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get_REVOKED_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_REVOKED.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_REVOKED.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "stack_st_X509_REVOKED")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_REVOKED.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "stack_st_X509_REVOKED")) g.2.2.2

theorem X509_CRL_get_REVOKED_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "revoked" = some (48, (.ptr (.structTy "stack_st_X509_REVOKED")))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get_REVOKED" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_REVOKED (X509_CRL_get_REVOKED_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_issuer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2

theorem X509_CRL_get_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "issuer" = some (24, (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get_issuer" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_issuer (X509_CRL_get_issuer_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get_lastUpdate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get_lastUpdate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_lastUpdate.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_lastUpdate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_lastUpdate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_CRL_get_lastUpdate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "lastUpdate" = some (32, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get_lastUpdate" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_lastUpdate (X509_CRL_get_lastUpdate_inferred_spec prog.tags) := by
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

/-- `X509_CRL_get_nextUpdate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_CRL_get_nextUpdate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_nextUpdate.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_nextUpdate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_nextUpdate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_CRL_get_nextUpdate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_crl_st") "crl" = some (0, (.typedef "X509_CRL_INFO" (.structTy "X509_crl_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_crl_info_st") "nextUpdate" = some (40, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CRL_get_nextUpdate" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_CRL_get_nextUpdate (X509_CRL_get_nextUpdate_inferred_spec prog.tags) := by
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

/-- `X509_REVOKED_get0_extensions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REVOKED_get0_extensions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_extensions.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_extensions.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_extensions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2

theorem X509_REVOKED_get0_extensions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_revoked_st") "extensions" = some (32, (.ptr (.structTy "stack_st_X509_EXTENSION")))) :
    PCMBodyValid prog cfg ext n "X509_REVOKED_get0_extensions" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_extensions (X509_REVOKED_get0_extensions_inferred_spec prog.tags) := by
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

/-- `X509_REVOKED_get0_revocationDate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REVOKED_get0_revocationDate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_revocationDate.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_revocationDate.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_revocationDate.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_REVOKED_get0_revocationDate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_revoked_st") "revocationDate" = some (24, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_REVOKED_get0_revocationDate" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_revocationDate (X509_REVOKED_get0_revocationDate_inferred_spec prog.tags) := by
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

/-- `X509_REVOKED_get0_serialNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_REVOKED_get0_serialNumber_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_serialNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_serialNumber.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_serialNumber.retTy rv⌝

theorem X509_REVOKED_get0_serialNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_revoked_st") "serialNumber" = some (0, (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) :
    PCMBodyValid prog cfg ext n "X509_REVOKED_get0_serialNumber" OpenSSL.CryptoX509.X509cset.sourceTU_fn_X509_REVOKED_get0_serialNumber (X509_REVOKED_get0_serialNumber_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_REVOKED_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_REVOKED_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509cset.sourceTU_fn_ossl_check_X509_REVOKED_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509cset.sourceTU_fn_ossl_check_X509_REVOKED_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509cset.sourceTU_fn_ossl_check_X509_REVOKED_sk_type.retTy rv⌝

theorem ossl_check_X509_REVOKED_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_REVOKED_sk_type" OpenSSL.CryptoX509.X509cset.sourceTU_fn_ossl_check_X509_REVOKED_sk_type (ossl_check_X509_REVOKED_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509cset
