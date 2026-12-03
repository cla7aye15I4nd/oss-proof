import OpenSSL.Code.crypto.x509.«x_x509a.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x_x509a.c`: bodies proved under an inferred footprint

`X509_CERT_AUX_it`, `X509_alias_get0`, `X509_get0_reject_objects`, `X509_get0_trust_objects`,
`X509_keyid_get0`, `X509_trusted`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509XX509a

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_CERT_AUX_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_CERT_AUX_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_CERT_AUX_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_CERT_AUX_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_CERT_AUX_it.retTy rv⌝

theorem X509_CERT_AUX_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_CERT_AUX_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_CERT_AUX_it" OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_CERT_AUX_it (X509_CERT_AUX_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_alias_get0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_alias_get0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_alias_get0.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_alias_get0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 304 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_alias_get0.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2

theorem X509_alias_get0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "aux" = some (304, (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cert_aux_st") "alias" = some (16, (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "X509_alias_get0" OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_alias_get0 (X509_alias_get0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v2, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get0_reject_objects`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_reject_objects_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_reject_objects.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_reject_objects.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 304 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "stack_st_ASN1_OBJECT")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_reject_objects.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "stack_st_ASN1_OBJECT")) g.2.2.2.2.2

theorem X509_get0_reject_objects_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "aux" = some (304, (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cert_aux_st") "reject" = some (8, (.ptr (.structTy "stack_st_ASN1_OBJECT")))) :
    PCMBodyValid prog cfg ext n "X509_get0_reject_objects" OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_reject_objects (X509_get0_reject_objects_inferred_spec prog.tags) := by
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

/-- `X509_get0_trust_objects`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_trust_objects_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_trust_objects.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_trust_objects.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 304 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "stack_st_ASN1_OBJECT")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_trust_objects.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "stack_st_ASN1_OBJECT")) g.2.2.2.2.2

theorem X509_get0_trust_objects_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "aux" = some (304, (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cert_aux_st") "trust" = some (0, (.ptr (.structTy "stack_st_ASN1_OBJECT")))) :
    PCMBodyValid prog cfg ext n "X509_get0_trust_objects" OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_get0_trust_objects (X509_get0_trust_objects_inferred_spec prog.tags) := by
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

/-- `X509_keyid_get0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_keyid_get0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_keyid_get0.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_keyid_get0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 304 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_keyid_get0.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2

theorem X509_keyid_get0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "aux" = some (304, (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cert_aux_st") "keyid" = some (24, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "X509_keyid_get0" OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_keyid_get0 (X509_keyid_get0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v2, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_trusted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_trusted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_trusted.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_trusted.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 304 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_trusted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.1 (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))) g.2.2.2

theorem X509_trusted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "aux" = some (304, (.ptr (.typedef "X509_CERT_AUX" (.structTy "x509_cert_aux_st"))))) :
    PCMBodyValid prog cfg ext n "X509_trusted" OpenSSL.CryptoX509.XX509a.sourceTU_fn_X509_trusted (X509_trusted_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509XX509a
