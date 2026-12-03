import OpenSSL.Code.crypto.x509.«x509_cmp.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_cmp.c`: bodies proved under an inferred footprint

`X509_get0_serialNumber`, `X509_get_issuer_name`, `X509_get_serialNumber`,
`X509_get_subject_name`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Cmp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get0_serialNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get0_serialNumber_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get0_serialNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get0_serialNumber.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get0_serialNumber.retTy rv⌝

theorem X509_get0_serialNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "serialNumber" = some (8, (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) :
    PCMBodyValid prog cfg ext n "X509_get0_serialNumber" OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get0_serialNumber (X509_get0_serialNumber_inferred_spec prog.tags) := by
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

/-- `X509_get_issuer_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get_issuer_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_issuer_name.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_issuer_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_issuer_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2

theorem X509_get_issuer_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "issuer" = some (48, (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get_issuer_name" OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_issuer_name (X509_get_issuer_name_inferred_spec prog.tags) := by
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

/-- `X509_get_serialNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_serialNumber_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_serialNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_serialNumber.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_serialNumber.retTy rv⌝

theorem X509_get_serialNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "serialNumber" = some (8, (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) :
    PCMBodyValid prog cfg ext n "X509_get_serialNumber" OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_serialNumber (X509_get_serialNumber_inferred_spec prog.tags) := by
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

/-- `X509_get_subject_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get_subject_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_subject_name.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_subject_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_subject_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2

theorem X509_get_subject_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "subject" = some (72, (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get_subject_name" OpenSSL.CryptoX509.X509Cmp.sourceTU_fn_X509_get_subject_name (X509_get_subject_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Cmp
