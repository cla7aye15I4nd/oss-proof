import OpenSSL.Code.crypto.x509.«x509name.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509name.c`: bodies proved under an inferred footprint

`X509_NAME_ENTRY_get_data`, `X509_NAME_ENTRY_get_object`, `X509_NAME_ENTRY_set`,
`ossl_check_X509_NAME_ENTRY_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509name

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_NAME_ENTRY_get_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_NAME_ENTRY_get_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_data.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_NAME_ENTRY_get_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_name_entry_st") "value" = some (8, (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_NAME_ENTRY_get_data" OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_data (X509_NAME_ENTRY_get_data_inferred_spec prog.tags) := by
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

/-- `X509_NAME_ENTRY_get_object`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_NAME_ENTRY_get_object_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_object.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_object.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_object.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2

theorem X509_NAME_ENTRY_get_object_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_name_entry_st") "object" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "X509_NAME_ENTRY_get_object" OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_get_object (X509_NAME_ENTRY_get_object_inferred_spec prog.tags) := by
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

/-- `X509_NAME_ENTRY_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_NAME_ENTRY_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_set.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_NAME_ENTRY_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_name_entry_st") "set" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_NAME_ENTRY_set" OpenSSL.CryptoX509.X509name.sourceTU_fn_X509_NAME_ENTRY_set (X509_NAME_ENTRY_set_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_NAME_ENTRY_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_NAME_ENTRY_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509name.sourceTU_fn_ossl_check_X509_NAME_ENTRY_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509name.sourceTU_fn_ossl_check_X509_NAME_ENTRY_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509name.sourceTU_fn_ossl_check_X509_NAME_ENTRY_type.retTy rv⌝

theorem ossl_check_X509_NAME_ENTRY_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_NAME_ENTRY_type" OpenSSL.CryptoX509.X509name.sourceTU_fn_ossl_check_X509_NAME_ENTRY_type (ossl_check_X509_NAME_ENTRY_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509name
