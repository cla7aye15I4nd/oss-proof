import OpenSSL.Code.crypto.x509.«x509_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_meth.c`: bodies proved under an inferred footprint

`X509_LOOKUP_meth_get_ctrl`, `X509_LOOKUP_meth_get_free`, `X509_LOOKUP_meth_get_get_by_alias`,
`X509_LOOKUP_meth_get_get_by_fingerprint`, `X509_LOOKUP_meth_get_get_by_issuer_serial`,
`X509_LOOKUP_meth_get_get_by_subject`, `X509_LOOKUP_meth_get_init`,
`X509_LOOKUP_meth_get_new_item`, `X509_LOOKUP_meth_get_shutdown`, `X509_LOOKUP_meth_set_ctrl`,
`X509_LOOKUP_meth_set_free`, `X509_LOOKUP_meth_set_get_by_alias`,
`X509_LOOKUP_meth_set_get_by_fingerprint`, `X509_LOOKUP_meth_set_get_by_issuer_serial`,
`X509_LOOKUP_meth_set_get_by_subject`, `X509_LOOKUP_meth_set_init`,
`X509_LOOKUP_meth_set_new_item`, `X509_LOOKUP_meth_set_shutdown`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Meth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_LOOKUP_meth_get_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_ctrl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i64), (.ptr (.ptr (.int .i8)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_ctrl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i64), (.ptr (.ptr (.int .i8)))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "ctrl" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i64), (.ptr (.ptr (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_ctrl" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_ctrl (X509_LOOKUP_meth_get_ctrl_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_free_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_free.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_free.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr .void [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr .void [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "free" = some (16, (.fnPtr .void [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_free" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_free (X509_LOOKUP_meth_get_free_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_get_by_alias`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_get_by_alias_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_alias.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_alias.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_alias.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_get_by_alias_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_alias" = some (72, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_get_by_alias" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_alias (X509_LOOKUP_meth_get_get_by_alias_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_get_by_fingerprint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_get_by_fingerprint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_fingerprint.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_fingerprint.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_fingerprint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_get_by_fingerprint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_fingerprint" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_get_by_fingerprint" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_fingerprint (X509_LOOKUP_meth_get_get_by_fingerprint_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_get_by_issuer_serial`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_get_by_issuer_serial_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_issuer_serial.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_issuer_serial.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_issuer_serial.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_get_by_issuer_serial_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_issuer_serial" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_get_by_issuer_serial" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_issuer_serial (X509_LOOKUP_meth_get_get_by_issuer_serial_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_get_by_subject`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_get_by_subject_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_subject.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_subject.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_subject.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_get_by_subject_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_subject" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_get_by_subject" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_get_by_subject (X509_LOOKUP_meth_get_get_by_subject_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_init.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "init" = some (24, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_init" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_init (X509_LOOKUP_meth_get_init_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_new_item`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_new_item_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_new_item.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_new_item.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_new_item.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_new_item_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "new_item" = some (8, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_new_item" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_new_item (X509_LOOKUP_meth_get_new_item_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_get_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_get_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_shutdown.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_shutdown.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_shutdown.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false) g.2.2.2

theorem X509_LOOKUP_meth_get_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "shutdown" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_get_shutdown" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_get_shutdown (X509_LOOKUP_meth_get_shutdown_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_ctrl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i64), (.ptr (.ptr (.int .i8)))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_ctrl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i64), (.ptr (.ptr (.int .i8)))] false)

theorem X509_LOOKUP_meth_set_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "ctrl" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i64), (.ptr (.ptr (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_ctrl" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_ctrl (X509_LOOKUP_meth_set_ctrl_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_free_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_free.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_free.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr .void [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_free.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr .void [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)

theorem X509_LOOKUP_meth_set_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "free" = some (16, (.fnPtr .void [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_free" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_free (X509_LOOKUP_meth_set_free_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_get_by_alias`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_get_by_alias_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_alias.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_alias.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_alias.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)

theorem X509_LOOKUP_meth_set_get_by_alias_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_alias" = some (72, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_get_by_alias" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_alias (X509_LOOKUP_meth_set_get_by_alias_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_get_by_fingerprint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_get_by_fingerprint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_fingerprint.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_fingerprint.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_fingerprint.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)

theorem X509_LOOKUP_meth_set_get_by_fingerprint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_fingerprint" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_get_by_fingerprint" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_fingerprint (X509_LOOKUP_meth_set_get_by_fingerprint_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_get_by_issuer_serial`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_get_by_issuer_serial_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_issuer_serial.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_issuer_serial.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_issuer_serial.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)

theorem X509_LOOKUP_meth_set_get_by_issuer_serial_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_issuer_serial" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.const_ (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_get_by_issuer_serial" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_issuer_serial (X509_LOOKUP_meth_set_get_by_issuer_serial_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_get_by_subject`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_get_by_subject_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_subject.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_subject.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_subject.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false)

theorem X509_LOOKUP_meth_set_get_by_subject_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "get_by_subject" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st"))), (.typedef "X509_LOOKUP_TYPE" (.int .u32)), (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))), (.ptr (.typedef "X509_OBJECT" (.structTy "x509_object_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_get_by_subject" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_get_by_subject (X509_LOOKUP_meth_set_get_by_subject_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_init.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_init.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)

theorem X509_LOOKUP_meth_set_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "init" = some (24, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_init" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_init (X509_LOOKUP_meth_set_init_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_new_item`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_new_item_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_new_item.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_new_item.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_new_item.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)

theorem X509_LOOKUP_meth_set_new_item_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "new_item" = some (8, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_new_item" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_new_item (X509_LOOKUP_meth_set_new_item_inferred_spec prog.tags) := by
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

/-- `X509_LOOKUP_meth_set_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_LOOKUP_meth_set_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_shutdown.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_shutdown.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_shutdown.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false)

theorem X509_LOOKUP_meth_set_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_lookup_method_st") "shutdown" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "X509_LOOKUP" (.structTy "x509_lookup_st")))] false))) :
    PCMBodyValid prog cfg ext n "X509_LOOKUP_meth_set_shutdown" OpenSSL.CryptoX509.X509Meth.sourceTU_fn_X509_LOOKUP_meth_set_shutdown (X509_LOOKUP_meth_set_shutdown_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Meth
