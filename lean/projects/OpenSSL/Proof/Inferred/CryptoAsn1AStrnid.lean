import OpenSSL.Code.crypto.asn1.«a_strnid.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/a_strnid.c`: bodies proved under an inferred footprint

`ASN1_STRING_get_default_mask`, `ASN1_STRING_set_default_mask`,
`ossl_check_ASN1_STRING_TABLE_compfunc_type`, `ossl_check_ASN1_STRING_TABLE_freefunc_type`,
`ossl_check_ASN1_STRING_TABLE_sk_type`, `ossl_check_ASN1_STRING_TABLE_type`,
`ossl_check_const_ASN1_STRING_TABLE_sk_type`, `sk_table_cmp`, `table_cmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1AStrnid

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_STRING_get_default_mask`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_STRING_get_default_mask_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_get_default_mask.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_get_default_mask.retTy
  ghost := Frac × BitVec 64
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.int .u64) (.int .u64 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_get_default_mask.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.int .u64) (.int .u64 g.2)

theorem ASN1_STRING_get_default_mask_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ASN1_STRING_get_default_mask" ++ prog.globalEnv).lookup "global_mask" = some (b0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_STRING_get_default_mask" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_get_default_mask (ASN1_STRING_get_default_mask_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_STRING_set_default_mask`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_STRING_set_default_mask_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_set_default_mask.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_set_default_mask.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝ ∗
    PointsToAny tags b1 0 (.int .u64)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_set_default_mask.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.int .u64)

theorem ASN1_STRING_set_default_mask_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ASN1_STRING_set_default_mask" ++ prog.globalEnv).lookup "global_mask" = some (b1, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_STRING_set_default_mask" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ASN1_STRING_set_default_mask (ASN1_STRING_set_default_mask_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_STRING_TABLE_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_STRING_TABLE_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_compfunc_type.retTy rv⌝

theorem ossl_check_ASN1_STRING_TABLE_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_STRING_TABLE_compfunc_type" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_compfunc_type (ossl_check_ASN1_STRING_TABLE_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_STRING_TABLE_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_STRING_TABLE_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_freefunc_type.retTy rv⌝

theorem ossl_check_ASN1_STRING_TABLE_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_STRING_TABLE_freefunc_type" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_freefunc_type (ossl_check_ASN1_STRING_TABLE_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_STRING_TABLE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_STRING_TABLE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_sk_type.retTy rv⌝

theorem ossl_check_ASN1_STRING_TABLE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_STRING_TABLE_sk_type" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_sk_type (ossl_check_ASN1_STRING_TABLE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_ASN1_STRING_TABLE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_STRING_TABLE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_type.retTy rv⌝

theorem ossl_check_ASN1_STRING_TABLE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_STRING_TABLE_type" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_ASN1_STRING_TABLE_type (ossl_check_ASN1_STRING_TABLE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_ASN1_STRING_TABLE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_ASN1_STRING_TABLE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_const_ASN1_STRING_TABLE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_const_ASN1_STRING_TABLE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_const_ASN1_STRING_TABLE_sk_type.retTy rv⌝

theorem ossl_check_const_ASN1_STRING_TABLE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_ASN1_STRING_TABLE_sk_type" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_ossl_check_const_ASN1_STRING_TABLE_sk_type (ossl_check_const_ASN1_STRING_TABLE_sk_type_inferred_spec prog.tags) := by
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

/-- `sk_table_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_table_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_sk_table_cmp.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_sk_table_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.2.2.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "ASN1_STRING_TABLE" (.structTy "asn1_string_table_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "ASN1_STRING_TABLE" (.structTy "asn1_string_table_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_sk_table_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "ASN1_STRING_TABLE" (.structTy "asn1_string_table_st"))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "ASN1_STRING_TABLE" (.structTy "asn1_string_table_st"))))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2)

theorem sk_table_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_string_table_st") "nid" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "sk_table_cmp" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_sk_table_cmp (sk_table_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `table_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def table_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_table_cmp.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_table_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_table_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)

theorem table_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_string_table_st") "nid" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "table_cmp" OpenSSL.CryptoAsn1.AStrnid.sourceTU_fn_table_cmp (table_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1AStrnid
