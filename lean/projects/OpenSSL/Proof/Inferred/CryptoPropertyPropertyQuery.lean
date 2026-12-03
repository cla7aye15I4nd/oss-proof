import OpenSSL.Code.crypto.property.«property_query.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/property/property_query.c`: bodies proved under an inferred footprint

`ossl_property_get_number_value`, `ossl_property_get_type`, `ossl_property_has_optional`,
`property_idx_cmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPropertyPropertyQuery

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_property_get_number_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_property_get_number_value_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_number_value.params.map (·.ty)
  retTy := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_number_value.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "OSSL_PROPERTY_TYPE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_number_value.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "OSSL_PROPERTY_TYPE" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2)

theorem ossl_property_get_number_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_property_definition_st") "type" = some (4, (.typedef "OSSL_PROPERTY_TYPE" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_property_definition_st") "v" = some (16, (.anonUnion [("int_val", (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))), ("str_val", (.typedef "OSSL_PROPERTY_IDX" (.int .i32)))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("int_val", (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))), ("str_val", (.typedef "OSSL_PROPERTY_IDX" (.int .i32)))]) "int_val" = some (0, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hen0 : enumConst? prog.tags "OSSL_PROPERTY_TYPE_NUMBER" = some 1)
    (hgl0 : (prog.fnStatics "ossl_property_get_number_value" ++ prog.globalEnv).lookup "OSSL_PROPERTY_TYPE_NUMBER" = none) :
    PCMBodyValid prog cfg ext n "ossl_property_get_number_value" OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_number_value (ossl_property_get_number_value_inferred_spec prog.tags) := by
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

/-- `ossl_property_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_property_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_type.params.map (·.ty)
  retTy := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "OSSL_PROPERTY_TYPE" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "OSSL_PROPERTY_TYPE" (.int .u32)) (.int .u32 g.2.2.2)

theorem ossl_property_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_property_definition_st") "type" = some (4, (.typedef "OSSL_PROPERTY_TYPE" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "ossl_property_get_type" OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_get_type (ossl_property_get_type_inferred_spec prog.tags) := by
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

/-- `ossl_property_has_optional`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_property_has_optional_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_has_optional.params.map (·.ty)
  retTy := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_has_optional.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_has_optional.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_property_has_optional_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_property_list_st") "has_optional" = some (4, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "ossl_property_has_optional" OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_ossl_property_has_optional (ossl_property_has_optional_inferred_spec prog.tags) := by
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

/-- `property_idx_cmp`: footprint inferred by `pcm_infer_fn`.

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
def property_idx_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_property_idx_cmp.params.map (·.ty)
  retTy := OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_property_idx_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "OSSL_PROPERTY_IDX" (.int .i32))) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "OSSL_PROPERTY_IDX" (.int .i32)) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_property_idx_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "OSSL_PROPERTY_IDX" (.int .i32))) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "OSSL_PROPERTY_IDX" (.int .i32)) (.int .i32 g.2.2.2.2.2.2)

theorem property_idx_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_property_definition_st") "name_idx" = some (0, (.typedef "OSSL_PROPERTY_IDX" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "property_idx_cmp" OpenSSL.CryptoProperty.PropertyQuery.sourceTU_fn_property_idx_cmp (property_idx_cmp_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoPropertyPropertyQuery
