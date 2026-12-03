import OpenSSL.Code.crypto.objects.«obj_dat.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/objects/obj_dat.c`: bodies proved under an inferred footprint

`OBJ_get0_data`, `OBJ_length`, `cleanup1_doall`, `cleanup2_doall`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoObjectsObjDat

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OBJ_get0_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OBJ_get0_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_get0_data.params.map (·.ty)
  retTy := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_get0_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_get0_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2

theorem OBJ_get0_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_object_st") "data" = some (24, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "OBJ_get0_data" OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_get0_data (OBJ_get0_data_inferred_spec prog.tags) := by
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

/-- `OBJ_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OBJ_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_length.params.map (·.ty)
  retTy := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_length.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem OBJ_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_object_st") "length" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OBJ_length" OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_OBJ_length (OBJ_length_inferred_spec prog.tags) := by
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

/-- `cleanup1_doall`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cleanup1_doall_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup1_doall.params.map (·.ty)
  retTy := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup1_doall.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i32) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 32) (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup1_doall.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.int .i32)

theorem cleanup1_doall_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "added_obj_st") "obj" = some (8, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_object_st") "nid" = some (16, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_object_st") "flags" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "cleanup1_doall" OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup1_doall (cleanup1_doall_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cleanup2_doall`: footprint inferred by `pcm_infer_fn`.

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
def cleanup2_doall_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup2_doall.params.map (·.ty)
  retTy := OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup2_doall.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.toInt + 1 ∧ g.2.2.2.2.2.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup2_doall.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i32)

theorem cleanup2_doall_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "added_obj_st") "obj" = some (8, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_object_st") "nid" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "cleanup2_doall" OpenSSL.CryptoObjects.ObjDat.sourceTU_fn_cleanup2_doall (cleanup2_doall_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoObjectsObjDat
