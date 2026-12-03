import Krb5.Code.src.util.support.«json.c»
import Krb5.Proof.Inferred.UtilSupportJson
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/support/json.c`: bodies that call functions

`is_hex_digit`, `k5_json_array_create`, `k5_json_array_get`, `k5_json_null_create`,
`k5_json_null_create_val`, `k5_json_object_create`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.UtilSupportJson

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_hex_digit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `is_digit`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_hex_digit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Json.sourceTU_fn_is_hex_digit.params.map (·.ty)
  retTy := Krb5.UtilSupport.Json.sourceTU_fn_is_hex_digit.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.Json.sourceTU_fn_is_hex_digit.retTy rv⌝

theorem is_hex_digit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "is_hex_digit" ++ prog.globalEnv).lookup "is_digit" = none)
    (hce0 : enumConst? prog.tags "is_digit" = none)
    (hcp0 : prog.fnProtos "is_digit" = some ((Krb5.Proof.Inferred.UtilSupportJson.is_digit_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilSupportJson.is_digit_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilSupportJson.is_digit_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "is_digit" (Krb5.Proof.Inferred.UtilSupportJson.is_digit_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "is_hex_digit" Krb5.UtilSupport.Json.sourceTU_fn_is_hex_digit (is_hex_digit_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_json_array_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `alloc_value`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_json_array_create_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_create.params.map (·.ty)
  retTy := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_create.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_array" (.ptr (.structTy "k5_json_array_st"))) ∗
    P0 g.2.2 [Val.ptr b1 0, Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "k5_json_array_st")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_array" (.ptr (.structTy "k5_json_array_st")))

theorem k5_json_array_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_json_array_create" ++ prog.globalEnv).lookup "alloc_value" = none)
    (hce0 : enumConst? prog.tags "alloc_value" = none)
    (hcp0 : prog.fnProtos "alloc_value" = some ((PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).retTy, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).paramTys, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "alloc_value" (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0))
    (hgv1 : (prog.fnStatics "k5_json_array_create" ++ prog.globalEnv).lookup "array_type" = some (b1, (.structTy "json_type_st"))) :
    PCMBodyValid prog cfg ext n "k5_json_array_create" Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_create (k5_json_array_create_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_json_array_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `abort`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_json_array_get_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_get.params.map (·.ty)
  retTy := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_get.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 64 × List Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ (g.2.2.1.toNat < g.2.2.2.2.2.2.2.1.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "k5_json_value" (.ptr .void))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_get.retTy rv⌝

theorem k5_json_array_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_json_array_get" ++ prog.globalEnv).lookup "abort" = none)
    (hce0 : enumConst? prog.tags "abort" = none)
    (hcp0 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P0).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "k5_json_array_st") "len" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "k5_json_array_st") "values" = some (0, (.ptr (.typedef "k5_json_value" (.ptr .void))))) :
    PCMBodyValid prog cfg ext n "k5_json_array_get" Krb5.UtilSupport.Json.sourceTU_fn_k5_json_array_get (k5_json_array_get_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_json_null_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `alloc_value`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_json_null_create_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create.params.map (·.ty)
  retTy := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_null" (.ptr (.structTy "k5_json_null_st"))) ∗
    P0 g.2.2 [Val.ptr b1 0,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_null" (.ptr (.structTy "k5_json_null_st")))

theorem k5_json_null_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_json_null_create" ++ prog.globalEnv).lookup "alloc_value" = none)
    (hce0 : enumConst? prog.tags "alloc_value" = none)
    (hcp0 : prog.fnProtos "alloc_value" = some ((PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).retTy, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).paramTys, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "alloc_value" (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0))
    (hgv1 : (prog.fnStatics "k5_json_null_create" ++ prog.globalEnv).lookup "null_type" = some (b1, (.structTy "json_type_st"))) :
    PCMBodyValid prog cfg ext n "k5_json_null_create" Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create (k5_json_null_create_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_json_null_create_val`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `alloc_value`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_json_null_create_val_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create_val.params.map (·.ty)
  retTy := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create_val.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_value" (.ptr .void)) ∗
    P0 g.2.2 [Val.ptr b1 0,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create_val.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_value" (.ptr .void))

theorem k5_json_null_create_val_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_json_null_create_val" ++ prog.globalEnv).lookup "alloc_value" = none)
    (hce0 : enumConst? prog.tags "alloc_value" = none)
    (hcp0 : prog.fnProtos "alloc_value" = some ((PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).retTy, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).paramTys, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "alloc_value" (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0))
    (hgv1 : (prog.fnStatics "k5_json_null_create_val" ++ prog.globalEnv).lookup "null_type" = some (b1, (.structTy "json_type_st"))) :
    PCMBodyValid prog cfg ext n "k5_json_null_create_val" Krb5.UtilSupport.Json.sourceTU_fn_k5_json_null_create_val (k5_json_null_create_val_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_json_object_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `alloc_value`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_json_object_create_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_object_create.params.map (·.ty)
  retTy := Krb5.UtilSupport.Json.sourceTU_fn_k5_json_object_create.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))) ∗
    P0 g.2.2 [Val.ptr b1 0, Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "k5_json_object_st")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Json.sourceTU_fn_k5_json_object_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st")))

theorem k5_json_object_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_json_object_create" ++ prog.globalEnv).lookup "alloc_value" = none)
    (hce0 : enumConst? prog.tags "alloc_value" = none)
    (hcp0 : prog.fnProtos "alloc_value" = some ((PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).retTy, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).paramTys, (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "alloc_value" (PCMFnSpec.handed [(.typedef "json_type" (.ptr (.structTy "json_type_st"))), (.typedef "size_t" (.int .u64))] false (.typedef "k5_json_value" (.ptr .void)) P0))
    (hgv1 : (prog.fnStatics "k5_json_object_create" ++ prog.globalEnv).lookup "object_type" = some (b1, (.structTy "json_type_st"))) :
    PCMBodyValid prog cfg ext n "k5_json_object_create" Krb5.UtilSupport.Json.sourceTU_fn_k5_json_object_create (k5_json_object_create_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.UtilSupportJson
