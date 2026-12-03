import Brotli.Code.c.enc.«backward_references.c»
import Brotli.Proof.Inferred.BackwardReferences
import Brotli.Proof.Inferred.Dictionary
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/backward_references.c`: bodies that call functions

`BackwardMatchLengthCode`, `BackwardReferenceScore`, `ComputeLgBlock`, `FindLongestMatchH35`,
`FindLongestMatchH55`, `FindLongestMatchH65`, `Hash14`, `Hash15`, `HashBytesH10`, `HashBytesH2`,
`HashBytesH3`, `HashBytesH4`, `HashBytesH40`, `HashBytesH41`, `HashBytesH42`, `HashBytesH54`,
`HashBytesH6`, `HashBytesH68`, `HashRollingFunctionHROLLING`, `HashRollingFunctionHROLLING_FAST`,
`HashRollingFunctionInitialHROLLING`, `HashRollingFunctionInitialHROLLING_FAST`,
`HashTypeLengthH35`, `HashTypeLengthH55`, `HashTypeLengthH65`, `InitInsertCommand`,
`PrepareDistanceCacheH40`, `PrepareDistanceCacheH41`, `PrepareDistanceCacheH42`,
`PrepareDistanceCacheH5`, `PrepareDistanceCacheH58`, `PrepareDistanceCacheH59`,
`PrepareDistanceCacheH6`, `PrepareDistanceCacheH68`, `SanitizeParams`,
`StitchToPreviousBlockH35`, `StitchToPreviousBlockH55`, `StitchToPreviousBlockH65`,
`StoreLookaheadH35`, `StoreLookaheadH55`, `StoreLookaheadH65`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Brotli/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred2.BackwardReferences

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BackwardMatchLengthCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BackwardMatchLength`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BackwardMatchLengthCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLengthCode.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLengthCode.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLengthCode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem BackwardMatchLengthCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BackwardMatchLengthCode" ++ prog.globalEnv).lookup "BackwardMatchLength" = none)
    (hce0 : enumConst? prog.tags "BackwardMatchLength" = none)
    (hcp0 : prog.fnProtos "BackwardMatchLength" = some ((Brotli.Proof.Inferred.BackwardReferences.BackwardMatchLength_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.BackwardMatchLength_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.BackwardMatchLength_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BackwardMatchLength" (Brotli.Proof.Inferred.BackwardReferences.BackwardMatchLength_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BackwardMatch") "length_and_code" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "BackwardMatchLengthCode" Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLengthCode (BackwardMatchLengthCode_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `BackwardReferenceScore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Log2FloorNonZero`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BackwardReferenceScore_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScore.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScore.retTy
  ghost := BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1]⌝ ∗
    P0 g.2.2 [Val.int IntKind.u64 g.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScore.retTy rv⌝

theorem BackwardReferenceScore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BackwardReferenceScore" ++ prog.globalEnv).lookup "Log2FloorNonZero" = none)
    (hce0 : enumConst? prog.tags "Log2FloorNonZero" = none)
    (hcp0 : prog.fnProtos "Log2FloorNonZero" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Log2FloorNonZero" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0)) :
    PCMBodyValid prog cfg ext n "BackwardReferenceScore" Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScore (BackwardReferenceScore_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ComputeLgBlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `brotli_min_int`, `brotli_max_int`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ComputeLgBlock_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_ComputeLgBlock.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_ComputeLgBlock.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_ComputeLgBlock.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ComputeLgBlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ComputeLgBlock" ++ prog.globalEnv).lookup "brotli_min_int" = none)
    (hce0 : enumConst? prog.tags "brotli_min_int" = none)
    (hcp0 : prog.fnProtos "brotli_min_int" = some ((Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "brotli_min_int" (Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ComputeLgBlock" ++ prog.globalEnv).lookup "brotli_max_int" = none)
    (hce1 : enumConst? prog.tags "brotli_max_int" = none)
    (hcp1 : prog.fnProtos "brotli_max_int" = some ((Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "brotli_max_int" (Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "lgblock" = some (12, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "quality" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "lgwin" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ComputeLgBlock" Brotli.BackwardReferences.sourceTU_fn_ComputeLgBlock (ComputeLgBlock_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FindLongestMatchH35`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FindLongestMatchH3`, `FindLongestMatchHROLLING_FAST`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FindLongestMatchH35_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH35.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH35.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH35.retTy rv⌝

theorem FindLongestMatchH35_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FindLongestMatchH35" ++ prog.globalEnv).lookup "FindLongestMatchH3" = none)
    (hce0 : enumConst? prog.tags "FindLongestMatchH3" = none)
    (hcp0 : prog.fnProtos "FindLongestMatchH3" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FindLongestMatchH3" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0))
    (hcl1 : (prog.fnStatics "FindLongestMatchH35" ++ prog.globalEnv).lookup "FindLongestMatchHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "FindLongestMatchHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "FindLongestMatchHROLLING_FAST" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "FindLongestMatchHROLLING_FAST" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "H35") "ha" = some (0, (.typedef "H3" (.structTy "H3"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "H35") "hb" = some (16, (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))) :
    PCMBodyValid prog cfg ext n "FindLongestMatchH35" Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH35 (FindLongestMatchH35_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, _x6, _x7, _x8, _x9, b10, o10, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 heq
  injection heq with _ha10 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha10
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FindLongestMatchH55`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FindLongestMatchH54`, `FindLongestMatchHROLLING_FAST`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FindLongestMatchH55_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH55.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH55.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH55.retTy rv⌝

theorem FindLongestMatchH55_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FindLongestMatchH55" ++ prog.globalEnv).lookup "FindLongestMatchH54" = none)
    (hce0 : enumConst? prog.tags "FindLongestMatchH54" = none)
    (hcp0 : prog.fnProtos "FindLongestMatchH54" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FindLongestMatchH54" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0))
    (hcl1 : (prog.fnStatics "FindLongestMatchH55" ++ prog.globalEnv).lookup "FindLongestMatchHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "FindLongestMatchHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "FindLongestMatchHROLLING_FAST" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "FindLongestMatchHROLLING_FAST" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "H55") "ha" = some (0, (.typedef "H54" (.structTy "H54"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "H55") "hb" = some (16, (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))) :
    PCMBodyValid prog cfg ext n "FindLongestMatchH55" Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH55 (FindLongestMatchH55_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, _x6, _x7, _x8, _x9, b10, o10, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 heq
  injection heq with _ha10 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha10
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FindLongestMatchH65`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FindLongestMatchH6`, `FindLongestMatchHROLLING`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FindLongestMatchH65_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH65.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH65.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 64) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH65.retTy rv⌝

theorem FindLongestMatchH65_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FindLongestMatchH65" ++ prog.globalEnv).lookup "FindLongestMatchH6" = none)
    (hce0 : enumConst? prog.tags "FindLongestMatchH6" = none)
    (hcp0 : prog.fnProtos "FindLongestMatchH6" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FindLongestMatchH6" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P0))
    (hcl1 : (prog.fnStatics "FindLongestMatchH65" ++ prog.globalEnv).lookup "FindLongestMatchHROLLING" = none)
    (hce1 : enumConst? prog.tags "FindLongestMatchHROLLING" = none)
    (hcp1 : prog.fnProtos "FindLongestMatchHROLLING" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "FindLongestMatchHROLLING" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.ptr (.const_ (.typedef "BrotliEncoderDictionary" (.structTy "BrotliEncoderDictionary")))), (.typedef "restrict" (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.const_ (.int .i32)))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "HasherSearchResult" (.structTy "HasherSearchResult"))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "H65") "ha" = some (0, (.typedef "H6" (.structTy "H6"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "H65") "hb" = some (64, (.typedef "HROLLING" (.structTy "HROLLING")))) :
    PCMBodyValid prog cfg ext n "FindLongestMatchH65" Brotli.BackwardReferences.sourceTU_fn_FindLongestMatchH65 (FindLongestMatchH65_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, _x6, _x7, _x8, _x9, b10, o10, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 heq
  injection heq with _ha10 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha10
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Hash14`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Hash14_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_Hash14.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_Hash14.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_Hash14.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1)

theorem Hash14_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Hash14" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hgv1 : (prog.fnStatics "Hash14" ++ prog.globalEnv).lookup "kHashMul32" = some (b1, (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "Hash14" Brotli.BackwardReferences.sourceTU_fn_Hash14 (Hash14_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Hash15`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Hash15_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_Hash15.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_Hash15.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_Hash15.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1)

theorem Hash15_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Hash15" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hgv1 : (prog.fnStatics "Hash15" ++ prog.globalEnv).lookup "kHashMul32" = some (b1, (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "Hash15" Brotli.BackwardReferences.sourceTU_fn_Hash15 (Hash15_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH10`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH10_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH10.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH10.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH10.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1)

theorem HashBytesH10_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH10" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH10" ++ prog.globalEnv).lookup "kHashMul32" = some (b1, (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH10" Brotli.BackwardReferences.sourceTU_fn_HashBytesH10 (HashBytesH10_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH2_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH2.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH2.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH2.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1)

theorem HashBytesH2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH2" ++ prog.globalEnv).lookup "BrotliUnalignedRead64" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead64" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH2" ++ prog.globalEnv).lookup "kHashMul64" = some (b1, (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH2" Brotli.BackwardReferences.sourceTU_fn_HashBytesH2 (HashBytesH2_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH3_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH3.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH3.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH3.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1)

theorem HashBytesH3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH3" ++ prog.globalEnv).lookup "BrotliUnalignedRead64" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead64" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH3" ++ prog.globalEnv).lookup "kHashMul64" = some (b1, (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH3" Brotli.BackwardReferences.sourceTU_fn_HashBytesH3 (HashBytesH3_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH4_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH4.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH4.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH4.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1)

theorem HashBytesH4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH4" ++ prog.globalEnv).lookup "BrotliUnalignedRead64" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead64" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH4" ++ prog.globalEnv).lookup "kHashMul64" = some (b1, (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH4" Brotli.BackwardReferences.sourceTU_fn_HashBytesH4 (HashBytesH4_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH40_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH40.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH40.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1)

theorem HashBytesH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH40" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH40" ++ prog.globalEnv).lookup "kHashMul32" = some (b1, (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH40" Brotli.BackwardReferences.sourceTU_fn_HashBytesH40 (HashBytesH40_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH41_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH41.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH41.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1)

theorem HashBytesH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH41" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH41" ++ prog.globalEnv).lookup "kHashMul32" = some (b1, (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH41" Brotli.BackwardReferences.sourceTU_fn_HashBytesH41 (HashBytesH41_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH42_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH42.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH42.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1)

theorem HashBytesH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH42" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH42" ++ prog.globalEnv).lookup "kHashMul32" = some (b1, (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH42" Brotli.BackwardReferences.sourceTU_fn_HashBytesH42 (HashBytesH42_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH54`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HashBytesH54_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH54.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH54.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH54.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1)

theorem HashBytesH54_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH54" ++ prog.globalEnv).lookup "BrotliUnalignedRead64" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead64" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0))
    (hgv1 : (prog.fnStatics "HashBytesH54" ++ prog.globalEnv).lookup "kHashMul64" = some (b1, (.const_ (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "HashBytesH54" Brotli.BackwardReferences.sourceTU_fn_HashBytesH54 (HashBytesH54_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashBytesH6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH6.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH6.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH6.retTy rv⌝

theorem HashBytesH6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH6" ++ prog.globalEnv).lookup "BrotliUnalignedRead64" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead64" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0)) :
    PCMBodyValid prog cfg ext n "HashBytesH6" Brotli.BackwardReferences.sourceTU_fn_HashBytesH6 (HashBytesH6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashBytesH68`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashBytesH68_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashBytesH68.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashBytesH68.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashBytesH68.retTy rv⌝

theorem HashBytesH68_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HashBytesH68" ++ prog.globalEnv).lookup "BrotliUnalignedRead64" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead64" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead64" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead64" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0)) :
    PCMBodyValid prog cfg ext n "HashBytesH68" Brotli.BackwardReferences.sourceTU_fn_HashBytesH68 (HashBytesH68_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashRollingFunctionHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashByteHROLLING`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashRollingFunctionHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING.retTy
  ghost := BitVec 32 × BitVec 8 × BitVec 8 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u8 g.2.1, .int .u8 g.2.2.1, .int .u32 g.2.2.2.1, .int .u32 g.2.2.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING.retTy rv⌝

theorem HashRollingFunctionHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashRollingFunctionHROLLING" ++ prog.globalEnv).lookup "HashByteHROLLING" = none)
    (hce0 : enumConst? prog.tags "HashByteHROLLING" = none)
    (hcp0 : prog.fnProtos "HashByteHROLLING" = some ((Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashByteHROLLING" (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashRollingFunctionHROLLING" Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING (HashRollingFunctionHROLLING_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashRollingFunctionHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashByteHROLLING_FAST`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashRollingFunctionHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING_FAST.retTy
  ghost := BitVec 32 × BitVec 8 × BitVec 8 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u8 g.2.1, .int .u8 g.2.2.1, .int .u32 g.2.2.2.1, .int .u32 g.2.2.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING_FAST.retTy rv⌝

theorem HashRollingFunctionHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashRollingFunctionHROLLING_FAST" ++ prog.globalEnv).lookup "HashByteHROLLING_FAST" = none)
    (hce0 : enumConst? prog.tags "HashByteHROLLING_FAST" = none)
    (hcp0 : prog.fnProtos "HashByteHROLLING_FAST" = some ((Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashByteHROLLING_FAST" (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashRollingFunctionHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionHROLLING_FAST (HashRollingFunctionHROLLING_FAST_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashRollingFunctionInitialHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashByteHROLLING`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashRollingFunctionInitialHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING.retTy
  ghost := BitVec 32 × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u8 g.2.1, .int .u32 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING.retTy rv⌝

theorem HashRollingFunctionInitialHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashRollingFunctionInitialHROLLING" ++ prog.globalEnv).lookup "HashByteHROLLING" = none)
    (hce0 : enumConst? prog.tags "HashByteHROLLING" = none)
    (hcp0 : prog.fnProtos "HashByteHROLLING" = some ((Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashByteHROLLING" (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashRollingFunctionInitialHROLLING" Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING (HashRollingFunctionInitialHROLLING_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashRollingFunctionInitialHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashByteHROLLING_FAST`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashRollingFunctionInitialHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING_FAST.retTy
  ghost := BitVec 32 × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u8 g.2.1, .int .u32 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING_FAST.retTy rv⌝

theorem HashRollingFunctionInitialHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashRollingFunctionInitialHROLLING_FAST" ++ prog.globalEnv).lookup "HashByteHROLLING_FAST" = none)
    (hce0 : enumConst? prog.tags "HashByteHROLLING_FAST" = none)
    (hcp0 : prog.fnProtos "HashByteHROLLING_FAST" = some ((Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashByteHROLLING_FAST" (Brotli.Proof.Inferred.BackwardReferences.HashByteHROLLING_FAST_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashRollingFunctionInitialHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_HashRollingFunctionInitialHROLLING_FAST (HashRollingFunctionInitialHROLLING_FAST_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH35`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashTypeLengthH3`, `HashTypeLengthHROLLING_FAST`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH35_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH35.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH35.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH35.retTy rv⌝

theorem HashTypeLengthH35_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashTypeLengthH35" ++ prog.globalEnv).lookup "HashTypeLengthH3" = none)
    (hce0 : enumConst? prog.tags "HashTypeLengthH3" = none)
    (hcp0 : prog.fnProtos "HashTypeLengthH3" = some ((Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH3_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH3_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH3_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashTypeLengthH3" (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH3_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "HashTypeLengthH35" ++ prog.globalEnv).lookup "HashTypeLengthHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "HashTypeLengthHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "HashTypeLengthHROLLING_FAST" = some ((Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HashTypeLengthHROLLING_FAST" (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashTypeLengthH35" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH35 (HashTypeLengthH35_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH55`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashTypeLengthH54`, `HashTypeLengthHROLLING_FAST`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH55_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH55.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH55.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH55.retTy rv⌝

theorem HashTypeLengthH55_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashTypeLengthH55" ++ prog.globalEnv).lookup "HashTypeLengthH54" = none)
    (hce0 : enumConst? prog.tags "HashTypeLengthH54" = none)
    (hcp0 : prog.fnProtos "HashTypeLengthH54" = some ((Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH54_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH54_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH54_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashTypeLengthH54" (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH54_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "HashTypeLengthH55" ++ prog.globalEnv).lookup "HashTypeLengthHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "HashTypeLengthHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "HashTypeLengthHROLLING_FAST" = some ((Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HashTypeLengthHROLLING_FAST" (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_FAST_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashTypeLengthH55" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH55 (HashTypeLengthH55_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH65`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `HashTypeLengthH6`, `HashTypeLengthHROLLING`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH65_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH65.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH65.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH65.retTy rv⌝

theorem HashTypeLengthH65_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "HashTypeLengthH65" ++ prog.globalEnv).lookup "HashTypeLengthH6" = none)
    (hce0 : enumConst? prog.tags "HashTypeLengthH6" = none)
    (hcp0 : prog.fnProtos "HashTypeLengthH6" = some ((Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH6_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH6_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH6_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HashTypeLengthH6" (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthH6_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "HashTypeLengthH65" ++ prog.globalEnv).lookup "HashTypeLengthHROLLING" = none)
    (hce1 : enumConst? prog.tags "HashTypeLengthHROLLING" = none)
    (hcp1 : prog.fnProtos "HashTypeLengthHROLLING" = some ((Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HashTypeLengthHROLLING" (Brotli.Proof.Inferred.BackwardReferences.HashTypeLengthHROLLING_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "HashTypeLengthH65" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH65 (HashTypeLengthH65_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitInsertCommand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `GetLengthCode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitInsertCommand_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_InitInsertCommand.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_InitInsertCommand.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 14 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 14) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) ∗
    P0 g.2.2.2 [Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 12) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_InitInsertCommand.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 14) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))

theorem InitInsertCommand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "InitInsertCommand" ++ prog.globalEnv).lookup "GetLengthCode" = none)
    (hce0 : enumConst? prog.tags "GetLengthCode" = none)
    (hcp0 : prog.fnProtos "GetLengthCode" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "GetLengthCode" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Command") "insert_len_" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Command") "copy_len_" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Command") "dist_extra_" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Command") "dist_prefix_" = some (14, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "Command") "cmd_prefix_" = some (12, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "InitInsertCommand" Brotli.BackwardReferences.sourceTU_fn_InitInsertCommand (InitInsertCommand_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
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

/-- `PrepareDistanceCacheH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH40_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH40.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 4)]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH40.retTy rv⌝

theorem PrepareDistanceCacheH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH40" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0)) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH40" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH40 (PrepareDistanceCacheH40_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH41_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH41.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 10)]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH41.retTy rv⌝

theorem PrepareDistanceCacheH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH41" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0)) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH41" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH41 (PrepareDistanceCacheH41_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH42_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH42.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 16)]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH42.retTy rv⌝

theorem PrepareDistanceCacheH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH42" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0)) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH42" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH42 (PrepareDistanceCacheH42_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PrepareDistanceCacheH5_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH5.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH5.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH5.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1)

theorem PrepareDistanceCacheH5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH5" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "H5") "num_last_distances_to_check_" = some (28, (.int .i32))) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH5" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH5 (PrepareDistanceCacheH5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH58`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PrepareDistanceCacheH58_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH58.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH58.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH58.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1)

theorem PrepareDistanceCacheH58_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH58" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "H58") "num_last_distances_to_check_" = some (28, (.int .i32))) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH58" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH58 (PrepareDistanceCacheH58_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH59`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PrepareDistanceCacheH59_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH59.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH59.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH59.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1)

theorem PrepareDistanceCacheH59_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH59" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "H59") "num_last_distances_to_check_" = some (28, (.int .i32))) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH59" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH59 (PrepareDistanceCacheH59_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PrepareDistanceCacheH6_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH6.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH6.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH6.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1)

theorem PrepareDistanceCacheH6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH6" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "H6") "num_last_distances_to_check_" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH6" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH6 (PrepareDistanceCacheH6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH68`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `PrepareDistanceCache`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PrepareDistanceCacheH68_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH68.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH68.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH68.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1)

theorem PrepareDistanceCacheH68_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "PrepareDistanceCacheH68" ++ prog.globalEnv).lookup "PrepareDistanceCache" = none)
    (hce0 : enumConst? prog.tags "PrepareDistanceCache" = none)
    (hcp0 : prog.fnProtos "PrepareDistanceCache" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "PrepareDistanceCache" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.int .i32))), (.const_ (.int .i32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "H68") "num_last_distances_to_check_" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH68" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH68 (PrepareDistanceCacheH68_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SanitizeParams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `brotli_min_int`, `brotli_max_int`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SanitizeParams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_SanitizeParams.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_SanitizeParams.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 36 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 4) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 36) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_SanitizeParams.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32)

theorem SanitizeParams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "SanitizeParams" ++ prog.globalEnv).lookup "brotli_min_int" = none)
    (hce0 : enumConst? prog.tags "brotli_min_int" = none)
    (hcp0 : prog.fnProtos "brotli_min_int" = some ((Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "brotli_min_int" (Brotli.Proof.Inferred.Dictionary.brotli_min_int_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "SanitizeParams" ++ prog.globalEnv).lookup "brotli_max_int" = none)
    (hce1 : enumConst? prog.tags "brotli_max_int" = none)
    (hcp1 : prog.fnProtos "brotli_max_int" = some ((Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "brotli_max_int" (Brotli.Proof.Inferred.Dictionary.brotli_max_int_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "quality" = some (4, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "large_window" = some (36, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "lgwin" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "SanitizeParams" Brotli.BackwardReferences.sourceTU_fn_SanitizeParams (SanitizeParams_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StitchToPreviousBlockH35`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `StitchToPreviousBlockH3`, `StitchToPreviousBlockHROLLING_FAST`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StitchToPreviousBlockH35_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH35.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH35.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH35.retTy rv⌝

theorem StitchToPreviousBlockH35_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "StitchToPreviousBlockH35" ++ prog.globalEnv).lookup "StitchToPreviousBlockH3" = none)
    (hce0 : enumConst? prog.tags "StitchToPreviousBlockH3" = none)
    (hcp0 : prog.fnProtos "StitchToPreviousBlockH3" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "StitchToPreviousBlockH3" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H3" (.structTy "H3")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "StitchToPreviousBlockH35" ++ prog.globalEnv).lookup "StitchToPreviousBlockHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "StitchToPreviousBlockHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "StitchToPreviousBlockHROLLING_FAST" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "StitchToPreviousBlockHROLLING_FAST" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "H35") "ha" = some (0, (.typedef "H3" (.structTy "H3"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "H35") "hb" = some (16, (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))) :
    PCMBodyValid prog cfg ext n "StitchToPreviousBlockH35" Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH35 (StitchToPreviousBlockH35_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, _x4, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StitchToPreviousBlockH55`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `StitchToPreviousBlockH54`, `StitchToPreviousBlockHROLLING_FAST`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StitchToPreviousBlockH55_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH55.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH55.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH55.retTy rv⌝

theorem StitchToPreviousBlockH55_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "StitchToPreviousBlockH55" ++ prog.globalEnv).lookup "StitchToPreviousBlockH54" = none)
    (hce0 : enumConst? prog.tags "StitchToPreviousBlockH54" = none)
    (hcp0 : prog.fnProtos "StitchToPreviousBlockH54" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "StitchToPreviousBlockH54" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H54" (.structTy "H54")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "StitchToPreviousBlockH55" ++ prog.globalEnv).lookup "StitchToPreviousBlockHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "StitchToPreviousBlockHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "StitchToPreviousBlockHROLLING_FAST" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "StitchToPreviousBlockHROLLING_FAST" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "H55") "ha" = some (0, (.typedef "H54" (.structTy "H54"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "H55") "hb" = some (16, (.typedef "HROLLING_FAST" (.structTy "HROLLING_FAST")))) :
    PCMBodyValid prog cfg ext n "StitchToPreviousBlockH55" Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH55 (StitchToPreviousBlockH55_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, _x4, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StitchToPreviousBlockH65`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `StitchToPreviousBlockH6`, `StitchToPreviousBlockHROLLING`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StitchToPreviousBlockH65_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH65.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH65.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 64) : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH65.retTy rv⌝

theorem StitchToPreviousBlockH65_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "StitchToPreviousBlockH65" ++ prog.globalEnv).lookup "StitchToPreviousBlockH6" = none)
    (hce0 : enumConst? prog.tags "StitchToPreviousBlockH6" = none)
    (hcp0 : prog.fnProtos "StitchToPreviousBlockH6" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "StitchToPreviousBlockH6" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "H6" (.structTy "H6")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "StitchToPreviousBlockH65" ++ prog.globalEnv).lookup "StitchToPreviousBlockHROLLING" = none)
    (hce1 : enumConst? prog.tags "StitchToPreviousBlockHROLLING" = none)
    (hcp1 : prog.fnProtos "StitchToPreviousBlockHROLLING" = some ((PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "StitchToPreviousBlockHROLLING" (PCMFnSpec.handed [(.typedef "restrict" (.ptr (.typedef "HROLLING" (.structTy "HROLLING")))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "H65") "ha" = some (0, (.typedef "H6" (.structTy "H6"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "H65") "hb" = some (64, (.typedef "HROLLING" (.structTy "HROLLING")))) :
    PCMBodyValid prog cfg ext n "StitchToPreviousBlockH65" Brotli.BackwardReferences.sourceTU_fn_StitchToPreviousBlockH65 (StitchToPreviousBlockH65_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, _x4, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH35`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `StoreLookaheadH3`, `StoreLookaheadHROLLING_FAST`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH35_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH35.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH35.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH35.retTy rv⌝

theorem StoreLookaheadH35_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "StoreLookaheadH35" ++ prog.globalEnv).lookup "StoreLookaheadH3" = none)
    (hce0 : enumConst? prog.tags "StoreLookaheadH3" = none)
    (hcp0 : prog.fnProtos "StoreLookaheadH3" = some ((Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH3_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH3_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH3_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "StoreLookaheadH3" (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH3_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "StoreLookaheadH35" ++ prog.globalEnv).lookup "StoreLookaheadHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "StoreLookaheadHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "StoreLookaheadHROLLING_FAST" = some ((Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "StoreLookaheadHROLLING_FAST" (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "StoreLookaheadH35" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH35 (StoreLookaheadH35_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH55`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `StoreLookaheadH54`, `StoreLookaheadHROLLING_FAST`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH55_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH55.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH55.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH55.retTy rv⌝

theorem StoreLookaheadH55_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "StoreLookaheadH55" ++ prog.globalEnv).lookup "StoreLookaheadH54" = none)
    (hce0 : enumConst? prog.tags "StoreLookaheadH54" = none)
    (hcp0 : prog.fnProtos "StoreLookaheadH54" = some ((Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH54_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH54_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH54_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "StoreLookaheadH54" (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH54_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "StoreLookaheadH55" ++ prog.globalEnv).lookup "StoreLookaheadHROLLING_FAST" = none)
    (hce1 : enumConst? prog.tags "StoreLookaheadHROLLING_FAST" = none)
    (hcp1 : prog.fnProtos "StoreLookaheadHROLLING_FAST" = some ((Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "StoreLookaheadHROLLING_FAST" (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_FAST_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "StoreLookaheadH55" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH55 (StoreLookaheadH55_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH65`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `StoreLookaheadH6`, `StoreLookaheadHROLLING`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH65_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH65.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH65.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH65.retTy rv⌝

theorem StoreLookaheadH65_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "StoreLookaheadH65" ++ prog.globalEnv).lookup "StoreLookaheadH6" = none)
    (hce0 : enumConst? prog.tags "StoreLookaheadH6" = none)
    (hcp0 : prog.fnProtos "StoreLookaheadH6" = some ((Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH6_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH6_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH6_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "StoreLookaheadH6" (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadH6_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "StoreLookaheadH65" ++ prog.globalEnv).lookup "StoreLookaheadHROLLING" = none)
    (hce1 : enumConst? prog.tags "StoreLookaheadHROLLING" = none)
    (hcp1 : prog.fnProtos "StoreLookaheadHROLLING" = some ((Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "StoreLookaheadHROLLING" (Brotli.Proof.Inferred.BackwardReferences.StoreLookaheadHROLLING_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "StoreLookaheadH65" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH65 (StoreLookaheadH65_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

end Brotli.Proof.Inferred2.BackwardReferences
