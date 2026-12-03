import Brotli.Code.c.enc.«backward_references_hq.c»
import Brotli.Proof.Inferred.BackwardReferencesHq
import Brotli.Proof.Inferred.Dictionary
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/backward_references_hq.c`: bodies that call functions

`CleanupZopfliCostModel`, `StartPosQueueSize`, `ZopfliNodeCommandLength`,
`ZopfliNodeDistanceCode`, `ZopfliNodeLengthCode`.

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

namespace Brotli.Proof.Inferred2.BackwardReferencesHq

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CleanupZopfliCostModel`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CleanupZopfliCostModel_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BackwardReferencesHq.sourceTU_fn_CleanupZopfliCostModel.params.map (·.ty)
  retTy := Brotli.BackwardReferencesHq.sourceTU_fn_CleanupZopfliCostModel.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 2832 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 2816) (.ptr (.flt .f32)) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 2832) (.ptr (.flt .f32)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferencesHq.sourceTU_fn_CleanupZopfliCostModel.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 2816) (.ptr (.flt .f32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 2832) (.ptr (.flt .f32))

theorem CleanupZopfliCostModel_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "CleanupZopfliCostModel" ++ prog.globalEnv).lookup "BrotliFree" = none)
    (hce0 : enumConst? prog.tags "BrotliFree" = none)
    (hcp0 : prog.fnProtos "BrotliFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZopfliCostModel") "literal_costs_" = some (2832, (.ptr (.flt .f32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZopfliCostModel") "cost_dist_" = some (2816, (.ptr (.flt .f32)))) :
    PCMBodyValid prog cfg ext n "CleanupZopfliCostModel" Brotli.BackwardReferencesHq.sourceTU_fn_CleanupZopfliCostModel (CleanupZopfliCostModel_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v1, v0, gc0, gc1⟩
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

/-- `StartPosQueueSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `brotli_min_size_t`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def StartPosQueueSize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferencesHq.sourceTU_fn_StartPosQueueSize.params.map (·.ty)
  retTy := Brotli.BackwardReferencesHq.sourceTU_fn_StartPosQueueSize.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferencesHq.sourceTU_fn_StartPosQueueSize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem StartPosQueueSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "StartPosQueueSize" ++ prog.globalEnv).lookup "brotli_min_size_t" = none)
    (hce0 : enumConst? prog.tags "brotli_min_size_t" = none)
    (hcp0 : prog.fnProtos "brotli_min_size_t" = some ((Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "brotli_min_size_t" (Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "StartPosQueue") "idx_" = some (256, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "StartPosQueueSize" Brotli.BackwardReferencesHq.sourceTU_fn_StartPosQueueSize (StartPosQueueSize_inferred_spec prog.tags) := by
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

/-- `ZopfliNodeCommandLength`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZopfliNodeCopyLength`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZopfliNodeCommandLength_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeCommandLength.params.map (·.ty)
  retTy := Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeCommandLength.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeCommandLength.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)

theorem ZopfliNodeCommandLength_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZopfliNodeCommandLength" ++ prog.globalEnv).lookup "ZopfliNodeCopyLength" = none)
    (hce0 : enumConst? prog.tags "ZopfliNodeCopyLength" = none)
    (hcp0 : prog.fnProtos "ZopfliNodeCopyLength" = some ((Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZopfliNodeCopyLength" (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZopfliNode") "dcode_insert_length" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ZopfliNodeCommandLength" Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeCommandLength (ZopfliNodeCommandLength_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ZopfliNodeDistanceCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZopfliNodeCopyDistance`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZopfliNodeDistanceCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeDistanceCode.params.map (·.ty)
  retTy := Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeDistanceCode.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeDistanceCode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)

theorem ZopfliNodeDistanceCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZopfliNodeDistanceCode" ++ prog.globalEnv).lookup "ZopfliNodeCopyDistance" = none)
    (hce0 : enumConst? prog.tags "ZopfliNodeCopyDistance" = none)
    (hcp0 : prog.fnProtos "ZopfliNodeCopyDistance" = some ((Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyDistance_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyDistance_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyDistance_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZopfliNodeCopyDistance" (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyDistance_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZopfliNode") "dcode_insert_length" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ZopfliNodeDistanceCode" Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeDistanceCode (ZopfliNodeDistanceCode_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZopfliNodeLengthCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZopfliNodeCopyLength`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZopfliNodeLengthCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeLengthCode.params.map (·.ty)
  retTy := Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeLengthCode.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeLengthCode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem ZopfliNodeLengthCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZopfliNodeLengthCode" ++ prog.globalEnv).lookup "ZopfliNodeCopyLength" = none)
    (hce0 : enumConst? prog.tags "ZopfliNodeCopyLength" = none)
    (hcp0 : prog.fnProtos "ZopfliNodeCopyLength" = some ((Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZopfliNodeCopyLength" (Brotli.Proof.Inferred.BackwardReferencesHq.ZopfliNodeCopyLength_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZopfliNode") "length" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ZopfliNodeLengthCode" Brotli.BackwardReferencesHq.sourceTU_fn_ZopfliNodeLengthCode (ZopfliNodeLengthCode_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred2.BackwardReferencesHq
