import Brotli.Code.c.enc.«encode.c»
import Brotli.Proof.Inferred.Encode
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/encode.c`: bodies that call functions

`BrotliEncoderCleanupParams`, `BrotliEncoderDestroyInstance`, `BrotliEncoderIsFinished`,
`InitCommandPrefixCodes`, `RingBufferFree`, `UpdateLastProcessedPos`, `UpdateSizeHint`.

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

namespace Brotli.Proof.Inferred2.Encode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliEncoderCleanupParams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCleanupSharedEncoderDictionary`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliEncoderCleanupParams_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_BrotliEncoderCleanupParams.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_BrotliEncoderCleanupParams.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 80) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_BrotliEncoderCleanupParams.retTy rv⌝

theorem BrotliEncoderCleanupParams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliEncoderCleanupParams" ++ prog.globalEnv).lookup "BrotliCleanupSharedEncoderDictionary" = none)
    (hce0 : enumConst? prog.tags "BrotliCleanupSharedEncoderDictionary" = none)
    (hcp0 : prog.fnProtos "BrotliCleanupSharedEncoderDictionary" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "SharedEncoderDictionary" (.structTy "SharedEncoderDictionary")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "SharedEncoderDictionary" (.structTy "SharedEncoderDictionary")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "SharedEncoderDictionary" (.structTy "SharedEncoderDictionary")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCleanupSharedEncoderDictionary" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr (.typedef "SharedEncoderDictionary" (.structTy "SharedEncoderDictionary")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "dictionary" = some (80, (.typedef "SharedEncoderDictionary" (.structTy "SharedEncoderDictionary")))) :
    PCMBodyValid prog cfg ext n "BrotliEncoderCleanupParams" Brotli.Encode.sourceTU_fn_BrotliEncoderCleanupParams (BrotliEncoderCleanupParams_inferred_spec prog.tags P0) := by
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

/-- `BrotliEncoderDestroyInstance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliEncoderCleanupState`, `BrotliBootstrapFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliEncoderDestroyInstance_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_BrotliEncoderDestroyInstance.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_BrotliEncoderDestroyInstance.retTy
  ghost := BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 2328) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_BrotliEncoderDestroyInstance.retTy rv⌝

theorem BrotliEncoderDestroyInstance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliEncoderDestroyInstance" ++ prog.globalEnv).lookup "BrotliEncoderCleanupState" = none)
    (hce0 : enumConst? prog.tags "BrotliEncoderCleanupState" = none)
    (hcp0 : prog.fnProtos "BrotliEncoderCleanupState" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliEncoderStateInternal" (.structTy "BrotliEncoderStateStruct")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliEncoderStateInternal" (.structTy "BrotliEncoderStateStruct")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliEncoderStateInternal" (.structTy "BrotliEncoderStateStruct")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliEncoderCleanupState" (PCMFnSpec.handed [(.ptr (.typedef "BrotliEncoderStateInternal" (.structTy "BrotliEncoderStateStruct")))] false .void P0))
    (hcl1 : (prog.fnStatics "BrotliEncoderDestroyInstance" ++ prog.globalEnv).lookup "BrotliBootstrapFree" = none)
    (hce1 : enumConst? prog.tags "BrotliBootstrapFree" = none)
    (hcp1 : prog.fnProtos "BrotliBootstrapFree" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BrotliBootstrapFree" (PCMFnSpec.handed [(.ptr .void), (.ptr (.typedef "MemoryManager" (.structTy "MemoryManager")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "memory_manager_" = some (2328, (.typedef "MemoryManager" (.structTy "MemoryManager")))) :
    PCMBodyValid prog cfg ext n "BrotliEncoderDestroyInstance" Brotli.Encode.sourceTU_fn_BrotliEncoderDestroyInstance (BrotliEncoderDestroyInstance_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliEncoderIsFinished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BrotliEncoderHasMoreOutput`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliEncoderIsFinished_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_BrotliEncoderIsFinished.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_BrotliEncoderIsFinished.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 7908 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 7872) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7908) g.2.2.1 (.typedef "BrotliEncoderStreamState" (.enumTy "BrotliEncoderStreamState" true)) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_BrotliEncoderIsFinished.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 7872) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 7908) g.2.2.1 (.typedef "BrotliEncoderStreamState" (.enumTy "BrotliEncoderStreamState" true)) (.int .u32 g.2.2.2.2)

theorem BrotliEncoderIsFinished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BrotliEncoderIsFinished" ++ prog.globalEnv).lookup "BrotliEncoderHasMoreOutput" = none)
    (hce0 : enumConst? prog.tags "BrotliEncoderHasMoreOutput" = none)
    (hcp0 : prog.fnProtos "BrotliEncoderHasMoreOutput" = some ((Brotli.Proof.Inferred.Encode.BrotliEncoderHasMoreOutput_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Encode.BrotliEncoderHasMoreOutput_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Encode.BrotliEncoderHasMoreOutput_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliEncoderHasMoreOutput" (Brotli.Proof.Inferred.Encode.BrotliEncoderHasMoreOutput_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "stream_state_" = some (7908, (.typedef "BrotliEncoderStreamState" (.enumTy "BrotliEncoderStreamState" true))))
    (hen0 : enumConst? prog.tags "BROTLI_STREAM_FINISHED" = some 2)
    (hgl0 : (prog.fnStatics "BrotliEncoderIsFinished" ++ prog.globalEnv).lookup "BROTLI_STREAM_FINISHED" = none) :
    PCMBodyValid prog cfg ext n "BrotliEncoderIsFinished" Brotli.Encode.sourceTU_fn_BrotliEncoderIsFinished (BrotliEncoderIsFinished_inferred_spec prog.tags) := by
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

/-- `InitCommandPrefixCodes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitCommandPrefixCodes_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_InitCommandPrefixCodes.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_InitCommandPrefixCodes.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2176 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2176) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags b4 0 g.2.2.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 768) : Int)), Val.ptr b1 0,  Val.int IntKind.u64 (BitVec.ofNat 64 (128 * IntKind.u8.bytes))] ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 896) : Int)), Val.ptr b2 0,  Val.int IntKind.u64 (BitVec.ofNat 64 (128 * IntKind.u16.bytes))] ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1664) : Int)), Val.ptr b3 0,  Val.int IntKind.u64 (BitVec.ofNat 64 (57 * IntKind.u8.bytes))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_InitCommandPrefixCodes.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2176) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags b4 0 g.2.2.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2.2.2.1)

theorem InitCommandPrefixCodes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "InitCommandPrefixCodes" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce0 : enumConst? prog.tags "memcpy" = none)
    (hcp0 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliOnePassArena") "cmd_depth" = some (768, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 128))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliOnePassArena") "cmd_bits" = some (896, (.array (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (some 128))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliOnePassArena") "cmd_code" = some (1664, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 512))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliOnePassArena") "cmd_code_numbits" = some (2176, (.typedef "size_t" (.int .u64))))
    (hgv1 : (prog.fnStatics "InitCommandPrefixCodes" ++ prog.globalEnv).lookup "kDefaultCommandDepths" = some (b1, (.array (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 128))))
    (hgv2 : (prog.fnStatics "InitCommandPrefixCodes" ++ prog.globalEnv).lookup "kDefaultCommandBits" = some (b2, (.array (.const_ (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) (some 128))))
    (hgv3 : (prog.fnStatics "InitCommandPrefixCodes" ++ prog.globalEnv).lookup "kDefaultCommandCode" = some (b3, (.array (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 57))))
    (hgv4 : (prog.fnStatics "InitCommandPrefixCodes" ++ prog.globalEnv).lookup "kDefaultCommandCodeNumBits" = some (b4, (.const_ (.typedef "size_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "InitCommandPrefixCodes" Brotli.Encode.sourceTU_fn_InitCommandPrefixCodes (InitCommandPrefixCodes_inferred_spec prog.tags b1 b2 b3 b4 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RingBufferFree`: footprint inferred by `pcm_infer_fn`.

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
def RingBufferFree_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_RingBufferFree.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_RingBufferFree.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_RingBufferFree.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))

theorem RingBufferFree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RingBufferFree" ++ prog.globalEnv).lookup "BrotliFree" = none)
    (hce0 : enumConst? prog.tags "BrotliFree" = none)
    (hcp0 : prog.fnProtos "BrotliFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "RingBuffer") "data_" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "RingBufferFree" Brotli.Encode.sourceTU_fn_RingBufferFree (RingBufferFree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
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

/-- `UpdateLastProcessedPos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `WrapPosition`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UpdateLastProcessedPos_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_UpdateLastProcessedPos.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_UpdateLastProcessedPos.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2448 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2352) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 2448) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_UpdateLastProcessedPos.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2352) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 2448) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem UpdateLastProcessedPos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "UpdateLastProcessedPos" ++ prog.globalEnv).lookup "WrapPosition" = none)
    (hce0 : enumConst? prog.tags "WrapPosition" = none)
    (hcp0 : prog.fnProtos "WrapPosition" = some ((Brotli.Proof.Inferred.Encode.WrapPosition_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Encode.WrapPosition_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Encode.WrapPosition_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "WrapPosition" (Brotli.Proof.Inferred.Encode.WrapPosition_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "last_processed_pos_" = some (2448, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "input_pos_" = some (2352, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "UpdateLastProcessedPos" Brotli.Encode.sourceTU_fn_UpdateLastProcessedPos (UpdateLastProcessedPos_inferred_spec prog.tags) := by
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

/-- `UpdateSizeHint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `UnprocessedInputSize`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UpdateSizeHint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_UpdateSizeHint.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_UpdateSizeHint.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 2448 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2352) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2448) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_UpdateSizeHint.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.1 (g.2.1 + 2352) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2448) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2)

theorem UpdateSizeHint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "UpdateSizeHint" ++ prog.globalEnv).lookup "UnprocessedInputSize" = none)
    (hce0 : enumConst? prog.tags "UnprocessedInputSize" = none)
    (hcp0 : prog.fnProtos "UnprocessedInputSize" = some ((Brotli.Proof.Inferred.Encode.UnprocessedInputSize_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Encode.UnprocessedInputSize_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Encode.UnprocessedInputSize_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "UnprocessedInputSize" (Brotli.Proof.Inferred.Encode.UnprocessedInputSize_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "params" = some (0, (.typedef "BrotliEncoderParams" (.structTy "BrotliEncoderParams"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "size_hint" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "UpdateSizeHint" Brotli.Encode.sourceTU_fn_UpdateSizeHint (UpdateSizeHint_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred2.Encode
