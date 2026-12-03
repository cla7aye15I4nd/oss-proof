import Zstd.Code.lib.dictBuilder.«fastcover.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/dictBuilder/fastcover.c`: bodies that call functions

`FASTCOVER_ctx_destroy`, `FASTCOVER_hashPtrToIndex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Zstd/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred2.Fastcover

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FASTCOVER_ctx_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def FASTCOVER_ctx_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Fastcover.sourceTU_fn_FASTCOVER_ctx_destroy.params.map (·.ty)
  retTy := Zstd.Fastcover.sourceTU_fn_FASTCOVER_ctx_destroy.retTy
  ghost := BlockId × Nat × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.ptr (.typedef "size_t" (.int .u64))) g.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 56) (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1] ∗
    P0 g.2.2.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.Fastcover.sourceTU_fn_FASTCOVER_ctx_destroy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "size_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))

theorem FASTCOVER_ctx_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FASTCOVER_ctx_destroy" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("nbDmers", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("f", (.int .u32)), ("accelParams", (.typedef "FASTCOVER_accel_t" (.anonStruct [("finalize", (.int .u32)), ("skip", (.int .u32))]))), ("displayLevel", (.int .i32))]) "freqs" = some (56, (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("nbDmers", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("f", (.int .u32)), ("accelParams", (.typedef "FASTCOVER_accel_t" (.anonStruct [("finalize", (.int .u32)), ("skip", (.int .u32))]))), ("displayLevel", (.int .i32))]) "offsets" = some (8, (.ptr (.typedef "size_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "FASTCOVER_ctx_destroy" Zstd.Fastcover.sourceTU_fn_FASTCOVER_ctx_destroy (FASTCOVER_ctx_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FASTCOVER_hashPtrToIndex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_hash6Ptr`, `ZSTD_hash8Ptr`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FASTCOVER_hashPtrToIndex_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Fastcover.sourceTU_fn_FASTCOVER_hashPtrToIndex.params.map (·.ty)
  retTy := Zstd.Fastcover.sourceTU_fn_FASTCOVER_hashPtrToIndex.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Fastcover.sourceTU_fn_FASTCOVER_hashPtrToIndex.retTy rv⌝

theorem FASTCOVER_hashPtrToIndex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FASTCOVER_hashPtrToIndex" ++ prog.globalEnv).lookup "ZSTD_hash6Ptr" = none)
    (hce0 : enumConst? prog.tags "ZSTD_hash6Ptr" = none)
    (hcp0 : prog.fnProtos "ZSTD_hash6Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash6Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "FASTCOVER_hashPtrToIndex" ++ prog.globalEnv).lookup "ZSTD_hash8Ptr" = none)
    (hce1 : enumConst? prog.tags "ZSTD_hash8Ptr" = none)
    (hcp1 : prog.fnProtos "ZSTD_hash8Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash8Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1)) :
    PCMBodyValid prog cfg ext n "FASTCOVER_hashPtrToIndex" Zstd.Fastcover.sourceTU_fn_FASTCOVER_hashPtrToIndex (FASTCOVER_hashPtrToIndex_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Zstd.Proof.Inferred2.Fastcover
