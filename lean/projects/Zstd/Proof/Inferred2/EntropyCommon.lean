import Zstd.Code.lib.common.«entropy_common.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/common/entropy_common.c`: bodies that call functions

`BIT_readBits`, `BIT_readBitsFast`, `ERR_getErrorCode`, `FSE_flushCState`, `FSE_getErrorName`,
`FSE_isError`, `FSE_readNCount`, `FSE_readNCount_bmi2`, `FSE_readNCount_body_bmi2`,
`FSE_readNCount_body_default`, `HUF_getErrorName`, `HUF_isError`, `HUF_readStats_body_bmi2`,
`HUF_readStats_body_default`, `HUF_readStats_wksp`, `MEM_readLE24`, `MEM_writeLE24`,
`ZSTD_highbit32`.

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

namespace Zstd.Proof.Inferred2.EntropyCommon

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIT_readBits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BIT_lookBits`, `BIT_skipBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIT_readBits_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_BIT_readBits.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_BIT_readBits.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_BIT_readBits.retTy rv⌝

theorem BIT_readBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BIT_readBits" ++ prog.globalEnv).lookup "BIT_lookBits" = none)
    (hce0 : enumConst? prog.tags "BIT_lookBits" = none)
    (hcp0 : prog.fnProtos "BIT_lookBits" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIT_lookBits" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0))
    (hcl1 : (prog.fnStatics "BIT_readBits" ++ prog.globalEnv).lookup "BIT_skipBits" = none)
    (hce1 : enumConst? prog.tags "BIT_skipBits" = none)
    (hcp1 : prog.fnProtos "BIT_skipBits" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BIT_skipBits" (PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1)) :
    PCMBodyValid prog cfg ext n "BIT_readBits" Zstd.EntropyCommon.sourceTU_fn_BIT_readBits (BIT_readBits_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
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

/-- `BIT_readBitsFast`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BIT_lookBitsFast`, `BIT_skipBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIT_readBitsFast_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_BIT_readBitsFast.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_BIT_readBitsFast.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_BIT_readBitsFast.retTy rv⌝

theorem BIT_readBitsFast_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BIT_readBitsFast" ++ prog.globalEnv).lookup "BIT_lookBitsFast" = none)
    (hce0 : enumConst? prog.tags "BIT_lookBitsFast" = none)
    (hcp0 : prog.fnProtos "BIT_lookBitsFast" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIT_lookBitsFast" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))])))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))) P0))
    (hcl1 : (prog.fnStatics "BIT_readBitsFast" ++ prog.globalEnv).lookup "BIT_skipBits" = none)
    (hce1 : enumConst? prog.tags "BIT_skipBits" = none)
    (hcp1 : prog.fnProtos "BIT_skipBits" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BIT_skipBits" (PCMFnSpec.handed [(.ptr (.typedef "BIT_DStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false .void P1)) :
    PCMBodyValid prog cfg ext n "BIT_readBitsFast" Zstd.EntropyCommon.sourceTU_fn_BIT_readBitsFast (BIT_readBitsFast_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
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

/-- `ERR_getErrorCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ERR_isError`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_getErrorCode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_ERR_getErrorCode.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_ERR_getErrorCode.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_ERR_getErrorCode.retTy rv⌝

theorem ERR_getErrorCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ERR_getErrorCode" ++ prog.globalEnv).lookup "ERR_isError" = none)
    (hce0 : enumConst? prog.tags "ERR_isError" = none)
    (hcp0 : prog.fnProtos "ERR_isError" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_isError" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "ERR_getErrorCode" Zstd.EntropyCommon.sourceTU_fn_ERR_getErrorCode (ERR_getErrorCode_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_flushCState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BIT_addBits`, `BIT_flushBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def FSE_flushCState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_flushCState.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_flushCState.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "ptrdiff_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.i64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))),  Val.int IntKind.u32 g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_flushCState.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "ptrdiff_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1)

theorem FSE_flushCState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_flushCState" ++ prog.globalEnv).lookup "BIT_addBits" = none)
    (hce0 : enumConst? prog.tags "BIT_addBits" = none)
    (hcp0 : prog.fnProtos "BIT_addBits" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))]))), (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))), (.int .u32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))]))), (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))), (.int .u32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))]))), (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))), (.int .u32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIT_addBits" (PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))]))), (.typedef "BitContainerType" (.typedef "size_t" (.int .u64))), (.int .u32)] false .void P0))
    (hcl1 : (prog.fnStatics "FSE_flushCState" ++ prog.globalEnv).lookup "BIT_flushBits" = none)
    (hce1 : enumConst? prog.tags "BIT_flushBits" = none)
    (hcp1 : prog.fnProtos "BIT_flushBits" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))])))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))])))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))])))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BIT_flushBits" (PCMFnSpec.handed [(.ptr (.typedef "BIT_CStream_t" (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitPos", (.int .u32)), ("startPtr", (.ptr (.int .i8))), ("ptr", (.ptr (.int .i8))), ("endPtr", (.ptr (.int .i8)))])))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("value", (.typedef "ptrdiff_t" (.int .i64))), ("stateTable", (.ptr (.const_ .void))), ("symbolTT", (.ptr (.const_ .void))), ("stateLog", (.int .u32))]) "value" = some (0, (.typedef "ptrdiff_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("value", (.typedef "ptrdiff_t" (.int .i64))), ("stateTable", (.ptr (.const_ .void))), ("symbolTT", (.ptr (.const_ .void))), ("stateLog", (.int .u32))]) "stateLog" = some (24, (.int .u32))) :
    PCMBodyValid prog cfg ext n "FSE_flushCState" Zstd.EntropyCommon.sourceTU_fn_FSE_flushCState (FSE_flushCState_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1⟩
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

/-- `FSE_getErrorName`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ERR_getErrorName`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_getErrorName_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_getErrorName.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_getErrorName.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_getErrorName.retTy rv⌝

theorem FSE_getErrorName_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_getErrorName" ++ prog.globalEnv).lookup "ERR_getErrorName" = none)
    (hce0 : enumConst? prog.tags "ERR_getErrorName" = none)
    (hcp0 : prog.fnProtos "ERR_getErrorName" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_getErrorName" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0)) :
    PCMBodyValid prog cfg ext n "FSE_getErrorName" Zstd.EntropyCommon.sourceTU_fn_FSE_getErrorName (FSE_getErrorName_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_isError`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ERR_isError`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_isError_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_isError.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_isError.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_isError.retTy rv⌝

theorem FSE_isError_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_isError" ++ prog.globalEnv).lookup "ERR_isError" = none)
    (hce0 : enumConst? prog.tags "ERR_isError" = none)
    (hcp0 : prog.fnProtos "ERR_isError" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_isError" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "FSE_isError" Zstd.EntropyCommon.sourceTU_fn_FSE_isError (FSE_isError_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_readNCount`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FSE_readNCount_bmi2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_readNCount_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount.retTy rv⌝

theorem FSE_readNCount_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_readNCount" ++ prog.globalEnv).lookup "FSE_readNCount_bmi2" = none)
    (hce0 : enumConst? prog.tags "FSE_readNCount_bmi2" = none)
    (hcp0 : prog.fnProtos "FSE_readNCount_bmi2" = some ((PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FSE_readNCount_bmi2" (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "FSE_readNCount" Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount (FSE_readNCount_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_readNCount_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FSE_readNCount_body_bmi2`, `FSE_readNCount_body_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_readNCount_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_bmi2.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_bmi2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_bmi2.retTy rv⌝

theorem FSE_readNCount_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_readNCount_bmi2" ++ prog.globalEnv).lookup "FSE_readNCount_body_bmi2" = none)
    (hce0 : enumConst? prog.tags "FSE_readNCount_body_bmi2" = none)
    (hcp0 : prog.fnProtos "FSE_readNCount_body_bmi2" = some ((PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FSE_readNCount_body_bmi2" (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "FSE_readNCount_bmi2" ++ prog.globalEnv).lookup "FSE_readNCount_body_default" = none)
    (hce1 : enumConst? prog.tags "FSE_readNCount_body_default" = none)
    (hcp1 : prog.fnProtos "FSE_readNCount_body_default" = some ((PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "FSE_readNCount_body_default" (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1)) :
    PCMBodyValid prog cfg ext n "FSE_readNCount_bmi2" Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_bmi2 (FSE_readNCount_bmi2_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_readNCount_body_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FSE_readNCount_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_readNCount_body_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_bmi2.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_bmi2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_bmi2.retTy rv⌝

theorem FSE_readNCount_body_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_readNCount_body_bmi2" ++ prog.globalEnv).lookup "FSE_readNCount_body" = none)
    (hce0 : enumConst? prog.tags "FSE_readNCount_body" = none)
    (hcp0 : prog.fnProtos "FSE_readNCount_body" = some ((PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FSE_readNCount_body" (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "FSE_readNCount_body_bmi2" Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_bmi2 (FSE_readNCount_body_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_readNCount_body_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FSE_readNCount_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_readNCount_body_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_default.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_default.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_default.retTy rv⌝

theorem FSE_readNCount_body_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_readNCount_body_default" ++ prog.globalEnv).lookup "FSE_readNCount_body" = none)
    (hce0 : enumConst? prog.tags "FSE_readNCount_body" = none)
    (hcp0 : prog.fnProtos "FSE_readNCount_body" = some ((PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FSE_readNCount_body" (PCMFnSpec.handed [(.ptr (.int .i16)), (.ptr (.int .u32)), (.ptr (.int .u32)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "FSE_readNCount_body_default" Zstd.EntropyCommon.sourceTU_fn_FSE_readNCount_body_default (FSE_readNCount_body_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_getErrorName`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ERR_getErrorName`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_getErrorName_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_HUF_getErrorName.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_HUF_getErrorName.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_HUF_getErrorName.retTy rv⌝

theorem HUF_getErrorName_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_getErrorName" ++ prog.globalEnv).lookup "ERR_getErrorName" = none)
    (hce0 : enumConst? prog.tags "ERR_getErrorName" = none)
    (hcp0 : prog.fnProtos "ERR_getErrorName" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_getErrorName" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0)) :
    PCMBodyValid prog cfg ext n "HUF_getErrorName" Zstd.EntropyCommon.sourceTU_fn_HUF_getErrorName (HUF_getErrorName_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_isError`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ERR_isError`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_isError_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_HUF_isError.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_HUF_isError.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_HUF_isError.retTy rv⌝

theorem HUF_isError_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_isError" ++ prog.globalEnv).lookup "ERR_isError" = none)
    (hce0 : enumConst? prog.tags "ERR_isError" = none)
    (hcp0 : prog.fnProtos "ERR_isError" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_isError" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "HUF_isError" Zstd.EntropyCommon.sourceTU_fn_HUF_isError (HUF_isError_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_readStats_body_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_readStats_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_readStats_body_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_bmi2.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_bmi2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_bmi2.retTy rv⌝

theorem HUF_readStats_body_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_readStats_body_bmi2" ++ prog.globalEnv).lookup "HUF_readStats_body" = none)
    (hce0 : enumConst? prog.tags "HUF_readStats_body" = none)
    (hcp0 : prog.fnProtos "HUF_readStats_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_readStats_body" (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_readStats_body_bmi2" Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_bmi2 (HUF_readStats_body_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, b7, o7, _x8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha7
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_readStats_body_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_readStats_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_readStats_body_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_default.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_default.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_default.retTy rv⌝

theorem HUF_readStats_body_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_readStats_body_default" ++ prog.globalEnv).lookup "HUF_readStats_body" = none)
    (hce0 : enumConst? prog.tags "HUF_readStats_body" = none)
    (hcp0 : prog.fnProtos "HUF_readStats_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_readStats_body" (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "HUF_readStats_body_default" Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_body_default (HUF_readStats_body_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, b7, o7, _x8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha7
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_readStats_wksp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `HUF_readStats_body_bmi2`, `HUF_readStats_body_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_readStats_wksp_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_wksp.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_wksp.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_wksp.retTy rv⌝

theorem HUF_readStats_wksp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HUF_readStats_wksp" ++ prog.globalEnv).lookup "HUF_readStats_body_bmi2" = none)
    (hce0 : enumConst? prog.tags "HUF_readStats_body_bmi2" = none)
    (hcp0 : prog.fnProtos "HUF_readStats_body_bmi2" = some ((PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "HUF_readStats_body_bmi2" (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "HUF_readStats_wksp" ++ prog.globalEnv).lookup "HUF_readStats_body_default" = none)
    (hce1 : enumConst? prog.tags "HUF_readStats_body_default" = none)
    (hcp1 : prog.fnProtos "HUF_readStats_body_default" = some ((PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "HUF_readStats_body_default" (PCMFnSpec.handed [(.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr .void), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hen0 : enumConst? prog.tags "HUF_flags_bmi2" = some 1)
    (hgl0 : (prog.fnStatics "HUF_readStats_wksp" ++ prog.globalEnv).lookup "HUF_flags_bmi2" = none) :
    PCMBodyValid prog cfg ext n "HUF_readStats_wksp" Zstd.EntropyCommon.sourceTU_fn_HUF_readStats_wksp (HUF_readStats_wksp_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, b7, o7, _x8, _x9, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 _
  subst _ha0
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha7
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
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

/-- `MEM_readLE24`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `MEM_readLE16`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def MEM_readLE24_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_readLE24.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_readLE24.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_readLE24.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1)

theorem MEM_readLE24_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "MEM_readLE24" ++ prog.globalEnv).lookup "MEM_readLE16" = none)
    (hce0 : enumConst? prog.tags "MEM_readLE16" = none)
    (hcp0 : prog.fnProtos "MEM_readLE16" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_readLE16" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) P0)) :
    PCMBodyValid prog cfg ext n "MEM_readLE24" Zstd.EntropyCommon.sourceTU_fn_MEM_readLE24 (MEM_readLE24_inferred_spec prog.tags P0) := by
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

/-- `MEM_writeLE24`: footprint inferred by `pcm_infer_fn`.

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
No specification is known here for `MEM_writeLE16`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_writeLE24_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_writeLE24.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_writeLE24.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockMeta × List UInt8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (2 < g.2.2.2.2.1.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u16   (BitVec.ofInt IntKind.u16.bits (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_writeLE24.retTy rv⌝

theorem MEM_writeLE24_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "MEM_writeLE24" ++ prog.globalEnv).lookup "MEM_writeLE16" = none)
    (hce0 : enumConst? prog.tags "MEM_writeLE16" = none)
    (hcp0 : prog.fnProtos "MEM_writeLE16" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_writeLE16" (PCMFnSpec.handed [(.ptr .void), (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "MEM_writeLE24" Zstd.EntropyCommon.sourceTU_fn_MEM_writeLE24 (MEM_writeLE24_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, bi0, bs0, gc0⟩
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

/-- `ZSTD_highbit32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_countLeadingZeros32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_highbit32_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_ZSTD_highbit32.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_ZSTD_highbit32.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_ZSTD_highbit32.retTy rv⌝

theorem ZSTD_highbit32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_highbit32" ++ prog.globalEnv).lookup "ZSTD_countLeadingZeros32" = none)
    (hce0 : enumConst? prog.tags "ZSTD_countLeadingZeros32" = none)
    (hcp0 : prog.fnProtos "ZSTD_countLeadingZeros32" = some ((PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_countLeadingZeros32" (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_highbit32" Zstd.EntropyCommon.sourceTU_fn_ZSTD_highbit32 (ZSTD_highbit32_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Zstd.Proof.Inferred2.EntropyCommon
