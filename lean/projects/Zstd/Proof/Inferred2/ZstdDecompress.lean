import Zstd.Code.lib.decompress.«zstd_decompress.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/decompress/zstd_decompress.c`: bodies that call functions

`ZSTD_DCtx_loadDictionary`, `ZSTD_DCtx_loadDictionary_byReference`, `ZSTD_DCtx_refPrefix`,
`ZSTD_DCtx_setFormat`, `ZSTD_decodingBufferSize_min`, `ZSTD_decompress_usingDDict`,
`ZSTD_decompress_usingDict`, `ZSTD_findFrameCompressedSize`, `ZSTD_frameHeaderSize`,
`ZSTD_freeDStream`, `ZSTD_getDecompressedSize`, `ZSTD_getFrameHeader`, `ZSTD_initStaticDStream`,
`ZSTD_isFrame`, `ZSTD_isSkippableFrame`, `ZSTD_sizeof_DStream`.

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

namespace Zstd.Proof.Inferred2.ZstdDecompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_loadDictionary`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_DCtx_loadDictionary_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_DCtx_loadDictionary_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary.retTy rv⌝

theorem ZSTD_DCtx_loadDictionary_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_DCtx_loadDictionary" ++ prog.globalEnv).lookup "ZSTD_DCtx_loadDictionary_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_DCtx_loadDictionary_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_DCtx_loadDictionary_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_DCtx_loadDictionary_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dlm_byCopy" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_DCtx_loadDictionary" ++ prog.globalEnv).lookup "ZSTD_dlm_byCopy" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dct_auto" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_DCtx_loadDictionary" ++ prog.globalEnv).lookup "ZSTD_dct_auto" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_loadDictionary" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary (ZSTD_DCtx_loadDictionary_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_loadDictionary_byReference`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_DCtx_loadDictionary_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_DCtx_loadDictionary_byReference_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary_byReference.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary_byReference.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary_byReference.retTy rv⌝

theorem ZSTD_DCtx_loadDictionary_byReference_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_DCtx_loadDictionary_byReference" ++ prog.globalEnv).lookup "ZSTD_DCtx_loadDictionary_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_DCtx_loadDictionary_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_DCtx_loadDictionary_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_DCtx_loadDictionary_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dlm_byRef" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_DCtx_loadDictionary_byReference" ++ prog.globalEnv).lookup "ZSTD_dlm_byRef" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dct_auto" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_DCtx_loadDictionary_byReference" ++ prog.globalEnv).lookup "ZSTD_dct_auto" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_loadDictionary_byReference" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_loadDictionary_byReference (ZSTD_DCtx_loadDictionary_byReference_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_refPrefix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_DCtx_refPrefix_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_DCtx_refPrefix_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_refPrefix.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_refPrefix.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_refPrefix.retTy rv⌝

theorem ZSTD_DCtx_refPrefix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_DCtx_refPrefix" ++ prog.globalEnv).lookup "ZSTD_DCtx_refPrefix_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_DCtx_refPrefix_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_DCtx_refPrefix_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_DCtx_refPrefix_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dct_rawContent" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_DCtx_refPrefix" ++ prog.globalEnv).lookup "ZSTD_dct_rawContent" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_refPrefix" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_refPrefix (ZSTD_DCtx_refPrefix_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_setFormat`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_DCtx_setParameter`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_DCtx_setFormat_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_setFormat.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_setFormat.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1000).toInt else (↑(BitVec.ofInt 32 1000).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_setFormat.retTy rv⌝

theorem ZSTD_DCtx_setFormat_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_DCtx_setFormat" ++ prog.globalEnv).lookup "ZSTD_DCtx_setParameter" = none)
    (hce0 : enumConst? prog.tags "ZSTD_DCtx_setParameter" = none)
    (hcp0 : prog.fnProtos "ZSTD_DCtx_setParameter" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.typedef "ZSTD_dParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.typedef "ZSTD_dParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.typedef "ZSTD_dParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_DCtx_setParameter" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.typedef "ZSTD_dParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_d_experimentalParam1" = some 1000)
    (hgl0 : (prog.fnStatics "ZSTD_DCtx_setFormat" ++ prog.globalEnv).lookup "ZSTD_d_experimentalParam1" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_setFormat" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_setFormat (ZSTD_DCtx_setFormat_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_decodingBufferSize_min`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decodingBufferSize_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decodingBufferSize_min_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decodingBufferSize_min.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decodingBufferSize_min.retTy
  ghost := BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1]⌝ ∗
    P0 g.2.2 [Val.int IntKind.u64 g.1, Val.int IntKind.u64 g.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *       2 ^        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 17).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 17).toNat : Int)).toNat)).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *         2 ^          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 17).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 17).toNat : Int)).toNat)).toNat :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decodingBufferSize_min.retTy rv⌝

theorem ZSTD_decodingBufferSize_min_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decodingBufferSize_min" ++ prog.globalEnv).lookup "ZSTD_decodingBufferSize_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decodingBufferSize_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_decodingBufferSize_internal" = some ((PCMFnSpec.handed [(.typedef "unsigned long long" (.int .u64)), (.typedef "unsigned long long" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "unsigned long long" (.int .u64)), (.typedef "unsigned long long" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "unsigned long long" (.int .u64)), (.typedef "unsigned long long" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decodingBufferSize_internal" (PCMFnSpec.handed [(.typedef "unsigned long long" (.int .u64)), (.typedef "unsigned long long" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decodingBufferSize_min" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decodingBufferSize_min (ZSTD_decodingBufferSize_min_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_decompress_usingDDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_DCtx_resetSession`, `ZSTD_decompressMultiFrame`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompress_usingDDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDDict.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDDict.retTy rv⌝

theorem ZSTD_decompress_usingDDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompress_usingDDict" ++ prog.globalEnv).lookup "ZSTD_DCtx_resetSession" = none)
    (hce0 : enumConst? prog.tags "ZSTD_DCtx_resetSession" = none)
    (hcp0 : prog.fnProtos "ZSTD_DCtx_resetSession" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_DCtx_resetSession" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTD_decompress_usingDDict" ++ prog.globalEnv).lookup "ZSTD_decompressMultiFrame" = none)
    (hce1 : enumConst? prog.tags "ZSTD_decompressMultiFrame" = none)
    (hcp1 : prog.fnProtos "ZSTD_decompressMultiFrame" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressMultiFrame" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompress_usingDDict" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDDict (ZSTD_decompress_usingDDict_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, gc0, gc1⟩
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
  subst _ha3
  subst _ha5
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

/-- `ZSTD_decompress_usingDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_DCtx_resetSession`, `ZSTD_decompressMultiFrame`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompress_usingDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDict.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.1, Val.null, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDict.retTy rv⌝

theorem ZSTD_decompress_usingDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompress_usingDict" ++ prog.globalEnv).lookup "ZSTD_DCtx_resetSession" = none)
    (hce0 : enumConst? prog.tags "ZSTD_DCtx_resetSession" = none)
    (hcp0 : prog.fnProtos "ZSTD_DCtx_resetSession" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_DCtx_resetSession" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTD_decompress_usingDict" ++ prog.globalEnv).lookup "ZSTD_decompressMultiFrame" = none)
    (hce1 : enumConst? prog.tags "ZSTD_decompressMultiFrame" = none)
    (hcp1 : prog.fnProtos "ZSTD_decompressMultiFrame" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressMultiFrame" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_DDict" (.structTy "ZSTD_DDict_s")))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompress_usingDict" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_decompress_usingDict (ZSTD_decompress_usingDict_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, _x6, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_findFrameCompressedSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_findFrameCompressedSize_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_findFrameCompressedSize_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_findFrameCompressedSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_findFrameCompressedSize.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_findFrameCompressedSize.retTy rv⌝

theorem ZSTD_findFrameCompressedSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_findFrameCompressedSize" ++ prog.globalEnv).lookup "ZSTD_findFrameCompressedSize_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_findFrameCompressedSize_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_findFrameCompressedSize_advanced" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_findFrameCompressedSize_advanced" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_f_zstd1" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_findFrameCompressedSize" ++ prog.globalEnv).lookup "ZSTD_f_zstd1" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_findFrameCompressedSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_findFrameCompressedSize (ZSTD_findFrameCompressedSize_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_frameHeaderSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_frameHeaderSize_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_frameHeaderSize_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_frameHeaderSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_frameHeaderSize.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_frameHeaderSize.retTy rv⌝

theorem ZSTD_frameHeaderSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_frameHeaderSize" ++ prog.globalEnv).lookup "ZSTD_frameHeaderSize_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_frameHeaderSize_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_frameHeaderSize_internal" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_frameHeaderSize_internal" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_f_zstd1" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_frameHeaderSize" ++ prog.globalEnv).lookup "ZSTD_f_zstd1" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_frameHeaderSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_frameHeaderSize (ZSTD_frameHeaderSize_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_freeDStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_freeDCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_freeDStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_freeDStream.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_freeDStream.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_freeDStream.retTy rv⌝

theorem ZSTD_freeDStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_freeDStream" ++ prog.globalEnv).lookup "ZSTD_freeDCtx" = none)
    (hce0 : enumConst? prog.tags "ZSTD_freeDCtx" = none)
    (hcp0 : prog.fnProtos "ZSTD_freeDCtx" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_freeDCtx" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_freeDStream" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_freeDStream (ZSTD_freeDStream_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_getDecompressedSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_getFrameContentSize`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_getDecompressedSize_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getDecompressedSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getDecompressedSize.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getDecompressedSize.retTy rv⌝

theorem ZSTD_getDecompressedSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_getDecompressedSize" ++ prog.globalEnv).lookup "ZSTD_getFrameContentSize" = none)
    (hce0 : enumConst? prog.tags "ZSTD_getFrameContentSize" = none)
    (hcp0 : prog.fnProtos "ZSTD_getFrameContentSize" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "unsigned long long" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "unsigned long long" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "unsigned long long" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_getFrameContentSize" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "unsigned long long" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_getDecompressedSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getDecompressedSize (ZSTD_getDecompressedSize_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_getFrameHeader`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_getFrameHeader_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_getFrameHeader_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getFrameHeader.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getFrameHeader.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getFrameHeader.retTy rv⌝

theorem ZSTD_getFrameHeader_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_getFrameHeader" ++ prog.globalEnv).lookup "ZSTD_getFrameHeader_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_getFrameHeader_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_getFrameHeader_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_FrameHeader" (.anonStruct [("frameContentSize", (.typedef "unsigned long long" (.int .u64))), ("windowSize", (.typedef "unsigned long long" (.int .u64))), ("blockSizeMax", (.int .u32)), ("frameType", (.typedef "ZSTD_FrameType_e" (.int .u32))), ("headerSize", (.int .u32)), ("dictID", (.int .u32)), ("checksumFlag", (.int .u32)), ("_reserved1", (.int .u32)), ("_reserved2", (.int .u32))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_FrameHeader" (.anonStruct [("frameContentSize", (.typedef "unsigned long long" (.int .u64))), ("windowSize", (.typedef "unsigned long long" (.int .u64))), ("blockSizeMax", (.int .u32)), ("frameType", (.typedef "ZSTD_FrameType_e" (.int .u32))), ("headerSize", (.int .u32)), ("dictID", (.int .u32)), ("checksumFlag", (.int .u32)), ("_reserved1", (.int .u32)), ("_reserved2", (.int .u32))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_FrameHeader" (.anonStruct [("frameContentSize", (.typedef "unsigned long long" (.int .u64))), ("windowSize", (.typedef "unsigned long long" (.int .u64))), ("blockSizeMax", (.int .u32)), ("frameType", (.typedef "ZSTD_FrameType_e" (.int .u32))), ("headerSize", (.int .u32)), ("dictID", (.int .u32)), ("checksumFlag", (.int .u32)), ("_reserved1", (.int .u32)), ("_reserved2", (.int .u32))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_getFrameHeader_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_FrameHeader" (.anonStruct [("frameContentSize", (.typedef "unsigned long long" (.int .u64))), ("windowSize", (.typedef "unsigned long long" (.int .u64))), ("blockSizeMax", (.int .u32)), ("frameType", (.typedef "ZSTD_FrameType_e" (.int .u32))), ("headerSize", (.int .u32)), ("dictID", (.int .u32)), ("checksumFlag", (.int .u32)), ("_reserved1", (.int .u32)), ("_reserved2", (.int .u32))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_format_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_f_zstd1" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_getFrameHeader" ++ prog.globalEnv).lookup "ZSTD_f_zstd1" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_getFrameHeader" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_getFrameHeader (ZSTD_getFrameHeader_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_initStaticDStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_initStaticDCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_initStaticDStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_initStaticDStream.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_initStaticDStream.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_initStaticDStream.retTy rv⌝

theorem ZSTD_initStaticDStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_initStaticDStream" ++ prog.globalEnv).lookup "ZSTD_initStaticDCtx" = none)
    (hce0 : enumConst? prog.tags "ZSTD_initStaticDCtx" = none)
    (hcp0 : prog.fnProtos "ZSTD_initStaticDCtx" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_initStaticDCtx" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_initStaticDStream" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_initStaticDStream (ZSTD_initStaticDStream_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_isFrame`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `MEM_readLE32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_isFrame_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isFrame.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isFrame.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isFrame.retTy rv⌝

theorem ZSTD_isFrame_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_isFrame" ++ prog.globalEnv).lookup "MEM_readLE32" = none)
    (hce0 : enumConst? prog.tags "MEM_readLE32" = none)
    (hcp0 : prog.fnProtos "MEM_readLE32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_readLE32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_isFrame" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isFrame (ZSTD_isFrame_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_isSkippableFrame`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `MEM_readLE32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_isSkippableFrame_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkippableFrame.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkippableFrame.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkippableFrame.retTy rv⌝

theorem ZSTD_isSkippableFrame_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_isSkippableFrame" ++ prog.globalEnv).lookup "MEM_readLE32" = none)
    (hce0 : enumConst? prog.tags "MEM_readLE32" = none)
    (hcp0 : prog.fnProtos "MEM_readLE32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_readLE32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_isSkippableFrame" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkippableFrame (ZSTD_isSkippableFrame_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_sizeof_DStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_sizeof_DCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_sizeof_DStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_sizeof_DStream.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_sizeof_DStream.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_sizeof_DStream.retTy rv⌝

theorem ZSTD_sizeof_DStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_sizeof_DStream" ++ prog.globalEnv).lookup "ZSTD_sizeof_DCtx" = none)
    (hce0 : enumConst? prog.tags "ZSTD_sizeof_DCtx" = none)
    (hcp0 : prog.fnProtos "ZSTD_sizeof_DCtx" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_sizeof_DCtx" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_sizeof_DStream" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_sizeof_DStream (ZSTD_sizeof_DStream_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdDecompress
