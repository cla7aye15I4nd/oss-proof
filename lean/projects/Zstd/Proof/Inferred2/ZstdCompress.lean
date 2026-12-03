import Zstd.Code.lib.compress.«zstd_compress.c»
import Zstd.Proof.Inferred.EntropyCommon
import Zstd.Proof.Inferred.ZstdCompress
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_compress.c`: bodies that call functions

`ZSTD_CCtxParams_reset`, `ZSTD_CCtx_getParameter`, `ZSTD_CCtx_loadDictionary`,
`ZSTD_CCtx_loadDictionary_byReference`, `ZSTD_CCtx_refPrefix`, `ZSTD_CStreamOutSize`,
`ZSTD_LLcode`, `ZSTD_MLcode`, `ZSTD_advanceHashSalt`, `ZSTD_allocateChainTable`, `ZSTD_bitmix`,
`ZSTD_compressBegin`, `ZSTD_compressBegin_usingCDict`, `ZSTD_compressBegin_usingDict`,
`ZSTD_compressBlock`, `ZSTD_compressContinue`, `ZSTD_compressEnd`,
`ZSTD_cwksp_aligned64_alloc_size`, `ZSTD_cwksp_aligned_alloc_size`, `ZSTD_cwksp_check_available`,
`ZSTD_cwksp_check_too_large`, `ZSTD_cwksp_check_wasteful`, `ZSTD_cwksp_reserve_buffer`,
`ZSTD_dictTooBig`, `ZSTD_estimateBlockSize`, `ZSTD_freeCStream`, `ZSTD_getBlockSize`,
`ZSTD_hashPtr`, `ZSTD_hashPtrSalted`, `ZSTD_initStaticCStream`, `ZSTD_nextInputSizeHint_MTorST`,
`ZSTD_reduceTable`, `ZSTD_reduceTable_btlazy2`, `ZSTD_resolveRowMatchFinderMode`,
`ZSTD_rollingHash_compute`, `ZSTD_rollingHash_primePower`, `ZSTD_rowMatchFinderUsed`,
`ZSTD_sizeof_CStream`, `matchLengthHalfIsZero`.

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

namespace Zstd.Proof.Inferred2.ZstdCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_CCtxParams_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_CCtxParams_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_CCtxParams_reset_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtxParams_reset.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtxParams_reset.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtxParams_reset.retTy rv⌝

theorem ZSTD_CCtxParams_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_CCtxParams_reset" ++ prog.globalEnv).lookup "ZSTD_CCtxParams_init" = none)
    (hce0 : enumConst? prog.tags "ZSTD_CCtxParams_init" = none)
    (hcp0 : prog.fnProtos "ZSTD_CCtxParams_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_CCtxParams_init" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_CCtxParams_reset" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtxParams_reset (ZSTD_CCtxParams_reset_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_CCtx_getParameter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_CCtxParams_getParameter`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_CCtx_getParameter_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_getParameter.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_getParameter.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int)), Val.int IntKind.u32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_getParameter.retTy rv⌝

theorem ZSTD_CCtx_getParameter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_CCtx_getParameter" ++ prog.globalEnv).lookup "ZSTD_CCtxParams_getParameter" = none)
    (hce0 : enumConst? prog.tags "ZSTD_CCtxParams_getParameter" = none)
    (hcp0 : prog.fnProtos "ZSTD_CCtxParams_getParameter" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s")))), (.typedef "ZSTD_cParameter" (.int .u32)), (.ptr (.int .i32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s")))), (.typedef "ZSTD_cParameter" (.int .u32)), (.ptr (.int .i32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s")))), (.typedef "ZSTD_cParameter" (.int .u32)), (.ptr (.int .i32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_CCtxParams_getParameter" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s")))), (.typedef "ZSTD_cParameter" (.int .u32)), (.ptr (.int .i32))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "requestedParams" = some (16, (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s")))) :
    PCMBodyValid prog cfg ext n "ZSTD_CCtx_getParameter" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_getParameter (ZSTD_CCtx_getParameter_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_CCtx_loadDictionary`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_CCtx_loadDictionary_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_CCtx_loadDictionary_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary.retTy rv⌝

theorem ZSTD_CCtx_loadDictionary_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_CCtx_loadDictionary" ++ prog.globalEnv).lookup "ZSTD_CCtx_loadDictionary_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_CCtx_loadDictionary_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_CCtx_loadDictionary_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_CCtx_loadDictionary_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dlm_byCopy" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_CCtx_loadDictionary" ++ prog.globalEnv).lookup "ZSTD_dlm_byCopy" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dct_auto" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_CCtx_loadDictionary" ++ prog.globalEnv).lookup "ZSTD_dct_auto" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_CCtx_loadDictionary" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary (ZSTD_CCtx_loadDictionary_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_CCtx_loadDictionary_byReference`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_CCtx_loadDictionary_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_CCtx_loadDictionary_byReference_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary_byReference.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary_byReference.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary_byReference.retTy rv⌝

theorem ZSTD_CCtx_loadDictionary_byReference_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_CCtx_loadDictionary_byReference" ++ prog.globalEnv).lookup "ZSTD_CCtx_loadDictionary_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_CCtx_loadDictionary_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_CCtx_loadDictionary_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_CCtx_loadDictionary_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictLoadMethod_e" (.int .u32)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dlm_byRef" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_CCtx_loadDictionary_byReference" ++ prog.globalEnv).lookup "ZSTD_dlm_byRef" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dct_auto" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_CCtx_loadDictionary_byReference" ++ prog.globalEnv).lookup "ZSTD_dct_auto" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_CCtx_loadDictionary_byReference" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_loadDictionary_byReference (ZSTD_CCtx_loadDictionary_byReference_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_CCtx_refPrefix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_CCtx_refPrefix_advanced`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_CCtx_refPrefix_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_refPrefix.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_refPrefix.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_refPrefix.retTy rv⌝

theorem ZSTD_CCtx_refPrefix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_CCtx_refPrefix" ++ prog.globalEnv).lookup "ZSTD_CCtx_refPrefix_advanced" = none)
    (hce0 : enumConst? prog.tags "ZSTD_CCtx_refPrefix_advanced" = none)
    (hcp0 : prog.fnProtos "ZSTD_CCtx_refPrefix_advanced" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_CCtx_refPrefix_advanced" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_dictContentType_e" (.int .u32))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dct_rawContent" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_CCtx_refPrefix" ++ prog.globalEnv).lookup "ZSTD_dct_rawContent" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_CCtx_refPrefix" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_refPrefix (ZSTD_CCtx_refPrefix_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_CStreamOutSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBound`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_CStreamOutSize_inferred_spec (tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamOutSize.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamOutSize.retTy
  ghost := Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2.1) ∗
    P0 g.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *       2 ^        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 17).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 17).toNat : Int)).toNat)).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *         2 ^          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 17).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 17).toNat : Int)).toNat)).toNat :     Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamOutSize.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2.1)

theorem ZSTD_CStreamOutSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_CStreamOutSize" ++ prog.globalEnv).lookup "ZSTD_compressBound" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBound" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBound" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBound" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hgv0 : (prog.fnStatics "ZSTD_CStreamOutSize" ++ prog.globalEnv).lookup "ZSTD_blockHeaderSize" = some (b0, (.const_ (.typedef "size_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ZSTD_CStreamOutSize" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamOutSize (ZSTD_CStreamOutSize_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨q, v0, gc0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_LLcode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
No specification is known here for `ZSTD_highbit32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_LLcode_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_LLcode.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_LLcode.retTy
  ghost := BitVec 32 × Frac × BitVec 32 × BlockMeta × List UInt8 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1] ∧ g.2.2.2.2.1.length = 64⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.1) ∗
    BlockInfo b2 g.2.2.2.1 ∗
    BytesAt b2 0 g.2.1 g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_LLcode.retTy rv⌝

theorem ZSTD_LLcode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_LLcode" ++ prog.globalEnv).lookup "ZSTD_highbit32" = none)
    (hce0 : enumConst? prog.tags "ZSTD_highbit32" = none)
    (hcp0 : prog.fnProtos "ZSTD_highbit32" = some ((PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_highbit32" (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0))
    (hgv1 : (prog.fnStatics "ZSTD_LLcode" ++ prog.globalEnv).lookup "LL_deltaCode" = some (b1, (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hgv2 : (prog.fnStatics "ZSTD_LLcode" ++ prog.globalEnv).lookup "LL_Code" = some (b2, (.array (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) (some 64)))) :
    PCMBodyValid prog cfg ext n "ZSTD_LLcode" Zstd.ZstdCompress.sourceTU_fn_ZSTD_LLcode (ZSTD_LLcode_inferred_spec prog.tags b1 b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, q, v0, bi0, bs0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_MLcode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
No specification is known here for `ZSTD_highbit32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_MLcode_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_MLcode.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_MLcode.retTy
  ghost := BitVec 32 × Frac × BitVec 32 × BlockMeta × List UInt8 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1] ∧ g.2.2.2.2.1.length = 128⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.1) ∗
    BlockInfo b2 g.2.2.2.1 ∗
    BytesAt b2 0 g.2.1 g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_MLcode.retTy rv⌝

theorem ZSTD_MLcode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_MLcode" ++ prog.globalEnv).lookup "ZSTD_highbit32" = none)
    (hce0 : enumConst? prog.tags "ZSTD_highbit32" = none)
    (hcp0 : prog.fnProtos "ZSTD_highbit32" = some ((PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_highbit32" (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0))
    (hgv1 : (prog.fnStatics "ZSTD_MLcode" ++ prog.globalEnv).lookup "ML_deltaCode" = some (b1, (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hgv2 : (prog.fnStatics "ZSTD_MLcode" ++ prog.globalEnv).lookup "ML_Code" = some (b2, (.array (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) (some 128)))) :
    PCMBodyValid prog cfg ext n "ZSTD_MLcode" Zstd.ZstdCompress.sourceTU_fn_ZSTD_MLcode (ZSTD_MLcode_inferred_spec prog.tags b1 b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, q, v0, bi0, bs0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_advanceHashSalt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_bitmix`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_advanceHashSalt_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_advanceHashSalt.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_advanceHashSalt.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 96) (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.1 [Val.int IntKind.u64 g.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2 [Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_advanceHashSalt.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1)

theorem ZSTD_advanceHashSalt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_advanceHashSalt" ++ prog.globalEnv).lookup "ZSTD_bitmix" = none)
    (hce0 : enumConst? prog.tags "ZSTD_bitmix" = none)
    (hcp0 : prog.fnProtos "ZSTD_bitmix" = some ((PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).retTy, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).paramTys, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_bitmix" (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "hashSalt" = some (96, (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "hashSaltEntropy" = some (104, (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "ZSTD_advanceHashSalt" Zstd.ZstdCompress.sourceTU_fn_ZSTD_advanceHashSalt (ZSTD_advanceHashSalt_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_allocateChainTable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_rowMatchFinderUsed`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_allocateChainTable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_allocateChainTable.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_allocateChainTable.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2.1, .int .u32 g.2.2.1]⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.u32 g.1, Val.int IntKind.u32 g.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_allocateChainTable.retTy rv⌝

theorem ZSTD_allocateChainTable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_allocateChainTable" ++ prog.globalEnv).lookup "ZSTD_rowMatchFinderUsed" = none)
    (hce0 : enumConst? prog.tags "ZSTD_rowMatchFinderUsed" = none)
    (hcp0 : prog.fnProtos "ZSTD_rowMatchFinderUsed" = some ((PCMFnSpec.handed [(.const_ (.typedef "ZSTD_strategy" (.int .u32))), (.const_ (.typedef "ZSTD_ParamSwitch_e" (.int .u32)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.const_ (.typedef "ZSTD_strategy" (.int .u32))), (.const_ (.typedef "ZSTD_ParamSwitch_e" (.int .u32)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.const_ (.typedef "ZSTD_strategy" (.int .u32))), (.const_ (.typedef "ZSTD_ParamSwitch_e" (.int .u32)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_rowMatchFinderUsed" (PCMFnSpec.handed [(.const_ (.typedef "ZSTD_strategy" (.int .u32))), (.const_ (.typedef "ZSTD_ParamSwitch_e" (.int .u32)))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "ZSTD_fast" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_allocateChainTable" ++ prog.globalEnv).lookup "ZSTD_fast" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_allocateChainTable" Zstd.ZstdCompress.sourceTU_fn_ZSTD_allocateChainTable (ZSTD_allocateChainTable_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_bitmix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTD_rotateRight_U64`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_bitmix_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_bitmix.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_bitmix.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_bitmix.retTy rv⌝

theorem ZSTD_bitmix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_bitmix" ++ prog.globalEnv).lookup "ZSTD_rotateRight_U64" = none)
    (hce0 : enumConst? prog.tags "ZSTD_rotateRight_U64" = none)
    (hcp0 : prog.fnProtos "ZSTD_rotateRight_U64" = some ((Zstd.Proof.Inferred.EntropyCommon.ZSTD_rotateRight_U64_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.ZSTD_rotateRight_U64_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.ZSTD_rotateRight_U64_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_rotateRight_U64" (Zstd.Proof.Inferred.EntropyCommon.ZSTD_rotateRight_U64_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ZSTD_bitmix" Zstd.ZstdCompress.sourceTU_fn_ZSTD_bitmix (ZSTD_bitmix_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBegin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBegin_usingDict_deprecated`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBegin_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin.retTy rv⌝

theorem ZSTD_compressBegin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBegin" ++ prog.globalEnv).lookup "ZSTD_compressBegin_usingDict_deprecated" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBegin_usingDict_deprecated" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBegin_usingDict_deprecated" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBegin_usingDict_deprecated" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBegin" Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin (ZSTD_compressBegin_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBegin_usingCDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBegin_usingCDict_deprecated`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBegin_usingCDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingCDict.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingCDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingCDict.retTy rv⌝

theorem ZSTD_compressBegin_usingCDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBegin_usingCDict" ++ prog.globalEnv).lookup "ZSTD_compressBegin_usingCDict_deprecated" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBegin_usingCDict_deprecated" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBegin_usingCDict_deprecated" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ (.typedef "ZSTD_CDict" (.structTy "ZSTD_CDict_s"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ (.typedef "ZSTD_CDict" (.structTy "ZSTD_CDict_s"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ (.typedef "ZSTD_CDict" (.structTy "ZSTD_CDict_s"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBegin_usingCDict_deprecated" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ (.typedef "ZSTD_CDict" (.structTy "ZSTD_CDict_s"))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBegin_usingCDict" Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingCDict (ZSTD_compressBegin_usingCDict_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBegin_usingDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBegin_usingDict_deprecated`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBegin_usingDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingDict.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingDict.retTy rv⌝

theorem ZSTD_compressBegin_usingDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBegin_usingDict" ++ prog.globalEnv).lookup "ZSTD_compressBegin_usingDict_deprecated" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBegin_usingDict_deprecated" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBegin_usingDict_deprecated" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBegin_usingDict_deprecated" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBegin_usingDict" Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBegin_usingDict (ZSTD_compressBegin_usingDict_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_deprecated`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBlock.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBlock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBlock.retTy rv⌝

theorem ZSTD_compressBlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock" ++ prog.globalEnv).lookup "ZSTD_compressBlock_deprecated" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_deprecated" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_deprecated" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_deprecated" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock" Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressBlock (ZSTD_compressBlock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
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

/-- `ZSTD_compressContinue`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressContinue_public`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressContinue_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressContinue.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressContinue.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressContinue.retTy rv⌝

theorem ZSTD_compressContinue_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressContinue" ++ prog.globalEnv).lookup "ZSTD_compressContinue_public" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressContinue_public" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressContinue_public" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressContinue_public" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressContinue" Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressContinue (ZSTD_compressContinue_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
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

/-- `ZSTD_compressEnd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressEnd_public`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressEnd_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressEnd.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressEnd.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressEnd.retTy rv⌝

theorem ZSTD_compressEnd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressEnd" ++ prog.globalEnv).lookup "ZSTD_compressEnd_public" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressEnd_public" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressEnd_public" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressEnd_public" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressEnd" Zstd.ZstdCompress.sourceTU_fn_ZSTD_compressEnd (ZSTD_compressEnd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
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

/-- `ZSTD_cwksp_aligned64_alloc_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_cwksp_aligned_alloc_size`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_aligned64_alloc_size_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned64_alloc_size.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned64_alloc_size.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 64).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 64).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned64_alloc_size.retTy rv⌝

theorem ZSTD_cwksp_aligned64_alloc_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_cwksp_aligned64_alloc_size" ++ prog.globalEnv).lookup "ZSTD_cwksp_aligned_alloc_size" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cwksp_aligned_alloc_size" = none)
    (hcp0 : prog.fnProtos "ZSTD_cwksp_aligned_alloc_size" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_aligned_alloc_size" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_aligned64_alloc_size" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned64_alloc_size (ZSTD_cwksp_aligned64_alloc_size_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_cwksp_aligned_alloc_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTD_cwksp_alloc_size`, `ZSTD_cwksp_align`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_aligned_alloc_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned_alloc_size.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned_alloc_size.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned_alloc_size.retTy rv⌝

theorem ZSTD_cwksp_aligned_alloc_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_cwksp_aligned_alloc_size" ++ prog.globalEnv).lookup "ZSTD_cwksp_alloc_size" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cwksp_alloc_size" = none)
    (hcp0 : prog.fnProtos "ZSTD_cwksp_alloc_size" = some ((Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_alloc_size_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_alloc_size_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_alloc_size_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_alloc_size" (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_alloc_size_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ZSTD_cwksp_aligned_alloc_size" ++ prog.globalEnv).lookup "ZSTD_cwksp_align" = none)
    (hce1 : enumConst? prog.tags "ZSTD_cwksp_align" = none)
    (hcp1 : prog.fnProtos "ZSTD_cwksp_align" = some ((Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_align_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_align_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_align_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_align" (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cwksp_align_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_aligned_alloc_size" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_aligned_alloc_size (ZSTD_cwksp_aligned_alloc_size_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_cwksp_check_available`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_cwksp_available_space`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_check_available_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_available.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_available.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_available.retTy rv⌝

theorem ZSTD_cwksp_check_available_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_cwksp_check_available" ++ prog.globalEnv).lookup "ZSTD_cwksp_available_space" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cwksp_available_space" = none)
    (hcp0 : prog.fnProtos "ZSTD_cwksp_available_space" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))])))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))])))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))])))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_available_space" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))])))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_check_available" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_available (ZSTD_cwksp_check_available_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_cwksp_check_too_large`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_cwksp_check_available`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_check_too_large_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_too_large.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_too_large.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toNat :       Int)) *     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_too_large.retTy rv⌝

theorem ZSTD_cwksp_check_too_large_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_cwksp_check_too_large" ++ prog.globalEnv).lookup "ZSTD_cwksp_check_available" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cwksp_check_available" = none)
    (hcp0 : prog.fnProtos "ZSTD_cwksp_check_available" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_check_available" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_check_too_large" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_too_large (ZSTD_cwksp_check_too_large_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_cwksp_check_wasteful`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_cwksp_check_too_large`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_cwksp_check_wasteful_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_wasteful.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_wasteful.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 60 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 60) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_wasteful.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 60) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1)

theorem ZSTD_cwksp_check_wasteful_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_cwksp_check_wasteful" ++ prog.globalEnv).lookup "ZSTD_cwksp_check_too_large" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cwksp_check_too_large" = none)
    (hcp0 : prog.fnProtos "ZSTD_cwksp_check_too_large" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_check_too_large" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]) "workspaceOversizedDuration" = some (60, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_check_wasteful" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_check_wasteful (ZSTD_cwksp_check_wasteful_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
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

/-- `ZSTD_cwksp_reserve_buffer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_cwksp_reserve_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_reserve_buffer_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_buffer.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_buffer.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_buffer.retTy rv⌝

theorem ZSTD_cwksp_reserve_buffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_cwksp_reserve_buffer" ++ prog.globalEnv).lookup "ZSTD_cwksp_reserve_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cwksp_reserve_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_cwksp_reserve_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cwksp_reserve_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_cwksp" (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]))), (.typedef "size_t" (.int .u64)), (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))] false (.ptr .void) P0))
    (hen0 : enumConst? prog.tags "ZSTD_cwksp_alloc_buffers" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_cwksp_reserve_buffer" ++ prog.globalEnv).lookup "ZSTD_cwksp_alloc_buffers" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_reserve_buffer" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_buffer (ZSTD_cwksp_reserve_buffer_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_dictTooBig`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `MEM_64bits`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_dictTooBig_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_dictTooBig.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_dictTooBig.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_dictTooBig.retTy rv⌝

theorem ZSTD_dictTooBig_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_dictTooBig" ++ prog.globalEnv).lookup "MEM_64bits" = none)
    (hce0 : enumConst? prog.tags "MEM_64bits" = none)
    (hcp0 : prog.fnProtos "MEM_64bits" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_64bits" (Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ZSTD_dictTooBig" Zstd.ZstdCompress.sourceTU_fn_ZSTD_dictTooBig (ZSTD_dictTooBig_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_estimateBlockSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_estimateBlockSize_literal`, `ZSTD_estimateBlockSize_sequences`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_estimateBlockSize_inferred_spec (tags : TypeEnv) (b12 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_estimateBlockSize.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_estimateBlockSize.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × Frac × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b12 0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1   (Int64.ofInt    (↑(g.2.2.2.2.2.2.2.2.2.2.2.1 +       memberBit 0         (if           (CTy.typedef "ZSTD_hufCTables_t"               (CTy.anonStruct                [("CTable",                  (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array                   (some 257)),                 ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "ZSTD_hufCTables_t"             (CTy.anonStruct              [("CTable",                (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),               ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])))         else          sizeofTy tags           (CTy.typedef "ZSTD_hufCTables_t"            (CTy.anonStruct             [("CTable",               (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),              ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])))         (max 1          (alignofTy tags           (CTy.typedef "ZSTD_hufCTables_t"            (CTy.anonStruct             [("CTable",               (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),              ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))]))))         (CTy.typedef "ZSTD_hufCTables_t"           (CTy.anonStruct            [("CTable",              (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),             ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1   (Int64.ofInt    (↑(g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 +       memberBit 0         (if           (CTy.typedef "ZSTD_hufCTablesMetadata_t"               (CTy.anonStruct                [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                 ("hufDesBuffer",                  (CTy.typedef "BYTE"                     (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                   (some 128)),                 ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "ZSTD_hufCTablesMetadata_t"             (CTy.anonStruct              [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),               ("hufDesBuffer",                (CTy.typedef "BYTE"                   (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                 (some 128)),               ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])))         else          sizeofTy tags           (CTy.typedef "ZSTD_hufCTablesMetadata_t"            (CTy.anonStruct             [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("hufDesBuffer",               (CTy.typedef "BYTE"                  (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                (some 128)),              ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])))         (max 1          (alignofTy tags           (CTy.typedef "ZSTD_hufCTablesMetadata_t"            (CTy.anonStruct             [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("hufDesBuffer",               (CTy.typedef "BYTE"                  (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                (some 128)),              ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))]))))         (CTy.typedef "ZSTD_hufCTablesMetadata_t"           (CTy.anonStruct            [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),             ("hufDesBuffer",              (CTy.typedef "BYTE"                 (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array               (some 128)),             ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1   (Int64.ofInt    (↑(g.2.2.2.2.2.2.2.2.2.2.2.1 +       memberBit         (memberBit 0           (if             (CTy.typedef "ZSTD_hufCTables_t"                 (CTy.anonStruct                  [("CTable",                    (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array                     (some 257)),                   ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])).bitWidth?.isSome =              true then            max 1             (alignofTy tags              (CTy.typedef "ZSTD_hufCTables_t"               (CTy.anonStruct                [("CTable",                  (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array                   (some 257)),                 ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])))           else            sizeofTy tags             (CTy.typedef "ZSTD_hufCTables_t"              (CTy.anonStruct               [("CTable",                 (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),                ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])))           (max 1            (alignofTy tags             (CTy.typedef "ZSTD_hufCTables_t"              (CTy.anonStruct               [("CTable",                 (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),                ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))]))))           (CTy.typedef "ZSTD_hufCTables_t"             (CTy.anonStruct              [("CTable",                (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),               ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])).bitWidth? +          (CTy.typedef "ZSTD_hufCTables_t"              (CTy.anonStruct               [("CTable",                 (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),                ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))])).bitWidth?.getD           (8 *            sizeofTy tags             (CTy.typedef "ZSTD_hufCTables_t"              (CTy.anonStruct               [("CTable",                 (CTy.typedef "HUF_CElt" (CTy.typedef "size_t" (CTy.int IntKind.u64))).array (some 257)),                ("repeatMode", CTy.typedef "HUF_repeat" (CTy.int IntKind.u32))]))))         (if           (CTy.typedef "ZSTD_fseCTables_t"               (CTy.anonStruct                [("offcodeCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 193)),                 ("matchlengthCTable",                  (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 363)),                 ("litlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 329)),                 ("offcode_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),                 ("matchlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),                 ("litlength_repeatMode",                  CTy.typedef "FSE_repeat" (CTy.int IntKind.u32))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "ZSTD_fseCTables_t"             (CTy.anonStruct              [("offcodeCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 193)),               ("matchlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 363)),               ("litlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 329)),               ("offcode_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),               ("matchlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),               ("litlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32))])))         else          sizeofTy tags           (CTy.typedef "ZSTD_fseCTables_t"            (CTy.anonStruct             [("offcodeCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 193)),              ("matchlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 363)),              ("litlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 329)),              ("offcode_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),              ("matchlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),              ("litlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32))])))         (max 1          (alignofTy tags           (CTy.typedef "ZSTD_fseCTables_t"            (CTy.anonStruct             [("offcodeCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 193)),              ("matchlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 363)),              ("litlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 329)),              ("offcode_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),              ("matchlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),              ("litlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32))]))))         (CTy.typedef "ZSTD_fseCTables_t"           (CTy.anonStruct            [("offcodeCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 193)),             ("matchlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 363)),             ("litlengthCTable", (CTy.typedef "FSE_CTable" (CTy.int IntKind.u32)).array (some 329)),             ("offcode_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),             ("matchlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32)),             ("litlength_repeatMode", CTy.typedef "FSE_repeat" (CTy.int IntKind.u32))])).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1   (Int64.ofInt    (↑(g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 +       memberBit         (memberBit 0           (if             (CTy.typedef "ZSTD_hufCTablesMetadata_t"                 (CTy.anonStruct                  [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                   ("hufDesBuffer",                    (CTy.typedef "BYTE"                       (CTy.typedef "uint8_t"                        (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                     (some 128)),                   ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth?.isSome =              true then            max 1             (alignofTy tags              (CTy.typedef "ZSTD_hufCTablesMetadata_t"               (CTy.anonStruct                [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                 ("hufDesBuffer",                  (CTy.typedef "BYTE"                     (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                   (some 128)),                 ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])))           else            sizeofTy tags             (CTy.typedef "ZSTD_hufCTablesMetadata_t"              (CTy.anonStruct               [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                ("hufDesBuffer",                 (CTy.typedef "BYTE"                    (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                  (some 128)),                ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])))           (max 1            (alignofTy tags             (CTy.typedef "ZSTD_hufCTablesMetadata_t"              (CTy.anonStruct               [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                ("hufDesBuffer",                 (CTy.typedef "BYTE"                    (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                  (some 128)),                ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))]))))           (CTy.typedef "ZSTD_hufCTablesMetadata_t"             (CTy.anonStruct              [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),               ("hufDesBuffer",                (CTy.typedef "BYTE"                   (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                 (some 128)),               ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth? +          (CTy.typedef "ZSTD_hufCTablesMetadata_t"              (CTy.anonStruct               [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                ("hufDesBuffer",                 (CTy.typedef "BYTE"                    (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                  (some 128)),                ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth?.getD           (8 *            sizeofTy tags             (CTy.typedef "ZSTD_hufCTablesMetadata_t"              (CTy.anonStruct               [("hType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                ("hufDesBuffer",                 (CTy.typedef "BYTE"                    (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                  (some 128)),                ("hufDesSize", CTy.typedef "size_t" (CTy.int IntKind.u64))]))))         (if           (CTy.typedef "ZSTD_fseCTablesMetadata_t"               (CTy.anonStruct                [("llType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                 ("ofType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                 ("mlType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),                 ("fseTablesBuffer",                  (CTy.typedef "BYTE"                     (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                   (some 133)),                 ("fseTablesSize", CTy.typedef "size_t" (CTy.int IntKind.u64)),                 ("lastCountSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "ZSTD_fseCTablesMetadata_t"             (CTy.anonStruct              [("llType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),               ("ofType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),               ("mlType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),               ("fseTablesBuffer",                (CTy.typedef "BYTE"                   (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                 (some 133)),               ("fseTablesSize", CTy.typedef "size_t" (CTy.int IntKind.u64)),               ("lastCountSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])))         else          sizeofTy tags           (CTy.typedef "ZSTD_fseCTablesMetadata_t"            (CTy.anonStruct             [("llType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("ofType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("mlType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("fseTablesBuffer",               (CTy.typedef "BYTE"                  (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                (some 133)),              ("fseTablesSize", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("lastCountSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])))         (max 1          (alignofTy tags           (CTy.typedef "ZSTD_fseCTablesMetadata_t"            (CTy.anonStruct             [("llType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("ofType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("mlType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),              ("fseTablesBuffer",               (CTy.typedef "BYTE"                  (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array                (some 133)),              ("fseTablesSize", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("lastCountSize", CTy.typedef "size_t" (CTy.int IntKind.u64))]))))         (CTy.typedef "ZSTD_fseCTablesMetadata_t"           (CTy.anonStruct            [("llType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),             ("ofType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),             ("mlType", CTy.typedef "SymbolEncodingType_e" (CTy.int IntKind.u32)),             ("fseTablesBuffer",              (CTy.typedef "BYTE"                 (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))).array               (some 133)),             ("fseTablesSize", CTy.typedef "size_t" (CTy.int IntKind.u64)),             ("lastCountSize", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_estimateBlockSize.retTy rv⌝ ∗
    PointsTo tags b12 0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem ZSTD_estimateBlockSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b12 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_estimateBlockSize" ++ prog.globalEnv).lookup "ZSTD_estimateBlockSize_literal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_estimateBlockSize_literal" = none)
    (hcp0 : prog.fnProtos "ZSTD_estimateBlockSize_literal" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_hufCTablesMetadata_t" (.anonStruct [("hType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("hufDesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 128))), ("hufDesSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_hufCTablesMetadata_t" (.anonStruct [("hType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("hufDesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 128))), ("hufDesSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_hufCTablesMetadata_t" (.anonStruct [("hType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("hufDesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 128))), ("hufDesSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_estimateBlockSize_literal" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_hufCTablesMetadata_t" (.anonStruct [("hType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("hufDesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 128))), ("hufDesSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_estimateBlockSize" ++ prog.globalEnv).lookup "ZSTD_estimateBlockSize_sequences" = none)
    (hce1 : enumConst? prog.tags "ZSTD_estimateBlockSize_sequences" = none)
    (hcp1 : prog.fnProtos "ZSTD_estimateBlockSize_sequences" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_fseCTablesMetadata_t" (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_fseCTablesMetadata_t" (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_fseCTablesMetadata_t" (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_estimateBlockSize_sequences" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))), (.ptr (.const_ (.typedef "ZSTD_fseCTablesMetadata_t" (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))])))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P1))
    (hgv12 : (prog.fnStatics "ZSTD_estimateBlockSize" ++ prog.globalEnv).lookup "ZSTD_blockHeaderSize" = some (b12, (.const_ (.typedef "size_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ZSTD_estimateBlockSize" Zstd.ZstdCompress.sourceTU_fn_ZSTD_estimateBlockSize (ZSTD_estimateBlockSize_inferred_spec prog.tags b12 P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, b4, o4, _x5, b6, o6, b7, o7, b8, o8, _x9, _x10, _x11, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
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
  injection heq with _ha10 heq
  injection heq with _ha11 _
  subst _ha0
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  injection _ha10 with _ _hb10
  replace _hb10 := _hb10.symm
  subst _hb10
  injection _ha11 with _ _hb11
  replace _hb11 := _hb11.symm
  subst _hb11
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_freeCStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_freeCCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_freeCStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_freeCStream.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_freeCStream.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_freeCStream.retTy rv⌝

theorem ZSTD_freeCStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_freeCStream" ++ prog.globalEnv).lookup "ZSTD_freeCCtx" = none)
    (hce0 : enumConst? prog.tags "ZSTD_freeCCtx" = none)
    (hcp0 : prog.fnProtos "ZSTD_freeCCtx" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s")))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s")))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s")))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_freeCCtx" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s")))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_freeCStream" Zstd.ZstdCompress.sourceTU_fn_ZSTD_freeCStream (ZSTD_freeCStream_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_getBlockSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_getBlockSize_deprecated`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_getBlockSize_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getBlockSize.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getBlockSize.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_getBlockSize.retTy rv⌝

theorem ZSTD_getBlockSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_getBlockSize" ++ prog.globalEnv).lookup "ZSTD_getBlockSize_deprecated" = none)
    (hce0 : enumConst? prog.tags "ZSTD_getBlockSize_deprecated" = none)
    (hcp0 : prog.fnProtos "ZSTD_getBlockSize_deprecated" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_getBlockSize_deprecated" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_getBlockSize" Zstd.ZstdCompress.sourceTU_fn_ZSTD_getBlockSize (ZSTD_getBlockSize_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_hashPtr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_hash4Ptr`, `ZSTD_hash5Ptr`, `ZSTD_hash6Ptr`, `ZSTD_hash7Ptr`, `ZSTD_hash8Ptr`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_hashPtr_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtr.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtr.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G1 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P2 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtr.retTy rv⌝

theorem ZSTD_hashPtr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_hashPtr" ++ prog.globalEnv).lookup "ZSTD_hash4Ptr" = none)
    (hce0 : enumConst? prog.tags "ZSTD_hash4Ptr" = none)
    (hcp0 : prog.fnProtos "ZSTD_hash4Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash4Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_hashPtr" ++ prog.globalEnv).lookup "ZSTD_hash5Ptr" = none)
    (hce1 : enumConst? prog.tags "ZSTD_hash5Ptr" = none)
    (hcp1 : prog.fnProtos "ZSTD_hash5Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash5Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_hashPtr" ++ prog.globalEnv).lookup "ZSTD_hash6Ptr" = none)
    (hce2 : enumConst? prog.tags "ZSTD_hash6Ptr" = none)
    (hcp2 : prog.fnProtos "ZSTD_hash6Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash6Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_hashPtr" ++ prog.globalEnv).lookup "ZSTD_hash7Ptr" = none)
    (hce3 : enumConst? prog.tags "ZSTD_hash7Ptr" = none)
    (hcp3 : prog.fnProtos "ZSTD_hash7Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash7Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P3))
    (hcl4 : (prog.fnStatics "ZSTD_hashPtr" ++ prog.globalEnv).lookup "ZSTD_hash8Ptr" = none)
    (hce4 : enumConst? prog.tags "ZSTD_hash8Ptr" = none)
    (hcp4 : prog.fnProtos "ZSTD_hash8Ptr" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P4).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P4).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash8Ptr" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P4)) :
    PCMBodyValid prog cfg ext n "ZSTD_hashPtr" Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtr (ZSTD_hashPtr_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0, gc1, gc2, gc3, gc4⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_hashPtrSalted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_hash4PtrS`, `ZSTD_hash5PtrS`, `ZSTD_hash6PtrS`, `ZSTD_hash7PtrS`, `ZSTD_hash8PtrS`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_hashPtrSalted_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtrSalted.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtrSalted.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 64 × G0 × G1 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1, .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1,  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits (if IntKind.u64.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int)))] ∗
    P1 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtrSalted.retTy rv⌝

theorem ZSTD_hashPtrSalted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_hashPtrSalted" ++ prog.globalEnv).lookup "ZSTD_hash4PtrS" = none)
    (hce0 : enumConst? prog.tags "ZSTD_hash4PtrS" = none)
    (hcp0 : prog.fnProtos "ZSTD_hash4PtrS" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash4PtrS" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_hashPtrSalted" ++ prog.globalEnv).lookup "ZSTD_hash5PtrS" = none)
    (hce1 : enumConst? prog.tags "ZSTD_hash5PtrS" = none)
    (hcp1 : prog.fnProtos "ZSTD_hash5PtrS" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash5PtrS" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_hashPtrSalted" ++ prog.globalEnv).lookup "ZSTD_hash6PtrS" = none)
    (hce2 : enumConst? prog.tags "ZSTD_hash6PtrS" = none)
    (hcp2 : prog.fnProtos "ZSTD_hash6PtrS" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash6PtrS" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_hashPtrSalted" ++ prog.globalEnv).lookup "ZSTD_hash7PtrS" = none)
    (hce3 : enumConst? prog.tags "ZSTD_hash7PtrS" = none)
    (hcp3 : prog.fnProtos "ZSTD_hash7PtrS" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash7PtrS" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P3))
    (hcl4 : (prog.fnStatics "ZSTD_hashPtrSalted" ++ prog.globalEnv).lookup "ZSTD_hash8PtrS" = none)
    (hce4 : enumConst? prog.tags "ZSTD_hash8PtrS" = none)
    (hcp4 : prog.fnProtos "ZSTD_hash8PtrS" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P4).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P4).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_hash8PtrS" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "size_t" (.int .u64)) P4)) :
    PCMBodyValid prog cfg ext n "ZSTD_hashPtrSalted" Zstd.ZstdCompress.sourceTU_fn_ZSTD_hashPtrSalted (ZSTD_hashPtrSalted_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, gc0, gc1, gc2, gc3, gc4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_initStaticCStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_initStaticCCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_initStaticCStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_initStaticCStream.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_initStaticCStream.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_initStaticCStream.retTy rv⌝

theorem ZSTD_initStaticCStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_initStaticCStream" ++ prog.globalEnv).lookup "ZSTD_initStaticCCtx" = none)
    (hce0 : enumConst? prog.tags "ZSTD_initStaticCCtx" = none)
    (hcp0 : prog.fnProtos "ZSTD_initStaticCCtx" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_initStaticCCtx" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_initStaticCStream" Zstd.ZstdCompress.sourceTU_fn_ZSTD_initStaticCStream (ZSTD_initStaticCStream_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_nextInputSizeHint_MTorST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTD_nextInputSizeHint`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_nextInputSizeHint_MTorST_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint_MTorST.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint_MTorST.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3672 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 364) g.2.2.1 (.typedef "ZSTD_bufferMode_e" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 776) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3600) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3672) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint_MTorST.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 364) g.2.2.1 (.typedef "ZSTD_bufferMode_e" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 776) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3600) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3672) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)

theorem ZSTD_nextInputSizeHint_MTorST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_nextInputSizeHint_MTorST" ++ prog.globalEnv).lookup "ZSTD_nextInputSizeHint" = none)
    (hce0 : enumConst? prog.tags "ZSTD_nextInputSizeHint" = none)
    (hcp0 : prog.fnProtos "ZSTD_nextInputSizeHint" = some ((Zstd.Proof.Inferred.ZstdCompress.ZSTD_nextInputSizeHint_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_nextInputSizeHint_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_nextInputSizeHint_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_nextInputSizeHint" (Zstd.Proof.Inferred.ZstdCompress.ZSTD_nextInputSizeHint_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ZSTD_nextInputSizeHint_MTorST" Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint_MTorST (ZSTD_nextInputSizeHint_MTorST_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_reduceTable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_reduceTable_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_reduceTable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u32 g.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable.retTy rv⌝

theorem ZSTD_reduceTable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_reduceTable" ++ prog.globalEnv).lookup "ZSTD_reduceTable_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_reduceTable_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_reduceTable_internal" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_reduceTable_internal" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_reduceTable" Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable (ZSTD_reduceTable_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_reduceTable_btlazy2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_reduceTable_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_reduceTable_btlazy2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable_btlazy2.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable_btlazy2.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u32 g.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable_btlazy2.retTy rv⌝

theorem ZSTD_reduceTable_btlazy2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_reduceTable_btlazy2" ++ prog.globalEnv).lookup "ZSTD_reduceTable_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_reduceTable_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_reduceTable_internal" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_reduceTable_internal" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.int .i32))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_reduceTable_btlazy2" Zstd.ZstdCompress.sourceTU_fn_ZSTD_reduceTable_btlazy2 (ZSTD_reduceTable_btlazy2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_resolveRowMatchFinderMode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTD_rowMatchFinderSupported`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_resolveRowMatchFinderMode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRowMatchFinderMode.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRowMatchFinderMode.retTy
  ghost := BitVec 32 × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 24) g.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRowMatchFinderMode.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 24) g.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem ZSTD_resolveRowMatchFinderMode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_resolveRowMatchFinderMode" ++ prog.globalEnv).lookup "ZSTD_rowMatchFinderSupported" = none)
    (hce0 : enumConst? prog.tags "ZSTD_rowMatchFinderSupported" = none)
    (hcp0 : prog.fnProtos "ZSTD_rowMatchFinderSupported" = some ((Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_rowMatchFinderSupported" (Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "windowLog" = some (0, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_ps_auto" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_resolveRowMatchFinderMode" ++ prog.globalEnv).lookup "ZSTD_ps_auto" = none)
    (hen1 : enumConst? prog.tags "ZSTD_ps_disable" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_resolveRowMatchFinderMode" ++ prog.globalEnv).lookup "ZSTD_ps_disable" = none)
    (hen2 : enumConst? prog.tags "ZSTD_ps_enable" = some 1)
    (hgl2 : (prog.fnStatics "ZSTD_resolveRowMatchFinderMode" ++ prog.globalEnv).lookup "ZSTD_ps_enable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_resolveRowMatchFinderMode" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRowMatchFinderMode (ZSTD_resolveRowMatchFinderMode_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_rollingHash_compute`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_rollingHash_append`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_rollingHash_compute_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_compute.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_compute.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_compute.retTy rv⌝

theorem ZSTD_rollingHash_compute_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_rollingHash_compute" ++ prog.globalEnv).lookup "ZSTD_rollingHash_append" = none)
    (hce0 : enumConst? prog.tags "ZSTD_rollingHash_append" = none)
    (hcp0 : prog.fnProtos "ZSTD_rollingHash_append" = some ((PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).retTy, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).paramTys, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_rollingHash_append" (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_rollingHash_compute" Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_compute (ZSTD_rollingHash_compute_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_rollingHash_primePower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_ipow`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_rollingHash_primePower_inferred_spec (tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_primePower.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_primePower.retTy
  ghost := BitVec 32 × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) (.int .u64 g.2.2.1) ∗
    P0 g.2.2.2 [Val.int IntKind.u64 g.2.2.1,  ofIntCast IntKind.u64   (if IntKind.u32.signed = true then    (BitVec.ofInt IntKind.u32.bits      ((if IntKind.u32.signed = true then        (BitVec.ofInt IntKind.u32.bits          (if IntKind.u32.signed = true then g.1.toInt else (↑g.1.toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.u32.bits            (if IntKind.u32.signed = true then g.1.toInt else (↑g.1.toNat : Int))).toNat :         Int)) -       if IntKind.u32.signed = true then        (BitVec.ofInt IntKind.u32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.u32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.u32.bits        ((if IntKind.u32.signed = true then          (BitVec.ofInt IntKind.u32.bits            (if IntKind.u32.signed = true then g.1.toInt else (↑g.1.toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.u32.bits              (if IntKind.u32.signed = true then g.1.toInt else (↑g.1.toNat : Int))).toNat :           Int)) -         if IntKind.u32.signed = true then          (BitVec.ofInt IntKind.u32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.u32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :           Int))).toNat :     Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_primePower.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) (.int .u64 g.2.2.1)

theorem ZSTD_rollingHash_primePower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_rollingHash_primePower" ++ prog.globalEnv).lookup "ZSTD_ipow" = none)
    (hce0 : enumConst? prog.tags "ZSTD_ipow" = none)
    (hcp0 : prog.fnProtos "ZSTD_ipow" = some ((PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).retTy, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).paramTys, (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_ipow" (PCMFnSpec.handed [(.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0))
    (hgv1 : (prog.fnStatics "ZSTD_rollingHash_primePower" ++ prog.globalEnv).lookup "prime8bytes" = some (b1, (.const_ (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))) :
    PCMBodyValid prog cfg ext n "ZSTD_rollingHash_primePower" Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_primePower (ZSTD_rollingHash_primePower_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, q, v0, gc0⟩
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

/-- `ZSTD_rowMatchFinderUsed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTD_rowMatchFinderSupported`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_rowMatchFinderUsed_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderUsed.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderUsed.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderUsed.retTy rv⌝

theorem ZSTD_rowMatchFinderUsed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_rowMatchFinderUsed" ++ prog.globalEnv).lookup "ZSTD_rowMatchFinderSupported" = none)
    (hce0 : enumConst? prog.tags "ZSTD_rowMatchFinderSupported" = none)
    (hcp0 : prog.fnProtos "ZSTD_rowMatchFinderSupported" = some ((Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_rowMatchFinderSupported" (Zstd.Proof.Inferred.ZstdCompress.ZSTD_rowMatchFinderSupported_inferred_spec prog.tags))
    (hen0 : enumConst? prog.tags "ZSTD_ps_enable" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_rowMatchFinderUsed" ++ prog.globalEnv).lookup "ZSTD_ps_enable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_rowMatchFinderUsed" Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderUsed (ZSTD_rowMatchFinderUsed_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_sizeof_CStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_sizeof_CCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_sizeof_CStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_CStream.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_CStream.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_CStream.retTy rv⌝

theorem ZSTD_sizeof_CStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_sizeof_CStream" ++ prog.globalEnv).lookup "ZSTD_sizeof_CCtx" = none)
    (hce0 : enumConst? prog.tags "ZSTD_sizeof_CCtx" = none)
    (hcp0 : prog.fnProtos "ZSTD_sizeof_CCtx" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_sizeof_CCtx" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ZSTD_CCtx" (.structTy "ZSTD_CCtx_s"))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_sizeof_CStream" Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_CStream (ZSTD_sizeof_CStream_inferred_spec prog.tags P0) := by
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

/-- `matchLengthHalfIsZero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `MEM_isLittleEndian`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def matchLengthHalfIsZero_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_matchLengthHalfIsZero.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_matchLengthHalfIsZero.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_matchLengthHalfIsZero.retTy rv⌝

theorem matchLengthHalfIsZero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "matchLengthHalfIsZero" ++ prog.globalEnv).lookup "MEM_isLittleEndian" = none)
    (hce0 : enumConst? prog.tags "MEM_isLittleEndian" = none)
    (hcp0 : prog.fnProtos "MEM_isLittleEndian" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_isLittleEndian" (Zstd.Proof.Inferred.EntropyCommon.MEM_isLittleEndian_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "matchLengthHalfIsZero" Zstd.ZstdCompress.sourceTU_fn_matchLengthHalfIsZero (matchLengthHalfIsZero_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdCompress
