import Zstd.Code.lib.compress.«zstdmt_compress.c»
import Zstd.Proof.Inferred.EntropyCommon
import Zstd.Proof.Inferred.ZstdCompress
import Zstd.Proof.Inferred.ZstdmtCompress
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstdmt_compress.c`: bodies that call functions

`ZSTDMT_CCtxParam_setNbWorkers`, `ZSTDMT_computeTargetJobLog`, `ZSTDMT_expandSeqPool`,
`ZSTDMT_freeSeqPool`, `ZSTDMT_overlapLog`, `ZSTDMT_setNbSeq`, `ZSTDMT_sizeof_seqPool`,
`ZSTDMT_waitForPendingJobs`.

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

namespace Zstd.Proof.Inferred2.ZstdmtCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTDMT_CCtxParam_setNbWorkers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_CCtxParams_setParameter`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_CCtxParam_setNbWorkers_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_CCtxParam_setNbWorkers.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_CCtxParam_setNbWorkers.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 400).toInt else (↑(BitVec.ofInt 32 400).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_CCtxParam_setNbWorkers.retTy rv⌝

theorem ZSTDMT_CCtxParam_setNbWorkers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTDMT_CCtxParam_setNbWorkers" ++ prog.globalEnv).lookup "ZSTD_CCtxParams_setParameter" = none)
    (hce0 : enumConst? prog.tags "ZSTD_CCtxParams_setParameter" = none)
    (hcp0 : prog.fnProtos "ZSTD_CCtxParams_setParameter" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.typedef "ZSTD_cParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.typedef "ZSTD_cParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.typedef "ZSTD_cParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_CCtxParams_setParameter" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))), (.typedef "ZSTD_cParameter" (.int .u32)), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_c_nbWorkers" = some 400)
    (hgl0 : (prog.fnStatics "ZSTDMT_CCtxParam_setNbWorkers" ++ prog.globalEnv).lookup "ZSTD_c_nbWorkers" = none) :
    PCMBodyValid prog cfg ext n "ZSTDMT_CCtxParam_setNbWorkers" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_CCtxParam_setNbWorkers (ZSTDMT_CCtxParam_setNbWorkers_inferred_spec prog.tags P0) := by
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

/-- `ZSTDMT_computeTargetJobLog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTD_cycleLog`, `MEM_32bits`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTDMT_computeTargetJobLog_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_computeTargetJobLog.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_computeTargetJobLog.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "ZSTD_ParamSwitch_e" (.int .u32)) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_computeTargetJobLog.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "ZSTD_ParamSwitch_e" (.int .u32)) (.int .u32 g.2.2.2.2.2.2)

theorem ZSTDMT_computeTargetJobLog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTDMT_computeTargetJobLog" ++ prog.globalEnv).lookup "ZSTD_cycleLog" = none)
    (hce0 : enumConst? prog.tags "ZSTD_cycleLog" = none)
    (hcp0 : prog.fnProtos "ZSTD_cycleLog" = some ((Zstd.Proof.Inferred.ZstdCompress.ZSTD_cycleLog_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cycleLog_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cycleLog_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_cycleLog" (Zstd.Proof.Inferred.ZstdCompress.ZSTD_cycleLog_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ZSTDMT_computeTargetJobLog" ++ prog.globalEnv).lookup "MEM_32bits" = none)
    (hce1 : enumConst? prog.tags "MEM_32bits" = none)
    (hcp1 : prog.fnProtos "MEM_32bits" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "MEM_32bits" (Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "ldmParams" = some (96, (.typedef "ldmParams_t" (.anonStruct [("enableLdm", (.typedef "ZSTD_ParamSwitch_e" (.int .u32))), ("hashLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("bucketSizeLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("minMatchLength", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("hashRateLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("windowLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("enableLdm", (.typedef "ZSTD_ParamSwitch_e" (.int .u32))), ("hashLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("bucketSizeLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("minMatchLength", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("hashRateLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("windowLog", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]) "enableLdm" = some (0, (.typedef "ZSTD_ParamSwitch_e" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "cParams" = some (4, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "chainLog" = some (4, (.int .u32)))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl5 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "windowLog" = some (0, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_ps_enable" = some 1)
    (hgl0 : (prog.fnStatics "ZSTDMT_computeTargetJobLog" ++ prog.globalEnv).lookup "ZSTD_ps_enable" = none) :
    PCMBodyValid prog cfg ext n "ZSTDMT_computeTargetJobLog" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_computeTargetJobLog (ZSTDMT_computeTargetJobLog_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v1, v2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTDMT_expandSeqPool`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTDMT_expandBufferPool`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_expandSeqPool_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_expandSeqPool.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_expandSeqPool.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_expandSeqPool.retTy rv⌝

theorem ZSTDMT_expandSeqPool_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTDMT_expandSeqPool" ++ prog.globalEnv).lookup "ZSTDMT_expandBufferPool" = none)
    (hce0 : enumConst? prog.tags "ZSTDMT_expandBufferPool" = none)
    (hcp0 : prog.fnProtos "ZSTDMT_expandBufferPool" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))), (.int .u32)] false (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))), (.int .u32)] false (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))), (.int .u32)] false (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_expandBufferPool" (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))), (.int .u32)] false (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s"))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTDMT_expandSeqPool" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_expandSeqPool (ZSTDMT_expandSeqPool_inferred_spec prog.tags P0) := by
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

/-- `ZSTDMT_freeSeqPool`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTDMT_freeBufferPool`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_freeSeqPool_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_freeSeqPool.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_freeSeqPool.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_freeSeqPool.retTy rv⌝

theorem ZSTDMT_freeSeqPool_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTDMT_freeSeqPool" ++ prog.globalEnv).lookup "ZSTDMT_freeBufferPool" = none)
    (hce0 : enumConst? prog.tags "ZSTDMT_freeBufferPool" = none)
    (hcp0 : prog.fnProtos "ZSTDMT_freeBufferPool" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_freeBufferPool" (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTDMT_freeSeqPool" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_freeSeqPool (ZSTDMT_freeSeqPool_inferred_spec prog.tags P0) := by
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

/-- `ZSTDMT_overlapLog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ZSTDMT_overlapLog_default`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_overlapLog_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog.retTy rv⌝

theorem ZSTDMT_overlapLog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTDMT_overlapLog" ++ prog.globalEnv).lookup "ZSTDMT_overlapLog_default" = none)
    (hce0 : enumConst? prog.tags "ZSTDMT_overlapLog_default" = none)
    (hcp0 : prog.fnProtos "ZSTDMT_overlapLog_default" = some ((Zstd.Proof.Inferred.ZstdmtCompress.ZSTDMT_overlapLog_default_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.ZstdmtCompress.ZSTDMT_overlapLog_default_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.ZstdmtCompress.ZSTDMT_overlapLog_default_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_overlapLog_default" (Zstd.Proof.Inferred.ZstdmtCompress.ZSTDMT_overlapLog_default_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ZSTDMT_overlapLog" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog (ZSTDMT_overlapLog_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTDMT_setNbSeq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTDMT_setBufferSize`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_setNbSeq_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_setNbSeq.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_setNbSeq.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toNat :       Int)) *     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits        (if IntKind.u64.signed = true then         (BitVec.ofNat 64           (sizeofTy tags            (CTy.typedef "rawSeq"             (CTy.anonStruct              [("offset",                CTy.typedef "U32"                 (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),               ("litLength",                CTy.typedef "U32"                 (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),               ("matchLength",                CTy.typedef "U32"                 (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))])))).toInt        else         (↑(BitVec.ofNat 64             (sizeofTy tags              (CTy.typedef "rawSeq"               (CTy.anonStruct                [("offset",                  CTy.typedef "U32"                   (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),                 ("litLength",                  CTy.typedef "U32"                   (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),                 ("matchLength",                  CTy.typedef "U32"                   (CTy.typedef "uint32_t"                    (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))])))).toNat :          Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofNat 64             (sizeofTy tags              (CTy.typedef "rawSeq"               (CTy.anonStruct                [("offset",                  CTy.typedef "U32"                   (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),                 ("litLength",                  CTy.typedef "U32"                   (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),                 ("matchLength",                  CTy.typedef "U32"                   (CTy.typedef "uint32_t"                    (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))])))).toInt          else           (↑(BitVec.ofNat 64               (sizeofTy tags                (CTy.typedef "rawSeq"                 (CTy.anonStruct                  [("offset",                    CTy.typedef "U32"                     (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),                   ("litLength",                    CTy.typedef "U32"                     (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))),                   ("matchLength",                    CTy.typedef "U32"                     (CTy.typedef "uint32_t"                      (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))])))).toNat :            Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_setNbSeq.retTy rv⌝

theorem ZSTDMT_setNbSeq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTDMT_setNbSeq" ++ prog.globalEnv).lookup "ZSTDMT_setBufferSize" = none)
    (hce0 : enumConst? prog.tags "ZSTDMT_setBufferSize" = none)
    (hcp0 : prog.fnProtos "ZSTDMT_setBufferSize" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))), (.const_ (.typedef "size_t" (.int .u64)))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))), (.const_ (.typedef "size_t" (.int .u64)))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))), (.const_ (.typedef "size_t" (.int .u64)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_setBufferSize" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))), (.const_ (.typedef "size_t" (.int .u64)))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTDMT_setNbSeq" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_setNbSeq (ZSTDMT_setNbSeq_inferred_spec prog.tags P0) := by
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

/-- `ZSTDMT_sizeof_seqPool`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTDMT_sizeof_bufferPool`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_sizeof_seqPool_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_sizeof_seqPool.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_sizeof_seqPool.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_sizeof_seqPool.retTy rv⌝

theorem ZSTDMT_sizeof_seqPool_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTDMT_sizeof_seqPool" ++ prog.globalEnv).lookup "ZSTDMT_sizeof_bufferPool" = none)
    (hce0 : enumConst? prog.tags "ZSTDMT_sizeof_bufferPool" = none)
    (hcp0 : prog.fnProtos "ZSTDMT_sizeof_bufferPool" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_sizeof_bufferPool" (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_bufferPool" (.structTy "ZSTDMT_bufferPool_s")))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTDMT_sizeof_seqPool" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_sizeof_seqPool (ZSTDMT_sizeof_seqPool_inferred_spec prog.tags P0) := by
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

/-- `ZSTDMT_waitForPendingJobs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTDMT_waitForAllJobsCompleted`, `ZSTDMT_releaseAllJobResources`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_waitForPendingJobs_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_waitForPendingJobs.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_waitForPendingJobs.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2880 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2880) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_waitForPendingJobs.retTy rv⌝

theorem ZSTDMT_waitForPendingJobs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTDMT_waitForPendingJobs" ++ prog.globalEnv).lookup "ZSTDMT_waitForAllJobsCompleted" = none)
    (hce0 : enumConst? prog.tags "ZSTDMT_waitForAllJobsCompleted" = none)
    (hcp0 : prog.fnProtos "ZSTDMT_waitForAllJobsCompleted" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_waitForAllJobsCompleted" (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTDMT_waitForPendingJobs" ++ prog.globalEnv).lookup "ZSTDMT_releaseAllJobResources" = none)
    (hce1 : enumConst? prog.tags "ZSTDMT_releaseAllJobResources" = none)
    (hcp1 : prog.fnProtos "ZSTDMT_releaseAllJobResources" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTDMT_releaseAllJobResources" (PCMFnSpec.handed [(.ptr (.typedef "ZSTDMT_CCtx" (.structTy "ZSTDMT_CCtx_s")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTDMT_CCtx_s") "allJobsCompleted" = some (2880, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTDMT_waitForPendingJobs" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_waitForPendingJobs (ZSTDMT_waitForPendingJobs_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdmtCompress
