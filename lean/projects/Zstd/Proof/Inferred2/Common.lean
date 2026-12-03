import Zstd.Code.lib.common.«zstd_common.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/common/zstd_common.c`: bodies that call functions

`ZSTD_getErrorCode`, `ZSTD_getErrorName`.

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

namespace Zstd.Proof.Inferred2.Common

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_getErrorCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ERR_getErrorCode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_getErrorCode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Common.commonTU_fn_ZSTD_getErrorCode.params.map (·.ty)
  retTy := Zstd.Common.commonTU_fn_ZSTD_getErrorCode.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Common.commonTU_fn_ZSTD_getErrorCode.retTy rv⌝

theorem ZSTD_getErrorCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_getErrorCode" ++ prog.globalEnv).lookup "ERR_getErrorCode" = none)
    (hce0 : enumConst? prog.tags "ERR_getErrorCode" = none)
    (hcp0 : prog.fnProtos "ERR_getErrorCode" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "ERR_enum" (.typedef "ZSTD_ErrorCode" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "ERR_enum" (.typedef "ZSTD_ErrorCode" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "ERR_enum" (.typedef "ZSTD_ErrorCode" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_getErrorCode" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "ERR_enum" (.typedef "ZSTD_ErrorCode" (.int .u32))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_getErrorCode" Zstd.Common.commonTU_fn_ZSTD_getErrorCode (ZSTD_getErrorCode_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_getErrorName`: footprint inferred by `pcm_infer_fn`.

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
def ZSTD_getErrorName_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Common.commonTU_fn_ZSTD_getErrorName.params.map (·.ty)
  retTy := Zstd.Common.commonTU_fn_ZSTD_getErrorName.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Common.commonTU_fn_ZSTD_getErrorName.retTy rv⌝

theorem ZSTD_getErrorName_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_getErrorName" ++ prog.globalEnv).lookup "ERR_getErrorName" = none)
    (hce0 : enumConst? prog.tags "ERR_getErrorName" = none)
    (hcp0 : prog.fnProtos "ERR_getErrorName" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_getErrorName" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.int .i8))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_getErrorName" Zstd.Common.commonTU_fn_ZSTD_getErrorName (ZSTD_getErrorName_inferred_spec prog.tags P0) := by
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

end Zstd.Proof.Inferred2.Common
