import Zstd.Code.lib.compress.«hist.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/hist.c`: bodies that call functions

`HIST_isError`.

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

namespace Zstd.Proof.Inferred2.Hist

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HIST_isError`: footprint inferred by `pcm_infer_fn`.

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
def HIST_isError_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Hist.sourceTU_fn_HIST_isError.params.map (·.ty)
  retTy := Zstd.Hist.sourceTU_fn_HIST_isError.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Hist.sourceTU_fn_HIST_isError.retTy rv⌝

theorem HIST_isError_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "HIST_isError" ++ prog.globalEnv).lookup "ERR_isError" = none)
    (hce0 : enumConst? prog.tags "ERR_isError" = none)
    (hcp0 : prog.fnProtos "ERR_isError" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ERR_isError" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "HIST_isError" Zstd.Hist.sourceTU_fn_HIST_isError (HIST_isError_inferred_spec prog.tags P0) := by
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

end Zstd.Proof.Inferred2.Hist
