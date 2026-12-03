import Brotli.Code.c.enc.«literal_cost.c»
import Brotli.Proof.Inferred.Dictionary
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/literal_cost.c`: bodies that call functions

`UTF8Position`.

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

namespace Brotli.Proof.Inferred2.LiteralCost

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `UTF8Position`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `brotli_min_size_t`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def UTF8Position_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.LiteralCost.sourceTU_fn_UTF8Position.params.map (·.ty)
  retTy := Brotli.LiteralCost.sourceTU_fn_UTF8Position.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .int .u64 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.LiteralCost.sourceTU_fn_UTF8Position.retTy rv⌝

theorem UTF8Position_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "UTF8Position" ++ prog.globalEnv).lookup "brotli_min_size_t" = none)
    (hce0 : enumConst? prog.tags "brotli_min_size_t" = none)
    (hcp0 : prog.fnProtos "brotli_min_size_t" = some ((Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "brotli_min_size_t" (Brotli.Proof.Inferred.Dictionary.brotli_min_size_t_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "UTF8Position" Brotli.LiteralCost.sourceTU_fn_UTF8Position (UTF8Position_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end Brotli.Proof.Inferred2.LiteralCost
