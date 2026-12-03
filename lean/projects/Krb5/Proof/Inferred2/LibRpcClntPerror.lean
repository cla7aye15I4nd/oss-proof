import Krb5.Code.src.lib.rpc.«clnt_perror.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/clnt_perror.c`: bodies that call functions

`get_buf`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibRpcClntPerror

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_buf`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_buf_inferred_spec (tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.ClntPerror.sourceTU_fn_get_buf.params.map (·.ty)
  retTy := Krb5.LibRpc.ClntPerror.sourceTU_fn_get_buf.retTy
  ghost := Val × G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.ptr (.int .i8)) g.1 ∗
    P0 g.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8192).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 8192).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.ClntPerror.sourceTU_fn_get_buf.retTy rv⌝

theorem get_buf_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get_buf" ++ prog.globalEnv).lookup "malloc" = none)
    (hce0 : enumConst? prog.tags "malloc" = none)
    (hcp0 : prog.fnProtos "malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hgv0 : (prog.fnStatics "get_buf" ++ prog.globalEnv).lookup "buf" = some (b0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "get_buf" Krb5.LibRpc.ClntPerror.sourceTU_fn_get_buf (get_buf_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨v0, gc0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcClntPerror
