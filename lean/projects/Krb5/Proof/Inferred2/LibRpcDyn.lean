import Krb5.Code.src.lib.rpc.«dyn.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/dyn.c`: bodies that call functions

`gssrpcint_DynAdd`.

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

namespace Krb5.Proof.Inferred2.LibRpcDyn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpcint_DynAdd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `gssrpcint_DynPut`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpcint_DynAdd_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.Dyn.sourceTU_fn_gssrpcint_DynAdd.params.map (·.ty)
  retTy := Krb5.LibRpc.Dyn.sourceTU_fn_gssrpcint_DynAdd.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.1.toInt + 1 ∧ g.2.2.2.2.1.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 12) (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.Dyn.sourceTU_fn_gssrpcint_DynAdd.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32)

theorem gssrpcint_DynAdd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpcint_DynAdd" ++ prog.globalEnv).lookup "gssrpcint_DynPut" = none)
    (hce0 : enumConst? prog.tags "gssrpcint_DynPut" = none)
    (hcp0 : prog.fnProtos "gssrpcint_DynPut" = some ((PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.ptr .void), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.ptr .void), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.ptr .void), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpcint_DynPut" (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.ptr .void), (.int .i32)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_DynObject") "num_el" = some (12, (.int .i32))) :
    PCMBodyValid prog cfg ext n "gssrpcint_DynAdd" Krb5.LibRpc.Dyn.sourceTU_fn_gssrpcint_DynAdd (gssrpcint_DynAdd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcDyn
