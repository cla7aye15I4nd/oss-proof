import Krb5.Code.src.lib.rpc.«rpc_dtablesize.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/rpc_dtablesize.c`: bodies that call functions

`gssrpc__rpc_dtablesize`.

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

namespace Krb5.Proof.Inferred2.LibRpcRpcDtablesize

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc__rpc_dtablesize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `sysconf`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc__rpc_dtablesize_inferred_spec (tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcDtablesize.sourceTU_fn_gssrpc__rpc_dtablesize.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcDtablesize.sourceTU_fn_gssrpc__rpc_dtablesize.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.int .i32) (.int .i32 g.1) ∗
    P0 g.2 [Val.int IntKind.i32 (BitVec.ofInt 32 4)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcDtablesize.sourceTU_fn_gssrpc__rpc_dtablesize.retTy rv⌝

theorem gssrpc__rpc_dtablesize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc__rpc_dtablesize" ++ prog.globalEnv).lookup "sysconf" = none)
    (hce0 : enumConst? prog.tags "sysconf" = none)
    (hcp0 : prog.fnProtos "sysconf" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "sysconf" (PCMFnSpec.handed [(.int .i32)] false (.int .i64) P0))
    (hen0 : enumConst? prog.tags "_SC_OPEN_MAX" = some 4)
    (hgl0 : (prog.fnStatics "gssrpc__rpc_dtablesize" ++ prog.globalEnv).lookup "_SC_OPEN_MAX" = none)
    (hgv0 : (prog.fnStatics "gssrpc__rpc_dtablesize" ++ prog.globalEnv).lookup "size" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "gssrpc__rpc_dtablesize" Krb5.LibRpc.RpcDtablesize.sourceTU_fn_gssrpc__rpc_dtablesize (gssrpc__rpc_dtablesize_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨v0, gc0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcRpcDtablesize
