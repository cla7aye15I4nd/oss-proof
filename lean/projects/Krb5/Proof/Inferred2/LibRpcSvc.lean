import Krb5.Code.src.lib.rpc.«svc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/svc.c`: bodies that call functions

`gssrpc_svcerr_weakauth`.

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

namespace Krb5.Proof.Inferred2.LibRpcSvc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_svcerr_weakauth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_svcerr_auth`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_svcerr_weakauth_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.Svc.sourceTU_fn_gssrpc_svcerr_weakauth.params.map (·.ty)
  retTy := Krb5.LibRpc.Svc.sourceTU_fn_gssrpc_svcerr_weakauth.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 5).toInt else (↑(BitVec.ofInt 32 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.Svc.sourceTU_fn_gssrpc_svcerr_weakauth.retTy rv⌝

theorem gssrpc_svcerr_weakauth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_svcerr_weakauth" ++ prog.globalEnv).lookup "gssrpc_svcerr_auth" = none)
    (hce0 : enumConst? prog.tags "gssrpc_svcerr_auth" = none)
    (hcp0 : prog.fnProtos "gssrpc_svcerr_auth" = some ((PCMFnSpec.handed [(.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.enumTy "auth_stat" true)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.enumTy "auth_stat" true)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.enumTy "auth_stat" true)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_svcerr_auth" (PCMFnSpec.handed [(.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.enumTy "auth_stat" true)] false .void P0))
    (hen0 : enumConst? prog.tags "AUTH_TOOWEAK" = some 5)
    (hgl0 : (prog.fnStatics "gssrpc_svcerr_weakauth" ++ prog.globalEnv).lookup "AUTH_TOOWEAK" = none) :
    PCMBodyValid prog cfg ext n "gssrpc_svcerr_weakauth" Krb5.LibRpc.Svc.sourceTU_fn_gssrpc_svcerr_weakauth (gssrpc_svcerr_weakauth_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcSvc
