import Krb5.Code.src.lib.rpc.«svc_auth_gssapi.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/svc_auth_gssapi.c`: bodies that call functions

`svc_auth_gssapi_destroy`.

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

namespace Krb5.Proof.Inferred2.LibRpcSvcAuthGssapi

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `svc_auth_gssapi_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `destroy_client`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def svc_auth_gssapi_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_svc_auth_gssapi_destroy.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_svc_auth_gssapi_destroy.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_svc_auth_gssapi_destroy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem svc_auth_gssapi_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "svc_auth_gssapi_destroy" ++ prog.globalEnv).lookup "destroy_client" = none)
    (hce0 : enumConst? prog.tags "destroy_client" = none)
    (hcp0 : prog.fnProtos "destroy_client" = some ((PCMFnSpec.handed [(.ptr (.typedef "svc_auth_gssapi_data" (.structTy "_svc_auth_gssapi_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "svc_auth_gssapi_data" (.structTy "_svc_auth_gssapi_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "svc_auth_gssapi_data" (.structTy "_svc_auth_gssapi_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "destroy_client" (PCMFnSpec.handed [(.ptr (.typedef "svc_auth_gssapi_data" (.structTy "_svc_auth_gssapi_data")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "SVCAUTH") "svc_ah_private" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "svc_auth_gssapi_destroy" Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_svc_auth_gssapi_destroy (svc_auth_gssapi_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcSvcAuthGssapi
