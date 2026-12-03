import Krb5.Code.src.lib.kadm5.srv.«server_misc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kadm5/srv/server_misc.c`: bodies that call functions

`destroy_pwqual`.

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

namespace Krb5.Proof.Inferred2.LibKadm5SrvServerMisc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `destroy_pwqual`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_pwqual_free_handles`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def destroy_pwqual_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.ServerMisc.sourceTU_fn_destroy_pwqual.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.ServerMisc.sourceTU_fn_destroy_pwqual.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) g.2.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 224) (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st")))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.1, g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5Srv.ServerMisc.sourceTU_fn_destroy_pwqual.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) g.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st"))))

theorem destroy_pwqual_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "destroy_pwqual" ++ prog.globalEnv).lookup "k5_pwqual_free_handles" = none)
    (hce0 : enumConst? prog.tags "k5_pwqual_free_handles" = none)
    (hcp0 : prog.fnProtos "k5_pwqual_free_handles" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_pwqual_free_handles" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st"))))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "context" = some (16, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "qual_handles" = some (224, (.ptr (.typedef "pwqual_handle" (.ptr (.structTy "pwqual_handle_st")))))) :
    PCMBodyValid prog cfg ext n "destroy_pwqual" Krb5.LibKadm5Srv.ServerMisc.sourceTU_fn_destroy_pwqual (destroy_pwqual_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKadm5SrvServerMisc
