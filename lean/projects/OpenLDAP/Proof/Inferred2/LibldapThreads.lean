import OpenLDAP.Code.libraries.libldap.«threads.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/threads.c`: bodies that call functions

`ldap_pvt_thread_destroy`, `ldap_pvt_thread_sleep`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenLDAP/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred2.LibldapThreads

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_int_thread_pool_shutdown`, `ldap_int_thread_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_destroy.retTy
  ghost := G0 × G1
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [] ∗
    P1 g.2 []
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_destroy.retTy rv⌝

theorem ldap_pvt_thread_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_destroy" ++ prog.globalEnv).lookup "ldap_int_thread_pool_shutdown" = none)
    (hce0 : enumConst? prog.tags "ldap_int_thread_pool_shutdown" = none)
    (hcp0 : prog.fnProtos "ldap_int_thread_pool_shutdown" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_int_thread_pool_shutdown" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ldap_pvt_thread_destroy" ++ prog.globalEnv).lookup "ldap_int_thread_destroy" = none)
    (hce1 : enumConst? prog.tags "ldap_int_thread_destroy" = none)
    (hcp1 : prog.fnProtos "ldap_int_thread_destroy" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ldap_int_thread_destroy" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_destroy" OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_destroy (ldap_pvt_thread_destroy_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨gc0, gc1⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_sleep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `sleep`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_sleep_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_sleep.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_sleep.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_sleep.retTy rv⌝

theorem ldap_pvt_thread_sleep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_sleep" ++ prog.globalEnv).lookup "sleep" = none)
    (hce0 : enumConst? prog.tags "sleep" = none)
    (hcp0 : prog.fnProtos "sleep" = some ((PCMFnSpec.handed [(.int .u32)] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.int .u32)] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.int .u32)] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "sleep" (PCMFnSpec.handed [(.int .u32)] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_sleep" OpenLDAP.Libldap.Threads.sourceTU_fn_ldap_pvt_thread_sleep (ldap_pvt_thread_sleep_inferred_spec prog.tags P0) := by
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

end OpenLDAP.Proof.Inferred2.LibldapThreads
