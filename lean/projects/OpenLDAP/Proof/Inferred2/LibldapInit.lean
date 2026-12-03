import OpenLDAP.Code.libraries.libldap.«init.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/init.c`: bodies that call functions

`openldap_ldap_init_w_sysconf`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `openldap_ldap_init_w_sysconf`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `openldap_ldap_init_w_conf`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def openldap_ldap_init_w_sysconf_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Init.sourceTU_fn_openldap_ldap_init_w_sysconf.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Init.sourceTU_fn_openldap_ldap_init_w_sysconf.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Init.sourceTU_fn_openldap_ldap_init_w_sysconf.retTy rv⌝

theorem openldap_ldap_init_w_sysconf_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "openldap_ldap_init_w_sysconf" ++ prog.globalEnv).lookup "openldap_ldap_init_w_conf" = none)
    (hce0 : enumConst? prog.tags "openldap_ldap_init_w_conf" = none)
    (hcp0 : prog.fnProtos "openldap_ldap_init_w_conf" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "openldap_ldap_init_w_conf" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "openldap_ldap_init_w_sysconf" OpenLDAP.Libldap.Init.sourceTU_fn_openldap_ldap_init_w_sysconf (openldap_ldap_init_w_sysconf_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapInit
