import OpenLDAP.Code.libraries.libldap.«sasl.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/sasl.c`: bodies that call functions

`ldap_pvt_sasl_generic_remove`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapSasl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_sasl_generic_remove`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_sockbuf_remove_io`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_sasl_generic_remove_inferred_spec (_tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Sasl.sourceTU_fn_ldap_pvt_sasl_generic_remove.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Sasl.sourceTU_fn_ldap_pvt_sasl_generic_remove.retTy
  ghost := BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b1 0, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 30)] ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 30)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Sasl.sourceTU_fn_ldap_pvt_sasl_generic_remove.retTy rv⌝

theorem ldap_pvt_sasl_generic_remove_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_sasl_generic_remove" ++ prog.globalEnv).lookup "ber_sockbuf_remove_io" = none)
    (hce0 : enumConst? prog.tags "ber_sockbuf_remove_io" = none)
    (hcp0 : prog.fnProtos "ber_sockbuf_remove_io" = some ((PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_sockbuf_remove_io" (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))), (.int .i32)] false (.int .i32) P0))
    (hgv1 : (prog.fnStatics "ldap_pvt_sasl_generic_remove" ++ prog.globalEnv).lookup "ldap_pvt_sockbuf_io_sasl_generic" = some (b1, (.typedef "Sockbuf_IO" (.structTy "sockbuf_io"))))
    (hgv2 : (prog.fnStatics "ldap_pvt_sasl_generic_remove" ++ prog.globalEnv).lookup "ber_sockbuf_io_debug" = some (b2, (.typedef "Sockbuf_IO" (.structTy "sockbuf_io")))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_sasl_generic_remove" OpenLDAP.Libldap.Sasl.sourceTU_fn_ldap_pvt_sasl_generic_remove (ldap_pvt_sasl_generic_remove_inferred_spec prog.tags b1 b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapSasl
