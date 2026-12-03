import OpenLDAP.Code.libraries.libldap.«abandon.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/abandon.c`: bodies that call functions

`ldap_pvt_discard`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapAbandon

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_discard`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_thread_mutex_lock`, `do_abandon`, `ldap_pvt_thread_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_discard_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Abandon.sourceTU_fn_ldap_pvt_discard.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Abandon.sourceTU_fn_ldap_pvt_discard.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.structTy "ldap_common")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.1 + 704) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.null, Val.null,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.1 + 704) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Abandon.sourceTU_fn_ldap_pvt_discard.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.structTy "ldap_common")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)))

theorem ldap_pvt_discard_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_discard" ++ prog.globalEnv).lookup "ldap_pvt_thread_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_thread_mutex_lock" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_thread_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ldap_pvt_discard" ++ prog.globalEnv).lookup "do_abandon" = none)
    (hce1 : enumConst? prog.tags "do_abandon" = none)
    (hcp1 : prog.fnProtos "do_abandon" = some ((PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.typedef "ber_int_t" (.int .i32)), (.ptr (.typedef "LDAPRequest" (.structTy "ldapreq"))), (.ptr (.ptr (.typedef "LDAPControl" (.structTy "ldapcontrol")))), (.int .i32)] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.typedef "ber_int_t" (.int .i32)), (.ptr (.typedef "LDAPRequest" (.structTy "ldapreq"))), (.ptr (.ptr (.typedef "LDAPControl" (.structTy "ldapcontrol")))), (.int .i32)] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.typedef "ber_int_t" (.int .i32)), (.ptr (.typedef "LDAPRequest" (.structTy "ldapreq"))), (.ptr (.ptr (.typedef "LDAPControl" (.structTy "ldapcontrol")))), (.int .i32)] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "do_abandon" (PCMFnSpec.handed [(.ptr (.typedef "LDAP" (.structTy "ldap"))), (.typedef "ber_int_t" (.int .i32)), (.ptr (.typedef "LDAPRequest" (.structTy "ldapreq"))), (.ptr (.ptr (.typedef "LDAPControl" (.structTy "ldapcontrol")))), (.int .i32)] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "ldap_pvt_discard" ++ prog.globalEnv).lookup "ldap_pvt_thread_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "ldap_pvt_thread_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "ldap_pvt_thread_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap") "ldc" = some (0, (.ptr (.structTy "ldap_common"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ldap_common") "ldc_req_mutex" = some (704, (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_discard" OpenLDAP.Libldap.Abandon.sourceTU_fn_ldap_pvt_discard (ldap_pvt_discard_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapAbandon
