import OpenLDAP.Code.libraries.librewrite.«session.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/librewrite/session.c`: bodies that call functions

`rewrite_session_clean`, `rewrite_session_free`.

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

namespace OpenLDAP.Proof.Inferred2.LibrewriteSession

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rewrite_session_clean`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_thread_rdwr_wlock`, `rewrite_var_delete`, `ldap_pvt_thread_rdwr_wunlock`, `ldap_pvt_thread_rdwr_destroy`, `ldap_pvt_thread_mutex_unlock`, `ldap_pvt_thread_mutex_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rewrite_session_clean_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) {G5 : Type} (P5 : G5 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_clean.params.map (·.ty)
  retTy := OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_clean.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1 × G2 × G3 × G4 × G5
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "Avlnode" (.structTy "avlnode"))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))] ∗
    P1 g.2.2.2.2.2.1 [g.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))] ∗
    P3 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))] ∗
    P4 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 72) : Int))] ∗
    P5 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 72) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_clean.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "Avlnode" (.structTy "avlnode"))) g.2.2.2.1

theorem rewrite_session_clean_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp} {G5 : Type} {P5 : G5 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rewrite_session_clean" ++ prog.globalEnv).lookup "ldap_pvt_thread_rdwr_wlock" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_thread_rdwr_wlock" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_thread_rdwr_wlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_rdwr_wlock" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "rewrite_session_clean" ++ prog.globalEnv).lookup "rewrite_var_delete" = none)
    (hce1 : enumConst? prog.tags "rewrite_var_delete" = none)
    (hcp1 : prog.fnProtos "rewrite_var_delete" = some ((PCMFnSpec.handed [(.ptr (.typedef "Avlnode" (.structTy "avlnode")))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Avlnode" (.structTy "avlnode")))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Avlnode" (.structTy "avlnode")))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "rewrite_var_delete" (PCMFnSpec.handed [(.ptr (.typedef "Avlnode" (.structTy "avlnode")))] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "rewrite_session_clean" ++ prog.globalEnv).lookup "ldap_pvt_thread_rdwr_wunlock" = none)
    (hce2 : enumConst? prog.tags "ldap_pvt_thread_rdwr_wunlock" = none)
    (hcp2 : prog.fnProtos "ldap_pvt_thread_rdwr_wunlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_rdwr_wunlock" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P2))
    (hcl3 : (prog.fnStatics "rewrite_session_clean" ++ prog.globalEnv).lookup "ldap_pvt_thread_rdwr_destroy" = none)
    (hce3 : enumConst? prog.tags "ldap_pvt_thread_rdwr_destroy" = none)
    (hcp3 : prog.fnProtos "ldap_pvt_thread_rdwr_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_rdwr_destroy" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))))] false (.int .i32) P3))
    (hcl4 : (prog.fnStatics "rewrite_session_clean" ++ prog.globalEnv).lookup "ldap_pvt_thread_mutex_unlock" = none)
    (hce4 : enumConst? prog.tags "ldap_pvt_thread_mutex_unlock" = none)
    (hcp4 : prog.fnProtos "ldap_pvt_thread_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P4).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P4).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P4))
    (hcl5 : (prog.fnStatics "rewrite_session_clean" ++ prog.globalEnv).lookup "ldap_pvt_thread_mutex_destroy" = none)
    (hce5 : enumConst? prog.tags "ldap_pvt_thread_mutex_destroy" = none)
    (hcp5 : prog.fnProtos "ldap_pvt_thread_mutex_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P5).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P5).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P5).variadic))
    (hcv5 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_mutex_destroy" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P5))
    (hfl0 : fieldLayout? prog.tags (.structTy "rewrite_session") "ls_vars_mutex" = some (16, (.typedef "ldap_pvt_thread_rdwr_t" (.typedef "ldap_int_thread_rdwr_t" (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))]))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "rewrite_session") "ls_vars" = some (8, (.ptr (.typedef "Avlnode" (.structTy "avlnode")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "rewrite_session") "ls_mutex" = some (72, (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "rewrite_session_clean" OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_clean (rewrite_session_clean_inferred_spec prog.tags P0 P1 P2 P3 P4 P5) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  have _hcv5 := hcv5 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1, gc2, gc3, gc4, gc5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rewrite_session_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_thread_mutex_lock`, `rewrite_session_clean`, `ber_memfree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rewrite_session_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_free.params.map (·.ty)
  retTy := OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_free.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 72) : Int))] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_free.retTy rv⌝

theorem rewrite_session_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rewrite_session_free" ++ prog.globalEnv).lookup "ldap_pvt_thread_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_thread_mutex_lock" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_thread_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "rewrite_session_free" ++ prog.globalEnv).lookup "rewrite_session_clean" = none)
    (hce1 : enumConst? prog.tags "rewrite_session_clean" = none)
    (hcp1 : prog.fnProtos "rewrite_session_clean" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "rewrite_session_clean" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "rewrite_session_free" ++ prog.globalEnv).lookup "ber_memfree" = none)
    (hce2 : enumConst? prog.tags "ber_memfree" = none)
    (hcp2 : prog.fnProtos "ber_memfree" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ber_memfree" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "rewrite_session") "ls_mutex" = some (72, (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "rewrite_session_free" OpenLDAP.Librewrite.Session.sourceTU_fn_rewrite_session_free (rewrite_session_free_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibrewriteSession
