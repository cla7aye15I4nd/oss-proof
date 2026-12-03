import OpenLDAP.Code.libraries.libldap.«tpool.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/tpool.c`: bodies that call functions

`ldap_pvt_thread_pool_destroy`, `ldap_pvt_thread_pool_idle`, `ldap_pvt_thread_pool_init`,
`ldap_pvt_thread_pool_pause`, `ldap_pvt_thread_pool_pausewait`, `ldap_pvt_thread_pool_unidle`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapTpool

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_thread_pool_close`, `ldap_pvt_thread_pool_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_pool_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_destroy.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_destroy.retTy rv⌝

theorem ldap_pvt_thread_pool_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_pool_destroy" ++ prog.globalEnv).lookup "ldap_pvt_thread_pool_close" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_thread_pool_close" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_thread_pool_close" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_pool_close" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ldap_pvt_thread_pool_destroy" ++ prog.globalEnv).lookup "ldap_pvt_thread_pool_free" = none)
    (hce1 : enumConst? prog.tags "ldap_pvt_thread_pool_free" = none)
    (hcp1 : prog.fnProtos "ldap_pvt_thread_pool_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_pool_free" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_destroy" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_destroy (ldap_pvt_thread_pool_destroy_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_idle`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `handle_pause`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_pool_idle_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_idle.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_idle.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toNat :           Int)) -         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :           Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          ((if IntKind.i32.signed = true then            (BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toInt           else            (↑(BitVec.ofInt IntKind.i32.bits                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt                else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toNat :             Int)) -           if IntKind.i32.signed = true then            (BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt           else            (↑(BitVec.ofInt IntKind.i32.bits                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt                else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :             Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_idle.retTy rv⌝

theorem ldap_pvt_thread_pool_idle_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_pool_idle" ++ prog.globalEnv).lookup "handle_pause" = none)
    (hce0 : enumConst? prog.tags "handle_pause" = none)
    (hcp0 : prog.fnProtos "handle_pause" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "handle_pause" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_idle" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_idle (ldap_pvt_thread_pool_idle_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_thread_pool_init_q`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_pool_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_init.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.i32 g.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_init.retTy rv⌝

theorem ldap_pvt_thread_pool_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_pool_init" ++ prog.globalEnv).lookup "ldap_pvt_thread_pool_init_q" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_thread_pool_init_q" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_thread_pool_init_q" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_pool_init_q" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_init" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_init (ldap_pvt_thread_pool_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_pause`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `handle_pause`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_pool_pause_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pause.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pause.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 64).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 64).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pause.retTy rv⌝

theorem ldap_pvt_thread_pool_pause_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_pool_pause" ++ prog.globalEnv).lookup "handle_pause" = none)
    (hce0 : enumConst? prog.tags "handle_pause" = none)
    (hcp0 : prog.fnProtos "handle_pause" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "handle_pause" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_pause" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pause (ldap_pvt_thread_pool_pause_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_pausewait`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `handle_pause`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_pool_pausewait_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausewait.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausewait.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausewait.retTy rv⌝

theorem ldap_pvt_thread_pool_pausewait_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_pool_pausewait" ++ prog.globalEnv).lookup "handle_pause" = none)
    (hce0 : enumConst? prog.tags "handle_pause" = none)
    (hcp0 : prog.fnProtos "handle_pause" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "handle_pause" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_pausewait" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausewait (ldap_pvt_thread_pool_pausewait_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_unidle`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `handle_pause`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_pool_unidle_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_unidle.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_unidle.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toNat :           Int)) -         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :           Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          ((if IntKind.i32.signed = true then            (BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toInt           else            (↑(BitVec.ofInt IntKind.i32.bits                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt                else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))).toNat :             Int)) -           if IntKind.i32.signed = true then            (BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt           else            (↑(BitVec.ofInt IntKind.i32.bits                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt                else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :             Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_unidle.retTy rv⌝

theorem ldap_pvt_thread_pool_unidle_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_pool_unidle" ++ prog.globalEnv).lookup "handle_pause" = none)
    (hce0 : enumConst? prog.tags "handle_pause" = none)
    (hcp0 : prog.fnProtos "handle_pause" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "handle_pause" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s"))))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_unidle" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_unidle (ldap_pvt_thread_pool_unidle_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapTpool
