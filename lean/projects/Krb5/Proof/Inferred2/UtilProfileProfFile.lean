import Krb5.Code.src.util.profile.«prof_file.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/profile/prof_file.c`: bodies that call functions

`make_hard_link`, `profile_close_file`, `profile_dereference_data`,
`profile_dereference_data_locked`, `profile_flush_file_data`, `profile_flush_file_data_to_file`,
`profile_free_file`, `profile_update_file_data`, `r_access`, `rw_access`.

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

namespace Krb5.Proof.Inferred2.UtilProfileProfFile

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `make_hard_link`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `link`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def make_hard_link_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_make_hard_link.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_make_hard_link.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_make_hard_link.retTy rv⌝

theorem make_hard_link_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "make_hard_link" ++ prog.globalEnv).lookup "link" = none)
    (hce0 : enumConst? prog.tags "link" = none)
    (hcp0 : prog.fnProtos "link" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "link" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "make_hard_link" Krb5.UtilProfile.ProfFile.sourceTU_fn_make_hard_link (make_hard_link_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_close_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_flush_file_data`, `profile_free_file`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_close_file_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_close_file.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_close_file.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "prf_magic_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "_prf_data_t")) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_close_file.retTy rv⌝

theorem profile_close_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_close_file" ++ prog.globalEnv).lookup "profile_flush_file_data" = none)
    (hce0 : enumConst? prog.tags "profile_flush_file_data" = none)
    (hcp0 : prog.fnProtos "profile_flush_file_data" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false (.typedef "errcode_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false (.typedef "errcode_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false (.typedef "errcode_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_flush_file_data" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false (.typedef "errcode_t" (.int .i64)) P0))
    (hcl1 : (prog.fnStatics "profile_close_file" ++ prog.globalEnv).lookup "profile_free_file" = none)
    (hce1 : enumConst? prog.tags "profile_free_file" = none)
    (hcp1 : prog.fnProtos "profile_free_file" = some ((PCMFnSpec.handed [(.typedef "prf_file_t" (.ptr (.structTy "_prf_file_t")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "prf_file_t" (.ptr (.structTy "_prf_file_t")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "prf_file_t" (.ptr (.structTy "_prf_file_t")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "profile_free_file" (PCMFnSpec.handed [(.typedef "prf_file_t" (.ptr (.structTy "_prf_file_t")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_prf_file_t") "magic" = some (0, (.typedef "prf_magic_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_prf_file_t") "data" = some (8, (.ptr (.structTy "_prf_data_t")))) :
    PCMBodyValid prog cfg ext n "profile_close_file" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_close_file (profile_close_file_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_dereference_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`, `profile_dereference_data_locked`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_dereference_data_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data.retTy
  ghost := BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr b1 (Int64.ofInt (↑(0 + 8) : Int))] ∗
    P1 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2 [Val.ptr b1 (Int64.ofInt (↑(0 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data.retTy rv⌝

theorem profile_dereference_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_dereference_data" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hcl1 : (prog.fnStatics "profile_dereference_data" ++ prog.globalEnv).lookup "profile_dereference_data_locked" = none)
    (hce1 : enumConst? prog.tags "profile_dereference_data_locked" = none)
    (hcp1 : prog.fnProtos "profile_dereference_data_locked" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "profile_dereference_data_locked" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P1))
    (hcl2 : (prog.fnStatics "profile_dereference_data" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "global_shared_profile_data") "mutex" = some (8, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv1 : (prog.fnStatics "profile_dereference_data" ++ prog.globalEnv).lookup "krb5int_profile_shared_data" = some (b1, (.structTy "global_shared_profile_data"))) :
    PCMBodyValid prog cfg ext n "profile_dereference_data" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data (profile_dereference_data_inferred_spec prog.tags b1 P0 P1 P2) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_dereference_data_locked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `profile_free_file_data`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_dereference_data_locked_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data_locked.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data_locked.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.1.toInt + -1 ∧ g.2.2.1.toInt + -1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 136) (.int .i32) (.int .i32 g.2.2.1) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data_locked.retTy rv⌝

theorem profile_dereference_data_locked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_dereference_data_locked" ++ prog.globalEnv).lookup "profile_free_file_data" = none)
    (hce0 : enumConst? prog.tags "profile_free_file_data" = none)
    (hcp0 : prog.fnProtos "profile_free_file_data" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_free_file_data" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_prf_data_t") "refcount" = some (136, (.int .i32))) :
    PCMBodyValid prog cfg ext n "profile_dereference_data_locked" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_dereference_data_locked (profile_dereference_data_locked_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_flush_file_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`, `k5_mutex_unlock`, `write_data_to_file`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_flush_file_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 32 × BitVec 8 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "prf_magic_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.const_ (.int .i8)) (.int .i8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 152) : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data.retTy rv⌝

theorem profile_flush_file_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_flush_file_data" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hcl1 : (prog.fnStatics "profile_flush_file_data" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hcl2 : (prog.fnStatics "profile_flush_file_data" ++ prog.globalEnv).lookup "write_data_to_file" = none)
    (hce2 : enumConst? prog.tags "write_data_to_file" = none)
    (hcp2 : prog.fnProtos "write_data_to_file" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P2).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P2).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "write_data_to_file" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_prf_data_t") "magic" = some (0, (.typedef "prf_magic_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_prf_data_t") "filespec" = some (152, (.array (.const_ (.int .i8)) (some 15))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_prf_data_t") "lock" = some (8, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_prf_data_t") "flags" = some (80, (.int .i32))) :
    PCMBodyValid prog cfg ext n "profile_flush_file_data" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data (profile_flush_file_data_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_flush_file_data_to_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`, `write_data_to_file`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_flush_file_data_to_file_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data_to_file.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data_to_file.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "prf_magic_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data_to_file.retTy rv⌝

theorem profile_flush_file_data_to_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_flush_file_data_to_file" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hcl1 : (prog.fnStatics "profile_flush_file_data_to_file" ++ prog.globalEnv).lookup "write_data_to_file" = none)
    (hce1 : enumConst? prog.tags "write_data_to_file" = none)
    (hcp1 : prog.fnProtos "write_data_to_file" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P1).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P1).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "write_data_to_file" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.typedef "errcode_t" (.int .i64)) P1))
    (hcl2 : (prog.fnStatics "profile_flush_file_data_to_file" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_prf_data_t") "magic" = some (0, (.typedef "prf_magic_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_prf_data_t") "lock" = some (8, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "profile_flush_file_data_to_file" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_flush_file_data_to_file (profile_flush_file_data_to_file_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_free_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_dereference_data`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_free_file_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_free_file.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_free_file.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "_prf_data_t")) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_free_file.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "_prf_data_t")) g.2.2.2.1

theorem profile_free_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_free_file" ++ prog.globalEnv).lookup "profile_dereference_data" = none)
    (hce0 : enumConst? prog.tags "profile_dereference_data" = none)
    (hcp0 : prog.fnProtos "profile_dereference_data" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_dereference_data" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t")))] false .void P0))
    (hcl1 : (prog.fnStatics "profile_free_file" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_prf_file_t") "data" = some (8, (.ptr (.structTy "_prf_data_t")))) :
    PCMBodyValid prog cfg ext n "profile_free_file" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_free_file (profile_free_file_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_update_file_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`, `profile_update_file_data_locked`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_update_file_data_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_update_file_data.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_update_file_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_update_file_data.retTy rv⌝

theorem profile_update_file_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_update_file_data" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hcl1 : (prog.fnStatics "profile_update_file_data" ++ prog.globalEnv).lookup "profile_update_file_data_locked" = none)
    (hce1 : enumConst? prog.tags "profile_update_file_data_locked" = none)
    (hcp1 : prog.fnProtos "profile_update_file_data_locked" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.ptr (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P1).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.ptr (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P1).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.ptr (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "profile_update_file_data_locked" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.ptr (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P1))
    (hcl2 : (prog.fnStatics "profile_update_file_data" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_prf_data_t") "lock" = some (8, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "profile_update_file_data" Krb5.UtilProfile.ProfFile.sourceTU_fn_profile_update_file_data (profile_update_file_data_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `r_access`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `access`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def r_access_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_r_access.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_r_access.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 4)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_r_access.retTy rv⌝

theorem r_access_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "r_access" ++ prog.globalEnv).lookup "access" = none)
    (hce0 : enumConst? prog.tags "access" = none)
    (hcp0 : prog.fnProtos "access" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "access" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "r_access" Krb5.UtilProfile.ProfFile.sourceTU_fn_r_access (r_access_inferred_spec prog.tags P0) := by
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

/-- `rw_access`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `access`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rw_access_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfFile.sourceTU_fn_rw_access.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfFile.sourceTU_fn_rw_access.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfFile.sourceTU_fn_rw_access.retTy rv⌝

theorem rw_access_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rw_access" ++ prog.globalEnv).lookup "access" = none)
    (hce0 : enumConst? prog.tags "access" = none)
    (hcp0 : prog.fnProtos "access" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "access" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "rw_access" Krb5.UtilProfile.ProfFile.sourceTU_fn_rw_access (rw_access_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.UtilProfileProfFile
