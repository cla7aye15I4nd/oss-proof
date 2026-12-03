import Krb5.Code.src.lib.kdb.«kdb_log.c»
import Krb5.Proof.Inferred.LibKdbKdbLog
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kdb/kdb_log.c`: bodies that call functions

`get_sno_status`, `ulog_get_sno_status`, `ulog_set_role`, `unlock_ulog`.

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

namespace Krb5.Proof.Inferred2.LibKdbKdbLog

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_sno_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `time_equal`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `check_sno`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_sno_status_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbLog.sourceTU_fn_get_sno_status.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbLog.sourceTU_fn_get_sno_status.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 20) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.1 (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbLog.sourceTU_fn_get_sno_status.retTy rv⌝

theorem get_sno_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get_sno_status" ++ prog.globalEnv).lookup "check_sno" = none)
    (hce0 : enumConst? prog.tags "check_sno" = none)
    (hcp0 : prog.fnProtos "check_sno" = some ((PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "kdbe_time_t" (.structTy "kdbe_time_t"))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "kdbe_time_t" (.structTy "kdbe_time_t"))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "kdbe_time_t" (.structTy "kdbe_time_t"))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "check_sno" (PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "kdbe_time_t" (.structTy "kdbe_time_t"))))] false (.typedef "krb5_boolean" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "get_sno_status" ++ prog.globalEnv).lookup "time_equal" = none)
    (hce1 : enumConst? prog.tags "time_equal" = none)
    (hcp1 : prog.fnProtos "time_equal" = some ((Krb5.Proof.Inferred.LibKdbKdbLog.time_equal_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibKdbKdbLog.time_equal_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibKdbKdbLog.time_equal_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "time_equal" (Krb5.Proof.Inferred.LibKdbKdbLog.time_equal_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kdb_log_context") "ulog" = some (8, (.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdb_last_t") "last_sno" = some (0, (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "kdb_hlog") "kdb_last_sno" = some (32, (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "kdb_hlog") "kdb_num" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "kdb_hlog") "kdb_first_sno" = some (28, (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "kdb_last_t") "last_time" = some (4, (.typedef "kdbe_time_t" (.structTy "kdbe_time_t"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "kdb_hlog") "kdb_last_time" = some (20, (.typedef "kdbe_time_t" (.structTy "kdbe_time_t"))))
    (hen0 : enumConst? prog.tags "UPDATE_FULL_RESYNC_NEEDED" = some 2)
    (hgl0 : (prog.fnStatics "get_sno_status" ++ prog.globalEnv).lookup "UPDATE_FULL_RESYNC_NEEDED" = none)
    (hen1 : enumConst? prog.tags "UPDATE_OK" = some 0)
    (hgl1 : (prog.fnStatics "get_sno_status" ++ prog.globalEnv).lookup "UPDATE_OK" = none)
    (hen2 : enumConst? prog.tags "UPDATE_NIL" = some 4)
    (hgl2 : (prog.fnStatics "get_sno_status" ++ prog.globalEnv).lookup "UPDATE_NIL" = none) :
    PCMBodyValid prog cfg ext n "get_sno_status" Krb5.LibKdb.KdbLog.sourceTU_fn_get_sno_status (get_sno_status_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, v5, v6, v3, v7, v8, v4, v2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ulog_get_sno_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `lock_ulog`, `get_sno_status`, `unlock_ulog`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ulog_get_sno_status_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_get_sno_status.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_get_sno_status.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.2.2.1 (.ptr (.structTy "_kdb_log_context")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)] ∗
    P1 g.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_get_sno_status.retTy rv⌝

theorem ulog_get_sno_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ulog_get_sno_status" ++ prog.globalEnv).lookup "lock_ulog" = none)
    (hce0 : enumConst? prog.tags "lock_ulog" = none)
    (hcp0 : prog.fnProtos "lock_ulog" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "lock_ulog" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "ulog_get_sno_status" ++ prog.globalEnv).lookup "get_sno_status" = none)
    (hce1 : enumConst? prog.tags "get_sno_status" = none)
    (hcp1 : prog.fnProtos "get_sno_status" = some ((PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.ptr (.const_ (.typedef "kdb_last_t" (.structTy "kdb_last_t"))))] false (.typedef "update_status_t" (.enumTy "update_status_t" true)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.ptr (.const_ (.typedef "kdb_last_t" (.structTy "kdb_last_t"))))] false (.typedef "update_status_t" (.enumTy "update_status_t" true)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.ptr (.const_ (.typedef "kdb_last_t" (.structTy "kdb_last_t"))))] false (.typedef "update_status_t" (.enumTy "update_status_t" true)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "get_sno_status" (PCMFnSpec.handed [(.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))), (.ptr (.const_ (.typedef "kdb_last_t" (.structTy "kdb_last_t"))))] false (.typedef "update_status_t" (.enumTy "update_status_t" true)) P1))
    (hcl2 : (prog.fnStatics "ulog_get_sno_status" ++ prog.globalEnv).lookup "unlock_ulog" = none)
    (hce2 : enumConst? prog.tags "unlock_ulog" = none)
    (hcp2 : prog.fnProtos "unlock_ulog" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "unlock_ulog" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdblog_context" = some (176, (.ptr (.structTy "_kdb_log_context"))))
    (hen0 : enumConst? prog.tags "UPDATE_ERROR" = some 1)
    (hgl0 : (prog.fnStatics "ulog_get_sno_status" ++ prog.globalEnv).lookup "UPDATE_ERROR" = none) :
    PCMBodyValid prog cfg ext n "ulog_get_sno_status" Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_get_sno_status (ulog_get_sno_status_inferred_spec prog.tags P0 P1 P2) := by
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

/-- `ulog_set_role`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `create_log_context`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ulog_set_role_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_set_role.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_set_role.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 176 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.2.2.2.1 (.ptr (.structTy "_kdb_log_context")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "iprop_role" (.enumTy "iprop_role" true)) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_set_role.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.2.2.2.1 (.ptr (.structTy "_kdb_log_context")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "iprop_role" (.enumTy "iprop_role" true))

theorem ulog_set_role_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ulog_set_role" ++ prog.globalEnv).lookup "create_log_context" = none)
    (hce0 : enumConst? prog.tags "create_log_context" = none)
    (hcp0 : prog.fnProtos "create_log_context" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false (.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false (.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false (.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "create_log_context" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false (.ptr (.typedef "kdb_log_context" (.structTy "_kdb_log_context"))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdblog_context" = some (176, (.ptr (.structTy "_kdb_log_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kdb_log_context") "iproprole" = some (0, (.typedef "iprop_role" (.enumTy "iprop_role" true)))) :
    PCMBodyValid prog cfg ext n "ulog_set_role" Krb5.LibKdb.KdbLog.sourceTU_fn_ulog_set_role (ulog_set_role_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `unlock_ulog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `lock_ulog`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def unlock_ulog_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbLog.sourceTU_fn_unlock_ulog.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbLog.sourceTU_fn_unlock_ulog.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbLog.sourceTU_fn_unlock_ulog.retTy rv⌝

theorem unlock_ulog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "unlock_ulog" ++ prog.globalEnv).lookup "lock_ulog" = none)
    (hce0 : enumConst? prog.tags "lock_ulog" = none)
    (hcp0 : prog.fnProtos "lock_ulog" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "lock_ulog" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "unlock_ulog" Krb5.LibKdb.KdbLog.sourceTU_fn_unlock_ulog (unlock_ulog_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKdbKdbLog
