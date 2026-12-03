import Curl.Code.lib.«tftp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/tftp.c`: bodies that call functions

`tftp_pollset`, `tftp_state_timeout`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibTftp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tftp_pollset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_pollset_change`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tftp_pollset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_tftp_pollset.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_tftp_pollset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 256) g.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_tftp_pollset.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 256) g.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.1)

theorem tftp_pollset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tftp_pollset" ++ prog.globalEnv).lookup "Curl_pollset_change" = none)
    (hce0 : enumConst? prog.tags "Curl_pollset_change" = none)
    (hcp0 : prog.fnProtos "Curl_pollset_change" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pollset_change" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "tftp_pollset" Curl.Lib.Tftp.sourceTU_fn_tftp_pollset (tftp_pollset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, gc0⟩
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

/-- `tftp_state_timeout`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `Curl_timeleft_ms`, `time`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tftp_state_timeout_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Tftp.sourceTU_fn_tftp_state_timeout.params.map (·.ty)
  retTy := Curl.Lib.Tftp.sourceTU_fn_tftp_state_timeout.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × BitVec 64 × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 312 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ (-9223372036854775808 ≤ g.2.2.2.2.2.2.2.1.toInt + g.2.2.2.2.2.2.1.toInt.bmod 18446744073709551616 ∧  g.2.2.2.2.2.2.2.1.toInt + g.2.2.2.2.2.2.1.toInt.bmod 18446744073709551616 ≤ 9223372036854775807)⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 272) (.typedef "tftp_state_t" (.int .u32)) ∗
    PointsToAny tags g.1 (g.2.1 + 280) (.typedef "tftp_error_t" (.int .i32)) ∗
    PointsTo tags g.1 (g.2.1 + 288) g.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 304) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 312) (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "tftp_event_t" (.int .i32)) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.null] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Tftp.sourceTU_fn_tftp_state_timeout.retTy rv⌝

theorem tftp_state_timeout_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "tftp_state_timeout" ++ prog.globalEnv).lookup "Curl_timeleft_ms" = none)
    (hce0 : enumConst? prog.tags "Curl_timeleft_ms" = none)
    (hcp0 : prog.fnProtos "Curl_timeleft_ms" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_timeleft_ms" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0))
    (hcl1 : (prog.fnStatics "tftp_state_timeout" ++ prog.globalEnv).lookup "time" = none)
    (hce1 : enumConst? prog.tags "time" = none)
    (hcp1 : prog.fnProtos "time" = some ((PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "time" (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "tftp_conn") "data" = some (288, (.ptr (.structTy "Curl_easy"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "tftp_conn") "error" = some (280, (.typedef "tftp_error_t" (.int .i32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "tftp_conn") "state" = some (272, (.typedef "tftp_state_t" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "tftp_conn") "rx_time" = some (312, (.typedef "time_t" (.typedef "__time_t" (.int .i64)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "tftp_conn") "retry_time" = some (304, (.int .i32)))
    (hen0 : enumConst? prog.tags "TFTP_EVENT_NONE" = some (-1))
    (hgl0 : (prog.fnStatics "tftp_state_timeout" ++ prog.globalEnv).lookup "TFTP_EVENT_NONE" = none)
    (hen1 : enumConst? prog.tags "TFTP_ERR_TIMEOUT" = some (-99))
    (hgl1 : (prog.fnStatics "tftp_state_timeout" ++ prog.globalEnv).lookup "TFTP_ERR_TIMEOUT" = none)
    (hen2 : enumConst? prog.tags "TFTP_STATE_FIN" = some 3)
    (hgl2 : (prog.fnStatics "tftp_state_timeout" ++ prog.globalEnv).lookup "TFTP_STATE_FIN" = none)
    (hen3 : enumConst? prog.tags "TFTP_EVENT_TIMEOUT" = some 7)
    (hgl3 : (prog.fnStatics "tftp_state_timeout" ++ prog.globalEnv).lookup "TFTP_EVENT_TIMEOUT" = none) :
    PCMBodyValid prog cfg ext n "tftp_state_timeout" Curl.Lib.Tftp.sourceTU_fn_tftp_state_timeout (tftp_state_timeout_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v5, v4, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibTftp
