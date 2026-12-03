import Curl.Code.lib.«connect.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/connect.c`: bodies that call functions

`Curl_cfchain_report_failed`, `Curl_conn_connect`, `Curl_timeleft_now_ms`,
`Curl_timeleft_total_now_ms`, `conn_report_stats`, `timeleft_now_ms`.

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

namespace Curl.Proof.Inferred2.LibConnect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cfchain_report_failed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_cntrl`, `conn_report_stats`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_cfchain_report_failed_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_report_failed.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_report_failed.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 8 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toNat :       Int)) +     if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toNat :       Int))),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_report_failed.retTy rv⌝

theorem Curl_cfchain_report_failed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cfchain_report_failed" ++ prog.globalEnv).lookup "Curl_conn_cf_cntrl" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_cntrl" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_cntrl" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_cntrl" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "Curl_cfchain_report_failed" ++ prog.globalEnv).lookup "conn_report_stats" = none)
    (hce1 : enumConst? prog.tags "conn_report_stats" = none)
    (hcp1 : prog.fnProtos "conn_report_stats" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "conn_report_stats" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_report_failed" Curl.Lib.Connect.sourceTU_fn_Curl_cfchain_report_failed (Curl_cfchain_report_failed_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, gc0, gc1⟩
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

/-- `Curl_conn_connect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cfchain_connect`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_connect_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_conn_connect.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_conn_connect.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.1 + 216) : Int)),  Val.int IntKind.u8 (if (g.2.2.1.toNat == 0) = true then 0 else 1), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_conn_connect.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)))

theorem Curl_conn_connect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_connect" ++ prog.globalEnv).lookup "Curl_cfchain_connect" = none)
    (hce0 : enumConst? prog.tags "Curl_cfchain_connect" = none)
    (hcp0 : prog.fnProtos "Curl_cfchain_connect" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cfchain_connect" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain"))) :
    PCMBodyValid prog cfg ext n "Curl_conn_connect" Curl.Lib.Connect.sourceTU_fn_Curl_conn_connect (Curl_conn_connect_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_timeleft_now_ms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `timeleft_now_ms`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_timeleft_now_ms_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_now_ms.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_now_ms.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_now_ms.retTy rv⌝

theorem Curl_timeleft_now_ms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_timeleft_now_ms" ++ prog.globalEnv).lookup "timeleft_now_ms" = none)
    (hce0 : enumConst? prog.tags "timeleft_now_ms" = none)
    (hcp0 : prog.fnProtos "timeleft_now_ms" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "timeleft_now_ms" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "Curl_timeleft_now_ms" Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_now_ms (Curl_timeleft_now_ms_inferred_spec prog.tags P0) := by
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

/-- `Curl_timeleft_total_now_ms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `timeleft_now_ms_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_timeleft_total_now_ms_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_total_now_ms.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_total_now_ms.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_total_now_ms.retTy rv⌝

theorem Curl_timeleft_total_now_ms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_timeleft_total_now_ms" ++ prog.globalEnv).lookup "timeleft_now_ms_int" = none)
    (hce0 : enumConst? prog.tags "timeleft_now_ms_int" = none)
    (hcp0 : prog.fnProtos "timeleft_now_ms_int" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "timeleft_now_ms_int" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "Curl_timeleft_total_now_ms" Curl.Lib.Connect.sourceTU_fn_Curl_timeleft_total_now_ms (Curl_timeleft_total_now_ms_inferred_spec prog.tags P0) := by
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

/-- `conn_report_stats`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cfchain_cntrl_report_stats`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def conn_report_stats_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_conn_report_stats.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_conn_report_stats.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_conn_report_stats.retTy rv⌝

theorem conn_report_stats_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "conn_report_stats" ++ prog.globalEnv).lookup "Curl_cfchain_cntrl_report_stats" = none)
    (hce0 : enumConst? prog.tags "Curl_cfchain_cntrl_report_stats" = none)
    (hcp0 : prog.fnProtos "Curl_cfchain_cntrl_report_stats" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cfchain_cntrl_report_stats" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "primary" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "conn_report_stats" Curl.Lib.Connect.sourceTU_fn_conn_report_stats (conn_report_stats_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `timeleft_now_ms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `timeleft_now_ms_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def timeleft_now_ms_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_timeleft_now_ms.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_timeleft_now_ms.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_timeleft_now_ms.retTy rv⌝

theorem timeleft_now_ms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "timeleft_now_ms" ++ prog.globalEnv).lookup "timeleft_now_ms_int" = none)
    (hce0 : enumConst? prog.tags "timeleft_now_ms_int" = none)
    (hcp0 : prog.fnProtos "timeleft_now_ms_int" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "timeleft_now_ms_int" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime"))), .bool] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "timeleft_now_ms" Curl.Lib.Connect.sourceTU_fn_timeleft_now_ms (timeleft_now_ms_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibConnect
