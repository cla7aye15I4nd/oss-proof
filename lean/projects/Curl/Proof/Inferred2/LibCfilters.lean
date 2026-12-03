import Curl.Code.lib.«cfilters.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/cfilters.c`: bodies that call functions

`Curl_cfchain_cleanup`, `Curl_cfchain_cntrl_report_stats`, `Curl_cfchain_flush`,
`Curl_cfchain_reset`, `Curl_conn_cntrl_update_info`, `Curl_conn_do_maintenance`,
`Curl_conn_ev_data_done`, `Curl_conn_ev_data_pause`, `Curl_conn_ev_data_setup`,
`Curl_conn_get_ip_info`, `Curl_conn_get_transport`, `Curl_conn_http_version`, `cf_bufq_reader`,
`cf_bufq_writer`, `cf_cntrl_all`.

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

namespace Curl.Proof.Inferred2.LibCfilters

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cfchain_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cfchain_reset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_cfchain_cleanup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cleanup.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cleanup.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "connectdata")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "Curl_cfchain")) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cleanup.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "connectdata")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "Curl_cfchain"))

theorem Curl_cfchain_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cfchain_cleanup" ++ prog.globalEnv).lookup "Curl_cfchain_reset" = none)
    (hce0 : enumConst? prog.tags "Curl_cfchain_reset" = none)
    (hcp0 : prog.fnProtos "Curl_cfchain_reset" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cfchain_reset" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "parent" = some (16, (.ptr (.structTy "Curl_cfchain")))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_cleanup" Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cleanup (Curl_cfchain_cleanup_inferred_spec prog.tags P0) := by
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

/-- `Curl_cfchain_cntrl_report_stats`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_cntrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_cfchain_cntrl_report_stats_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cntrl_report_stats.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cntrl_report_stats.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toNat :       Int)) +     if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))).toNat :       Int))),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cntrl_report_stats.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1

theorem Curl_cfchain_cntrl_report_stats_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cfchain_cntrl_report_stats" ++ prog.globalEnv).lookup "Curl_conn_cf_cntrl" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_cntrl" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_cntrl" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_cntrl" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_cntrl_report_stats" Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_cntrl_report_stats (Curl_cfchain_cntrl_report_stats_inferred_spec prog.tags P0) := by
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

/-- `Curl_cfchain_flush`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_cntrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_cfchain_flush_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_flush.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_flush.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toNat :       Int)) +     if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))).toNat :       Int))),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_flush.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1

theorem Curl_cfchain_flush_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cfchain_flush" ++ prog.globalEnv).lookup "Curl_conn_cf_cntrl" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_cntrl" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_cntrl" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_cntrl" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_flush" Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_flush (Curl_cfchain_flush_inferred_spec prog.tags P0) := by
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

/-- `Curl_cfchain_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_discard_chain`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_cfchain_reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_reset.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_reset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "curl_socket_t" (.int .i32)) ∗
    PointsToRW tags g.1 (g.2.1 + 44) (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "curl_socket_t" (.int .i32)) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .u8)

theorem Curl_cfchain_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cfchain_reset" ++ prog.globalEnv).lookup "Curl_conn_cf_discard_chain" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_discard_chain" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_discard_chain" = some ((PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_cfilter"))), (.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_cfilter"))), (.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_cfilter"))), (.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_discard_chain" (PCMFnSpec.handed [(.ptr (.ptr (.structTy "Curl_cfilter"))), (.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_start_ms" = some (24, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "ipv6" = some (44, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1))) :
    PCMBodyValid prog cfg ext n "Curl_cfchain_reset" Curl.Lib.Cfilters.sourceTU_fn_Curl_cfchain_reset (Curl_cfchain_reset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v2, gc0⟩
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

/-- `Curl_conn_cntrl_update_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cf_cntrl_all`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_conn_cntrl_update_info_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_cntrl_update_info.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_cntrl_update_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toNat :       Int)) +     if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toNat :       Int))),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_cntrl_update_info.retTy rv⌝

theorem Curl_conn_cntrl_update_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_cntrl_update_info" ++ prog.globalEnv).lookup "cf_cntrl_all" = none)
    (hce0 : enumConst? prog.tags "cf_cntrl_all" = none)
    (hcp0 : prog.fnProtos "cf_cntrl_all" = some ((PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cf_cntrl_all" (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_conn_cntrl_update_info" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_cntrl_update_info (Curl_conn_cntrl_update_info_inferred_spec prog.tags P0) := by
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

/-- `Curl_conn_do_maintenance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_cntrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_do_maintenance_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_do_maintenance.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_do_maintenance.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 256).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 256).toNat : Int))).toNat :       Int)) +     if IntKind.i32.signed = true then      (BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))).toNat :       Int))),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_do_maintenance.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1

theorem Curl_conn_do_maintenance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_do_maintenance" ++ prog.globalEnv).lookup "Curl_conn_cf_cntrl" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_cntrl" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_cntrl" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_cntrl" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_do_maintenance" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_do_maintenance (Curl_conn_do_maintenance_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_ev_data_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cf_cntrl_all`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_ev_data_done_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_done.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_done.retTy
  ghost := BlockId × Nat × BitVec 8 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 7),  ofIntCast IntKind.i32 (if IntKind.u8.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_done.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.1

theorem Curl_conn_ev_data_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_ev_data_done" ++ prog.globalEnv).lookup "cf_cntrl_all" = none)
    (hce0 : enumConst? prog.tags "cf_cntrl_all" = none)
    (hcp0 : prog.fnProtos "cf_cntrl_all" = some ((PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cf_cntrl_all" (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_ev_data_done" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_done (Curl_conn_ev_data_done_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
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

/-- `Curl_conn_ev_data_pause`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cf_cntrl_all`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_ev_data_pause_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_pause.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_pause.retTy
  ghost := BlockId × Nat × BitVec 8 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 6),  ofIntCast IntKind.i32 (if IntKind.u8.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_pause.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.1

theorem Curl_conn_ev_data_pause_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_ev_data_pause" ++ prog.globalEnv).lookup "cf_cntrl_all" = none)
    (hce0 : enumConst? prog.tags "cf_cntrl_all" = none)
    (hcp0 : prog.fnProtos "cf_cntrl_all" = some ((PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cf_cntrl_all" (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_ev_data_pause" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_pause (Curl_conn_ev_data_pause_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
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

/-- `Curl_conn_ev_data_setup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cf_cntrl_all`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_ev_data_setup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_setup.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_setup.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 4), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_setup.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.1

theorem Curl_conn_ev_data_setup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_ev_data_setup" ++ prog.globalEnv).lookup "cf_cntrl_all" = none)
    (hce0 : enumConst? prog.tags "cf_cntrl_all" = none)
    (hcp0 : prog.fnProtos "cf_cntrl_all" = some ((PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cf_cntrl_all" (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_ev_data_setup" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_ev_data_setup (Curl_conn_ev_data_setup_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_ip_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_get_ip_info`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_get_ip_info_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_ip_info.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_ip_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_ip_info.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.1

theorem Curl_conn_get_ip_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_get_ip_info" ++ prog.globalEnv).lookup "Curl_conn_cf_get_ip_info" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_get_ip_info" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_get_ip_info" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool), (.ptr (.structTy "ip_quadruple"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool), (.ptr (.structTy "ip_quadruple"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool), (.ptr (.structTy "ip_quadruple"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_get_ip_info" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool), (.ptr (.structTy "ip_quadruple"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_ip_info" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_ip_info (Curl_conn_get_ip_info_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_transport`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_get_transport`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_get_transport_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_transport.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_transport.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_transport.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1

theorem Curl_conn_get_transport_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_get_transport" ++ prog.globalEnv).lookup "Curl_conn_cf_get_transport" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_get_transport" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_get_transport" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy"))] false (.int .u8) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy"))] false (.int .u8) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy"))] false (.int .u8) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_get_transport" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy"))] false (.int .u8) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_transport" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_get_transport (Curl_conn_get_transport_inferred_spec prog.tags P0) := by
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

/-- `Curl_conn_http_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_http_version`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_conn_http_version_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_http_version.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_http_version.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_http_version.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.1

theorem Curl_conn_http_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_conn_http_version" ++ prog.globalEnv).lookup "Curl_conn_cf_http_version" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_http_version" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_http_version" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter"))] false (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter"))] false (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter"))] false (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_http_version" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter"))] false (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_http_version" Curl.Lib.Cfilters.sourceTU_fn_Curl_conn_http_version (Curl_conn_http_version_inferred_spec prog.tags P0) := by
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

/-- `cf_bufq_reader`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_recv`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cf_bufq_reader_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_reader.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_reader.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_reader.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.1

theorem cf_bufq_reader_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_bufq_reader" ++ prog.globalEnv).lookup "Curl_conn_cf_recv" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_recv" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_recv" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_recv" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_io_ctx") "cf" = some (8, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cf_io_ctx") "data" = some (0, (.ptr (.structTy "Curl_easy")))) :
    PCMBodyValid prog cfg ext n "cf_bufq_reader" Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_reader (cf_bufq_reader_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_bufq_writer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_send`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cf_bufq_writer_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_writer.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_writer.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_writer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.1

theorem cf_bufq_writer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_bufq_writer" ++ prog.globalEnv).lookup "Curl_conn_cf_send" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_send" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_send" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), .bool, (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), .bool, (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), .bool, (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_send" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), .bool, (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_io_ctx") "cf" = some (8, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cf_io_ctx") "data" = some (0, (.ptr (.structTy "Curl_easy")))) :
    PCMBodyValid prog cfg ext n "cf_bufq_writer" Curl.Lib.Cfilters.sourceTU_fn_cf_bufq_writer (cf_bufq_writer_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_cntrl_all`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_cf_cntrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cf_cntrl_all_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cfilters.sourceTU_fn_cf_cntrl_all.params.map (·.ty)
  retTy := Curl.Lib.Cfilters.sourceTU_fn_cf_cntrl_all.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 32 × BitVec 32 × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u8 (if (g.2.2.2.2.1.toNat == 0) = true then 0 else 1),  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cfilters.sourceTU_fn_cf_cntrl_all.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.2.1

theorem cf_cntrl_all_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_cntrl_all" ++ prog.globalEnv).lookup "Curl_conn_cf_cntrl" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_cf_cntrl" = none)
    (hcp0 : prog.fnProtos "Curl_conn_cf_cntrl" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_cntrl" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), .bool, (.int .i32), (.int .i32), (.ptr .void)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "cf_cntrl_all" Curl.Lib.Cfilters.sourceTU_fn_cf_cntrl_all (cf_cntrl_all_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, b5, o5, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha5
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

end Curl.Proof.Inferred2.LibCfilters
