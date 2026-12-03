import Curl.Code.lib.«progress.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/progress.c`: bodies that call functions

`Curl_pgrsCheckX`, `Curl_pgrsRecvPause`, `Curl_pgrsSendPause`, `Curl_pgrsUpdateX`,
`Curl_pgrs_download_inc`, `Curl_pgrs_now`, `Curl_pgrs_upload_inc`, `pgrs_speedinit`.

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

namespace Curl.Proof.Inferred2.LibProgress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsCheckX`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pgrs_update`, `pgrs_speedcheck`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrsCheckX_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsCheckX.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsCheckX.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 361 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 361) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsCheckX.retTy rv⌝

theorem Curl_pgrsCheckX_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrsCheckX" ++ prog.globalEnv).lookup "pgrs_update" = none)
    (hce0 : enumConst? prog.tags "pgrs_update" = none)
    (hcp0 : prog.fnProtos "pgrs_update" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pgrs_update" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "Curl_pgrsCheckX" ++ prog.globalEnv).lookup "pgrs_speedcheck" = none)
    (hce1 : enumConst? prog.tags "pgrs_speedcheck" = none)
    (hcp1 : prog.fnProtos "pgrs_speedcheck" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "pgrs_speedcheck" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "done" = some (225, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsCheckX" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsCheckX (Curl_pgrsCheckX_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `Curl_pgrsRecvPause`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pgrs_speedinit`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrsRecvPause_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsRecvPause.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsRecvPause.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 1784 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1784) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsRecvPause.retTy rv⌝

theorem Curl_pgrsRecvPause_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrsRecvPause" ++ prog.globalEnv).lookup "pgrs_speedinit" = none)
    (hce0 : enumConst? prog.tags "pgrs_speedinit" = none)
    (hcp0 : prog.fnProtos "pgrs_speedinit" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pgrs_speedinit" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "speeder_c" = some (464, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsRecvPause" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsRecvPause (Curl_pgrsRecvPause_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsSendPause`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pgrs_speedinit`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrsSendPause_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSendPause.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSendPause.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 1784 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1784) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSendPause.retTy rv⌝

theorem Curl_pgrsSendPause_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrsSendPause" ++ prog.globalEnv).lookup "pgrs_speedinit" = none)
    (hce0 : enumConst? prog.tags "pgrs_speedinit" = none)
    (hcp0 : prog.fnProtos "pgrs_speedinit" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pgrs_speedinit" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "speeder_c" = some (464, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsSendPause" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSendPause (Curl_pgrsSendPause_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsUpdateX`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pgrs_update`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrsUpdateX_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsUpdateX.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsUpdateX.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsUpdateX.retTy rv⌝

theorem Curl_pgrsUpdateX_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrsUpdateX" ++ prog.globalEnv).lookup "pgrs_update" = none)
    (hce0 : enumConst? prog.tags "pgrs_update" = none)
    (hcp0 : prog.fnProtos "pgrs_update" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pgrs_update" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.structTy "curltime")))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_pgrsUpdateX" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsUpdateX (Curl_pgrsUpdateX_inferred_spec prog.tags P0) := by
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

/-- `Curl_pgrs_download_inc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_rlimit_drain`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrs_download_inc_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_download_inc.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_download_inc.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1464 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1464) (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1320 + 136 + 24) : Int)), Val.int IntKind.u64 g.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_download_inc.retTy rv⌝

theorem Curl_pgrs_download_inc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrs_download_inc" ++ prog.globalEnv).lookup "Curl_rlimit_drain" = none)
    (hce0 : enumConst? prog.tags "Curl_rlimit_drain" = none)
    (hcp0 : prog.fnProtos "Curl_rlimit_drain" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_rlimit_drain" (PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "dl" = some (136, (.structTy "pgrs_dir")))
    (hfl2 : fieldLayout? prog.tags (.structTy "pgrs_dir") "cur_size" = some (8, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "pgrs_dir") "rlimit" = some (24, (.structTy "Curl_rlimit"))) :
    PCMBodyValid prog cfg ext n "Curl_pgrs_download_inc" Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_download_inc (Curl_pgrs_download_inc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, gc0⟩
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

/-- `Curl_pgrs_now`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_pnow`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrs_now_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_now.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_now.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1320 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1320 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_now.retTy rv⌝

theorem Curl_pgrs_now_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrs_now" ++ prog.globalEnv).lookup "curlx_pnow" = none)
    (hce0 : enumConst? prog.tags "curlx_pnow" = none)
    (hcp0 : prog.fnProtos "curlx_pnow" = some ((PCMFnSpec.handed [(.ptr (.structTy "curltime"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curltime"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curltime"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_pnow" (PCMFnSpec.handed [(.ptr (.structTy "curltime"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "now" = some (0, (.structTy "curltime"))) :
    PCMBodyValid prog cfg ext n "Curl_pgrs_now" Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_now (Curl_pgrs_now_inferred_spec prog.tags P0) := by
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

/-- `Curl_pgrs_upload_inc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_rlimit_drain`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pgrs_upload_inc_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_upload_inc.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_upload_inc.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1360 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1360) (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1320 + 32 + 24) : Int)), Val.int IntKind.u64 g.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_upload_inc.retTy rv⌝

theorem Curl_pgrs_upload_inc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pgrs_upload_inc" ++ prog.globalEnv).lookup "Curl_rlimit_drain" = none)
    (hce0 : enumConst? prog.tags "Curl_rlimit_drain" = none)
    (hcp0 : prog.fnProtos "Curl_rlimit_drain" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_rlimit_drain" (PCMFnSpec.handed [(.ptr (.structTy "Curl_rlimit")), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "curltime")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "ul" = some (32, (.structTy "pgrs_dir")))
    (hfl2 : fieldLayout? prog.tags (.structTy "pgrs_dir") "cur_size" = some (8, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "pgrs_dir") "rlimit" = some (24, (.structTy "Curl_rlimit"))) :
    PCMBodyValid prog cfg ext n "Curl_pgrs_upload_inc" Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_upload_inc (Curl_pgrs_upload_inc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, gc0⟩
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

/-- `pgrs_speedinit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pgrs_speedinit_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_pgrs_speedinit.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_pgrs_speedinit.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1808 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1792 + 16) : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "curltime")))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_pgrs_speedinit.retTy rv⌝

theorem pgrs_speedinit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "pgrs_speedinit" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "keeps_speed" = some (16, (.structTy "curltime"))) :
    PCMBodyValid prog cfg ext n "pgrs_speedinit" Curl.Lib.Progress.sourceTU_fn_pgrs_speedinit (pgrs_speedinit_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibProgress
