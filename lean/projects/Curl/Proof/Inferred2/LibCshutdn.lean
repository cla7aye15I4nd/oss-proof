import Curl.Code.lib.«cshutdn.c»
import Curl.Proof.Inferred.LibPtrarray
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/cshutdn.c`: bodies that call functions

`Curl_cshutdn_close_oldest`, `Curl_cshutdn_init`, `Curl_cshutdn_perform`,
`cshutdn_conn_timeleft`, `cshutdn_update_ev`.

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

namespace Curl.Proof.Inferred2.LibCshutdn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cshutdn_close_oldest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cshutdn_destroy_oldest`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_cshutdn_close_oldest_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_close_oldest.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_close_oldest.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_close_oldest.retTy rv⌝

theorem Curl_cshutdn_close_oldest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cshutdn_close_oldest" ++ prog.globalEnv).lookup "cshutdn_destroy_oldest" = none)
    (hce0 : enumConst? prog.tags "cshutdn_destroy_oldest" = none)
    (hcp0 : prog.fnProtos "cshutdn_destroy_oldest" = some ((PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cshutdn_destroy_oldest" (PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_cshutdn_close_oldest" Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_close_oldest (Curl_cshutdn_close_oldest_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cshutdn_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `Curl_ptrarray_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_cshutdn_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_init.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.ptr .void)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.ptr .void)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem Curl_cshutdn_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "Curl_cshutdn_init" ++ prog.globalEnv).lookup "Curl_ptrarray_init" = none)
    (hce0 : enumConst? prog.tags "Curl_ptrarray_init" = none)
    (hcp0 : prog.fnProtos "Curl_ptrarray_init" = some ((Curl.Proof.Inferred.LibPtrarray.Curl_ptrarray_init_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibPtrarray.Curl_ptrarray_init_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibPtrarray.Curl_ptrarray_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_ptrarray_init" (Curl.Proof.Inferred.LibPtrarray.Curl_ptrarray_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "cshutdn") "conns" = some (0, (.structTy "ptrarray"))) :
    PCMBodyValid prog cfg ext n "Curl_cshutdn_init" Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_init (Curl_cshutdn_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cshutdn_perform`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cshutdn_perform`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_cshutdn_perform_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_perform.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_perform.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_perform.retTy rv⌝

theorem Curl_cshutdn_perform_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cshutdn_perform" ++ prog.globalEnv).lookup "cshutdn_perform" = none)
    (hce0 : enumConst? prog.tags "cshutdn_perform" = none)
    (hcp0 : prog.fnProtos "cshutdn_perform" = some ((PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cshutdn_perform" (PCMFnSpec.handed [(.ptr (.structTy "cshutdn")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_sigpipe_ctx"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_cshutdn_perform" Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_perform (Curl_cshutdn_perform_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cshutdn_conn_timeleft`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cshutdn_timeleft_ms`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cshutdn_conn_timeleft_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_conn_timeleft.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_conn_timeleft.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 248 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 240) g.2.2.2.2.1 (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 248) g.2.2.2.2.1 (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 216) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_conn_timeleft.retTy rv⌝

theorem cshutdn_conn_timeleft_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cshutdn_conn_timeleft" ++ prog.globalEnv).lookup "Curl_cshutdn_timeleft_ms" = none)
    (hce0 : enumConst? prog.tags "Curl_cshutdn_timeleft_ms" = none)
    (hcp0 : prog.fnProtos "Curl_cshutdn_timeleft_ms" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cshutdn_timeleft_ms" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_start_ms" = some (24, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_timeout_ms" = some (32, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "cshutdn_conn_timeleft" Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_conn_timeleft (cshutdn_conn_timeleft_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0⟩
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

/-- `cshutdn_update_ev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_attach_connection`, `Curl_multi_ev_assess_conn`, `Curl_detach_connection`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cshutdn_update_ev_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_update_ev.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_update_ev.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_update_ev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.2.2.1 (.ptr (.structTy "Curl_easy")) g.2.2.2.2.2.1

theorem cshutdn_update_ev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cshutdn_update_ev" ++ prog.globalEnv).lookup "Curl_attach_connection" = none)
    (hce0 : enumConst? prog.tags "Curl_attach_connection" = none)
    (hcp0 : prog.fnProtos "Curl_attach_connection" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_attach_connection" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P0))
    (hcl1 : (prog.fnStatics "cshutdn_update_ev" ++ prog.globalEnv).lookup "Curl_multi_ev_assess_conn" = none)
    (hce1 : enumConst? prog.tags "Curl_multi_ev_assess_conn" = none)
    (hcp1 : prog.fnProtos "Curl_multi_ev_assess_conn" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_multi_ev_assess_conn" (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "cshutdn_update_ev" ++ prog.globalEnv).lookup "Curl_detach_connection" = none)
    (hce2 : enumConst? prog.tags "Curl_detach_connection" = none)
    (hcp2 : prog.fnProtos "Curl_detach_connection" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_detach_connection" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "admin" = some (144, (.ptr (.structTy "Curl_easy")))) :
    PCMBodyValid prog cfg ext n "cshutdn_update_ev" Curl.Lib.Cshutdn.sourceTU_fn_cshutdn_update_ev (cshutdn_update_ev_inferred_spec prog.tags P0 P1 P2) := by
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

end Curl.Proof.Inferred2.LibCshutdn
