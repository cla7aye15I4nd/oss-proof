import Curl.Code.lib.«multi.c»
import Curl.Proof.Inferred.LibTransfer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/multi.c`: bodies that call functions

`Curl_multi_add_perform`, `Curl_multi_clear_dirty`, `Curl_multi_mark_dirty`, `curl_multi_init`,
`curl_multi_wakeup`, `mstate_enter_connect`, `mstate_enter_did`, `multistate_done`.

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

namespace Curl.Proof.Inferred2.LibMulti

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_multi_add_perform`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_multi_add_handle`, `Curl_init_transfer`, `Curl_multi_remove_handle`, `mstate`, `Curl_attach_connection`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_multi_add_perform_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_Curl_multi_add_perform.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_Curl_multi_add_perform.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 8 × G0 × G1 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 215 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 215) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null] ∗
    P2 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 11).toInt else (↑(BitVec.ofInt 32 11).toNat : Int))] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_Curl_multi_add_perform.retTy rv⌝

theorem Curl_multi_add_perform_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "Curl_multi_add_handle" = none)
    (hce0 : enumConst? prog.tags "Curl_multi_add_handle" = none)
    (hcp0 : prog.fnProtos "Curl_multi_add_handle" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_multi_add_handle" (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "Curl_init_transfer" = none)
    (hce1 : enumConst? prog.tags "Curl_init_transfer" = none)
    (hcp1 : prog.fnProtos "Curl_init_transfer" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_init_transfer" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "Curl_multi_remove_handle" = none)
    (hce2 : enumConst? prog.tags "Curl_multi_remove_handle" = none)
    (hcp2 : prog.fnProtos "Curl_multi_remove_handle" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "Curl_multi_remove_handle" (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy"))] false (.typedef "CURLMcode" (.int .i32)) P2))
    (hcl3 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "mstate" = none)
    (hce3 : enumConst? prog.tags "mstate" = none)
    (hcp3 : prog.fnProtos "mstate" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P3).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "mstate" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P3))
    (hcl4 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "Curl_attach_connection" = none)
    (hce4 : enumConst? prog.tags "Curl_attach_connection" = none)
    (hcp4 : prog.fnProtos "Curl_attach_connection" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P4).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P4).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "Curl_attach_connection" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata")), .bool] false .void P4))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "io_flags" = some (79, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "CURLM_INTERNAL_ERROR" = some 4)
    (hgl0 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "CURLM_INTERNAL_ERROR" = none)
    (hen1 : enumConst? prog.tags "MSTATE_PERFORMING" = some 11)
    (hgl1 : (prog.fnStatics "Curl_multi_add_perform" ++ prog.globalEnv).lookup "MSTATE_PERFORMING" = none) :
    PCMBodyValid prog cfg ext n "Curl_multi_add_perform" Curl.Lib.Multi.sourceTU_fn_Curl_multi_add_perform (Curl_multi_add_perform_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, v0, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `Curl_multi_clear_dirty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_uint32_bset_remove`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_multi_clear_dirty_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_Curl_multi_clear_dirty.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_Curl_multi_clear_dirty.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "Curl_multi")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 64) : Int)), Val.int IntKind.u32 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_Curl_multi_clear_dirty.retTy rv⌝

theorem Curl_multi_clear_dirty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_multi_clear_dirty" ++ prog.globalEnv).lookup "Curl_uint32_bset_remove" = none)
    (hce0 : enumConst? prog.tags "Curl_uint32_bset_remove" = none)
    (hcp0 : prog.fnProtos "Curl_uint32_bset_remove" = some ((PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_uint32_bset_remove" (PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "multi" = some (16, (.ptr (.structTy "Curl_multi"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "mid" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_multi") "dirty" = some (64, (.structTy "uint32_bset"))) :
    PCMBodyValid prog cfg ext n "Curl_multi_clear_dirty" Curl.Lib.Multi.sourceTU_fn_Curl_multi_clear_dirty (Curl_multi_clear_dirty_inferred_spec prog.tags P0) := by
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

/-- `Curl_multi_mark_dirty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_uint32_bset_add`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_multi_mark_dirty_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_Curl_multi_mark_dirty.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_Curl_multi_mark_dirty.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "Curl_multi")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 64) : Int)), Val.int IntKind.u32 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_Curl_multi_mark_dirty.retTy rv⌝

theorem Curl_multi_mark_dirty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_multi_mark_dirty" ++ prog.globalEnv).lookup "Curl_uint32_bset_add" = none)
    (hce0 : enumConst? prog.tags "Curl_uint32_bset_add" = none)
    (hcp0 : prog.fnProtos "Curl_uint32_bset_add" = some ((PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .bool P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .bool P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .bool P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_uint32_bset_add" (PCMFnSpec.handed [(.ptr (.structTy "uint32_bset")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .bool P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "multi" = some (16, (.ptr (.structTy "Curl_multi"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "mid" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_multi") "dirty" = some (64, (.structTy "uint32_bset"))) :
    PCMBodyValid prog cfg ext n "Curl_multi_mark_dirty" Curl.Lib.Multi.sourceTU_fn_Curl_multi_mark_dirty (Curl_multi_mark_dirty_inferred_spec prog.tags P0) := by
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

/-- `curl_multi_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_multi_handle`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_multi_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_curl_multi_init.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_curl_multi_init.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 128).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 128).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 911).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 911).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 97).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 97).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 71).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 71).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 25).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 25).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_curl_multi_init.retTy rv⌝

theorem curl_multi_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_multi_init" ++ prog.globalEnv).lookup "Curl_multi_handle" = none)
    (hce0 : enumConst? prog.tags "Curl_multi_handle" = none)
    (hcp0 : prog.fnProtos "Curl_multi_handle" = some ((PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.structTy "Curl_multi")) P0).retTy, (PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.structTy "Curl_multi")) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.structTy "Curl_multi")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_multi_handle" (PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr (.structTy "Curl_multi")) P0)) :
    PCMBodyValid prog cfg ext n "curl_multi_init" Curl.Lib.Multi.sourceTU_fn_curl_multi_init (curl_multi_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_multi_wakeup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_wakeup_signal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_multi_wakeup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_curl_multi_wakeup.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_curl_multi_wakeup.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 552) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_curl_multi_wakeup.retTy rv⌝

theorem curl_multi_wakeup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_multi_wakeup" ++ prog.globalEnv).lookup "Curl_wakeup_signal" = none)
    (hce0 : enumConst? prog.tags "Curl_wakeup_signal" = none)
    (hcp0 : prog.fnProtos "Curl_wakeup_signal" = some ((PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_wakeup_signal" (PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32)))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "magic" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_multi") "wakeup_pair" = some (552, (.array (.typedef "curl_socket_t" (.int .i32)) (some 2))))
    (hen0 : enumConst? prog.tags "CURLM_WAKEUP_FAILURE" = some 9)
    (hgl0 : (prog.fnStatics "curl_multi_wakeup" ++ prog.globalEnv).lookup "CURLM_WAKEUP_FAILURE" = none)
    (hen1 : enumConst? prog.tags "CURLM_OK" = some 0)
    (hgl1 : (prog.fnStatics "curl_multi_wakeup" ++ prog.globalEnv).lookup "CURLM_OK" = none)
    (hen2 : enumConst? prog.tags "CURLM_BAD_HANDLE" = some 1)
    (hgl2 : (prog.fnStatics "curl_multi_wakeup" ++ prog.globalEnv).lookup "CURLM_BAD_HANDLE" = none) :
    PCMBodyValid prog cfg ext n "curl_multi_wakeup" Curl.Lib.Multi.sourceTU_fn_curl_multi_wakeup (curl_multi_wakeup_inferred_spec prog.tags P0) := by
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

/-- `mstate_enter_connect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `Curl_init_CONNECT`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mstate_enter_connect_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_mstate_enter_connect.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_mstate_enter_connect.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × Val × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 2689 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 400) g.2.2.2.1 (.ptr .void) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 472) g.2.2.2.1 (.typedef "curl_read_callback" (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)) g.2.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 2256) (.typedef "curl_read_callback" (.fnPtr (.typedef "size_t" (.int .u64)) [(.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 2264) (.ptr .void) ∗
    PointsTo tags g.1 (g.2.1 + 2687) g.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 2689) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_mstate_enter_connect.retTy rv⌝

theorem mstate_enter_connect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "mstate_enter_connect" ++ prog.globalEnv).lookup "Curl_init_CONNECT" = none)
    (hce0 : enumConst? prog.tags "Curl_init_CONNECT" = none)
    (hcp0 : prog.fnProtos "Curl_init_CONNECT" = some ((Curl.Proof.Inferred.LibTransfer.Curl_init_CONNECT_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibTransfer.Curl_init_CONNECT_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibTransfer.Curl_init_CONNECT_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_init_CONNECT" (Curl.Proof.Inferred.LibTransfer.Curl_init_CONNECT_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "mstate_enter_connect" Curl.Lib.Multi.sourceTU_fn_mstate_enter_connect (mstate_enter_connect_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mstate_enter_did`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_pgrsTime`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mstate_enter_did_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_mstate_enter_did.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_mstate_enter_did.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8 × BitVec 8 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 362 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 215) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 362) (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 7).toInt else (↑(BitVec.ofInt 32 7).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 9).toInt else (↑(BitVec.ofInt 32 9).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_mstate_enter_did.retTy rv⌝

theorem mstate_enter_did_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mstate_enter_did" ++ prog.globalEnv).lookup "Curl_pgrsTime" = none)
    (hce0 : enumConst? prog.tags "Curl_pgrsTime" = none)
    (hcp0 : prog.fnProtos "Curl_pgrsTime" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "timerid" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "timerid" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "timerid" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pgrsTime" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "timerid" (.int .u32))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl1 : fieldLayout? prog.tags (.structTy "SingleRequest") "chunk" = some (226, (.bitField (.typedef "curl_bit" (.int .u32)) 1 4)))
    (hfl2 : fieldLayout? prog.tags (.structTy "SingleRequest") "io_flags" = some (79, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "TIMER_PRETRANSFER" = some 7)
    (hgl0 : (prog.fnStatics "mstate_enter_did" ++ prog.globalEnv).lookup "TIMER_PRETRANSFER" = none)
    (hen1 : enumConst? prog.tags "TIMER_POSTRANSFER" = some 9)
    (hgl1 : (prog.fnStatics "mstate_enter_did" ++ prog.globalEnv).lookup "TIMER_POSTRANSFER" = none) :
    PCMBodyValid prog cfg ext n "mstate_enter_did" Curl.Lib.Multi.sourceTU_fn_mstate_enter_did (mstate_enter_did_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `multistate_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mstate`, `multi_done`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def multistate_done_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Multi.sourceTU_fn_multistate_done.params.map (·.ty)
  retTy := Curl.Lib.Multi.sourceTU_fn_multistate_done.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 8 × BitVec 32 × BitVec 8 × G0 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 2696 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 2688) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2696) g.2.2.2.2.2.2.1 (.ptr (.structTy "WildcardData")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "CURLcode" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 64) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 14).toInt else (↑(BitVec.ofInt 32 14).toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Multi.sourceTU_fn_multistate_done.retTy rv⌝

theorem multistate_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "multistate_done" ++ prog.globalEnv).lookup "mstate" = none)
    (hce0 : enumConst? prog.tags "mstate" = none)
    (hcp0 : prog.fnProtos "mstate" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mstate" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0))
    (hcl1 : (prog.fnStatics "multistate_done" ++ prog.globalEnv).lookup "multi_done" = none)
    (hce1 : enumConst? prog.tags "multi_done" = none)
    (hcp1 : prog.fnProtos "multi_done" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "multi_done" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl2 : fieldLayout? prog.tags (.structTy "UrlState") "wildcardmatch" = some (896, (.bitField (.typedef "curl_bit" (.int .u32)) 1 5)))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_easy") "wildcard" = some (2696, (.ptr (.structTy "WildcardData"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "WildcardData") "state" = some (64, (.int .u8)))
    (hen0 : enumConst? prog.tags "CURLWC_DONE" = some 7)
    (hgl0 : (prog.fnStatics "multistate_done" ++ prog.globalEnv).lookup "CURLWC_DONE" = none)
    (hen1 : enumConst? prog.tags "MSTATE_INIT" = some 0)
    (hgl1 : (prog.fnStatics "multistate_done" ++ prog.globalEnv).lookup "MSTATE_INIT" = none)
    (hen2 : enumConst? prog.tags "CURLM_CALL_MULTI_PERFORM" = some (-1))
    (hgl2 : (prog.fnStatics "multistate_done" ++ prog.globalEnv).lookup "CURLM_CALL_MULTI_PERFORM" = none)
    (hen3 : enumConst? prog.tags "MSTATE_COMPLETED" = some 14)
    (hgl3 : (prog.fnStatics "multistate_done" ++ prog.globalEnv).lookup "MSTATE_COMPLETED" = none) :
    PCMBodyValid prog cfg ext n "multistate_done" Curl.Lib.Multi.sourceTU_fn_multistate_done (multistate_done_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v4, v3, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibMulti
