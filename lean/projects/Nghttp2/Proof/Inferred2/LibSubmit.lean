import Nghttp2.Code.lib.«nghttp2_submit.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_submit.c`: bodies that call functions

`nghttp2_pack_settings_payload`, `nghttp2_pack_settings_payload2`, `nghttp2_submit_goaway`,
`nghttp2_submit_headers`, `nghttp2_submit_ping`, `nghttp2_submit_rst_stream`,
`nghttp2_submit_settings`, `nghttp2_submit_shutdown_notice`, `nghttp2_submit_trailer`,
`set_request_flags`, `set_response_flags`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred2.LibSubmit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_pack_settings_payload`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_pack_settings_payload2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_pack_settings_payload_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload.retTy rv⌝

theorem nghttp2_pack_settings_payload_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_pack_settings_payload" ++ prog.globalEnv).lookup "nghttp2_pack_settings_payload2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_pack_settings_payload2" = none)
    (hcp0 : prog.fnProtos "nghttp2_pack_settings_payload2" = some ((PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_pack_settings_payload2" (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_pack_settings_payload" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload (nghttp2_pack_settings_payload_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_pack_settings_payload2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_iv_check`, `nghttp2_frame_pack_settings_payload`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_pack_settings_payload2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload2.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload2.retTy rv⌝

theorem nghttp2_pack_settings_payload2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_pack_settings_payload2" ++ prog.globalEnv).lookup "nghttp2_iv_check" = none)
    (hce0 : enumConst? prog.tags "nghttp2_iv_check" = none)
    (hcp0 : prog.fnProtos "nghttp2_iv_check" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_iv_check" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "nghttp2_pack_settings_payload2" ++ prog.globalEnv).lookup "nghttp2_frame_pack_settings_payload" = none)
    (hce1 : enumConst? prog.tags "nghttp2_frame_pack_settings_payload" = none)
    (hcp1 : prog.fnProtos "nghttp2_frame_pack_settings_payload" = some ((PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_frame_pack_settings_payload" (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_ARGUMENT" = some (-501))
    (hgl0 : (prog.fnStatics "nghttp2_pack_settings_payload2" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_ERR_INSUFF_BUFSIZE" = some (-525))
    (hgl1 : (prog.fnStatics "nghttp2_pack_settings_payload2" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INSUFF_BUFSIZE" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_pack_settings_payload2" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_pack_settings_payload2 (nghttp2_pack_settings_payload2_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_submit_goaway`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_session_add_goaway`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_goaway_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_goaway.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_goaway.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 32 × BitVec 32 × BlockId × Nat × BitVec 64 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .int .i32 g.2.2.2.1, .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 + 2832 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2832) g.2.2.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_goaway.retTy rv⌝

theorem nghttp2_submit_goaway_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_goaway" ++ prog.globalEnv).lookup "nghttp2_session_add_goaway" = none)
    (hce0 : enumConst? prog.tags "nghttp2_session_add_goaway" = none)
    (hcp0 : prog.fnProtos "nghttp2_session_add_goaway" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_session_add_goaway" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "goaway_flags" = some (2832, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "NGHTTP2_GOAWAY_AUX_NONE" = some 0)
    (hgl0 : (prog.fnStatics "nghttp2_submit_goaway" ++ prog.globalEnv).lookup "NGHTTP2_GOAWAY_AUX_NONE" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_goaway" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_goaway (nghttp2_submit_goaway_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, b4, o4, _x5, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_submit_headers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `submit_headers_shared_nva`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_headers_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_headers.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_headers.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .int .i32 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 2831 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2831) g.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8   (BitVec.ofInt IntKind.u8.bits    (if IntKind.i32.signed = true then     (BitVec.ofInt IntKind.i32.bits (if IntKind.u8.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)) &&&       BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt        else (↑(BitVec.ofInt 32 1).toNat : Int))).toInt    else     (↑(BitVec.ofInt IntKind.i32.bits (if IntKind.u8.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)) &&&         BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt          else (↑(BitVec.ofInt 32 1).toNat : Int))).toNat :      Int))),  Val.int IntKind.i32 g.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.null,  Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_headers.retTy rv⌝

theorem nghttp2_submit_headers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_headers" ++ prog.globalEnv).lookup "submit_headers_shared_nva" = none)
    (hce0 : enumConst? prog.tags "submit_headers_shared_nva" = none)
    (hcp0 : prog.fnProtos "submit_headers_shared_nva" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "submit_headers_shared_nva" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "server" = some (2831, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_PROTO" = some (-505))
    (hgl0 : (prog.fnStatics "nghttp2_submit_headers" ++ prog.globalEnv).lookup "NGHTTP2_ERR_PROTO" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_FLAG_END_STREAM" = some 1)
    (hgl1 : (prog.fnStatics "nghttp2_submit_headers" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_END_STREAM" = none)
    (hen2 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_ARGUMENT" = some (-501))
    (hgl2 : (prog.fnStatics "nghttp2_submit_headers" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_ARGUMENT" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_headers" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_headers (nghttp2_submit_headers_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, b4, o4, _x5, b6, o6, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha3
  subst _ha4
  subst _ha6
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_submit_ping`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_session_add_ping`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_ping_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_ping.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_ping.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8   (BitVec.ofInt IntKind.u8.bits    (if IntKind.i32.signed = true then     (BitVec.ofInt IntKind.i32.bits (if IntKind.u8.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)) &&&       BitVec.ofInt IntKind.i32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt        else (↑(BitVec.ofInt 32 1).toNat : Int))).toInt    else     (↑(BitVec.ofInt IntKind.i32.bits (if IntKind.u8.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)) &&&         BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt          else (↑(BitVec.ofInt 32 1).toNat : Int))).toNat :      Int))),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_ping.retTy rv⌝

theorem nghttp2_submit_ping_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_ping" ++ prog.globalEnv).lookup "nghttp2_session_add_ping" = none)
    (hce0 : enumConst? prog.tags "nghttp2_session_add_ping" = none)
    (hcp0 : prog.fnProtos "nghttp2_session_add_ping" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_session_add_ping" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "NGHTTP2_FLAG_ACK" = some 1)
    (hgl0 : (prog.fnStatics "nghttp2_submit_ping" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_ACK" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_ping" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_ping (nghttp2_submit_ping_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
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

/-- `nghttp2_submit_rst_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_session_add_rst_stream_continue`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_rst_stream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_rst_stream.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_rst_stream.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .int .i32 g.2.2.2.1, .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_rst_stream.retTy rv⌝

theorem nghttp2_submit_rst_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_rst_stream" ++ prog.globalEnv).lookup "nghttp2_session_add_rst_stream_continue" = none)
    (hce0 : enumConst? prog.tags "nghttp2_session_add_rst_stream_continue" = none)
    (hcp0 : prog.fnProtos "nghttp2_session_add_rst_stream_continue" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_session_add_rst_stream_continue" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .i32)] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_ARGUMENT" = some (-501))
    (hgl0 : (prog.fnStatics "nghttp2_submit_rst_stream" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_ARGUMENT" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_rst_stream" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_rst_stream (nghttp2_submit_rst_stream_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_submit_settings`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_session_add_settings`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_settings_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_settings.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_settings.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_settings.retTy rv⌝

theorem nghttp2_submit_settings_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_settings" ++ prog.globalEnv).lookup "nghttp2_session_add_settings" = none)
    (hce0 : enumConst? prog.tags "nghttp2_session_add_settings" = none)
    (hcp0 : prog.fnProtos "nghttp2_session_add_settings" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_session_add_settings" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))])))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "NGHTTP2_FLAG_NONE" = some 0)
    (hgl0 : (prog.fnStatics "nghttp2_submit_settings" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_NONE" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_settings" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_settings (nghttp2_submit_settings_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_submit_shutdown_notice`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_session_add_goaway`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_shutdown_notice_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_shutdown_notice.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_shutdown_notice.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2832 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2831) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2832) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.i32   (if IntKind.u32.signed = true then    (BitVec.ofInt IntKind.u32.bits      ((if IntKind.u32.signed = true then        (BitVec.ofInt IntKind.u32.bits          (if IntKind.u32.signed = true then           (if (BinOp.shl == BinOp.shl) = true then             BitVec.ofInt IntKind.u32.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt               else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat            else             BitVec.ofInt IntKind.u32.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt               else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toInt          else           (↑(if (BinOp.shl == BinOp.shl) = true then               BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat              else               BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toNat :            Int))).toInt       else        (↑(BitVec.ofInt IntKind.u32.bits            (if IntKind.u32.signed = true then             (if (BinOp.shl == BinOp.shl) = true then               BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat              else               BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toInt            else             (↑(if (BinOp.shl == BinOp.shl) = true then                 BitVec.ofInt IntKind.u32.bits                   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                   else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                  (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat                else                 BitVec.ofInt IntKind.u32.bits                   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                   else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                  (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toNat :              Int))).toNat :         Int)) -       if IntKind.u32.signed = true then        (BitVec.ofInt IntKind.u32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.u32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.u32.bits        ((if IntKind.u32.signed = true then          (BitVec.ofInt IntKind.u32.bits            (if IntKind.u32.signed = true then             (if (BinOp.shl == BinOp.shl) = true then               BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat              else               BitVec.ofInt IntKind.u32.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                 else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toInt            else             (↑(if (BinOp.shl == BinOp.shl) = true then                 BitVec.ofInt IntKind.u32.bits                   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                   else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                  (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat                else                 BitVec.ofInt IntKind.u32.bits                   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                   else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                  (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toNat :              Int))).toInt         else          (↑(BitVec.ofInt IntKind.u32.bits              (if IntKind.u32.signed = true then               (if (BinOp.shl == BinOp.shl) = true then                 BitVec.ofInt IntKind.u32.bits                   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                   else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                  (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat                else                 BitVec.ofInt IntKind.u32.bits                   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                   else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                  (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                   else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toInt              else               (↑(if (BinOp.shl == BinOp.shl) = true then                   BitVec.ofInt IntKind.u32.bits                     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                     else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) <<<                    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat                  else                   BitVec.ofInt IntKind.u32.bits                     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt                     else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int)) >>>                    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 31).toInt                     else (↑(BitVec.ofInt IntKind.i32.bits 31).toNat : Int)).toNat).toNat :                Int))).toNat :           Int)) -         if IntKind.u32.signed = true then          (BitVec.ofInt IntKind.u32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.u32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :           Int))).toNat :     Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_shutdown_notice.retTy rv⌝

theorem nghttp2_submit_shutdown_notice_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_shutdown_notice" ++ prog.globalEnv).lookup "nghttp2_session_add_goaway" = none)
    (hce0 : enumConst? prog.tags "nghttp2_session_add_goaway" = none)
    (hcp0 : prog.fnProtos "nghttp2_session_add_goaway" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_session_add_goaway" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "server" = some (2831, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_session") "goaway_flags" = some (2832, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_STATE" = some (-519))
    (hgl0 : (prog.fnStatics "nghttp2_submit_shutdown_notice" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_STATE" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_NO_ERROR" = some 0)
    (hgl1 : (prog.fnStatics "nghttp2_submit_shutdown_notice" ++ prog.globalEnv).lookup "NGHTTP2_NO_ERROR" = none)
    (hen2 : enumConst? prog.tags "NGHTTP2_GOAWAY_AUX_SHUTDOWN_NOTICE" = some 2)
    (hgl2 : (prog.fnStatics "nghttp2_submit_shutdown_notice" ++ prog.globalEnv).lookup "NGHTTP2_GOAWAY_AUX_SHUTDOWN_NOTICE" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_shutdown_notice" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_shutdown_notice (nghttp2_submit_shutdown_notice_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_submit_trailer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `submit_headers_shared_nva`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_submit_trailer_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_trailer.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_trailer.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  Val.int IntKind.i32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1, Val.null, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_trailer.retTy rv⌝

theorem nghttp2_submit_trailer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_submit_trailer" ++ prog.globalEnv).lookup "submit_headers_shared_nva" = none)
    (hce0 : enumConst? prog.tags "submit_headers_shared_nva" = none)
    (hcp0 : prog.fnProtos "submit_headers_shared_nva" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "submit_headers_shared_nva" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_session" (.structTy "nghttp2_session"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap")))), (.ptr .void)] false (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) P0))
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_ARGUMENT" = some (-501))
    (hgl0 : (prog.fnStatics "nghttp2_submit_trailer" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_FLAG_END_STREAM" = some 1)
    (hgl1 : (prog.fnStatics "nghttp2_submit_trailer" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_END_STREAM" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_submit_trailer" Nghttp2.Lib.Submit.submitTU_fn_nghttp2_submit_trailer (nghttp2_submit_trailer_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_request_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_data_provider_wrap_contains_read_callback`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_request_flags_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_set_request_flags.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_set_request_flags.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_set_request_flags.retTy rv⌝

theorem set_request_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "set_request_flags" ++ prog.globalEnv).lookup "nghttp2_data_provider_wrap_contains_read_callback" = none)
    (hce0 : enumConst? prog.tags "nghttp2_data_provider_wrap_contains_read_callback" = none)
    (hcp0 : prog.fnProtos "nghttp2_data_provider_wrap_contains_read_callback" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_data_provider_wrap_contains_read_callback" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "NGHTTP2_FLAG_NONE" = some 0)
    (hgl0 : (prog.fnStatics "set_request_flags" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_NONE" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_FLAG_END_STREAM" = some 1)
    (hgl1 : (prog.fnStatics "set_request_flags" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_END_STREAM" = none) :
    PCMBodyValid prog cfg ext n "set_request_flags" Nghttp2.Lib.Submit.submitTU_fn_set_request_flags (set_request_flags_inferred_spec prog.tags P0) := by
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

/-- `set_response_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_data_provider_wrap_contains_read_callback`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_response_flags_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Submit.submitTU_fn_set_response_flags.params.map (·.ty)
  retTy := Nghttp2.Lib.Submit.submitTU_fn_set_response_flags.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Submit.submitTU_fn_set_response_flags.retTy rv⌝

theorem set_response_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "set_response_flags" ++ prog.globalEnv).lookup "nghttp2_data_provider_wrap_contains_read_callback" = none)
    (hce0 : enumConst? prog.tags "nghttp2_data_provider_wrap_contains_read_callback" = none)
    (hcp0 : prog.fnProtos "nghttp2_data_provider_wrap_contains_read_callback" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_data_provider_wrap_contains_read_callback" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp2_data_provider_wrap" (.structTy "nghttp2_data_provider_wrap"))))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "NGHTTP2_FLAG_NONE" = some 0)
    (hgl0 : (prog.fnStatics "set_response_flags" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_NONE" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_FLAG_END_STREAM" = some 1)
    (hgl1 : (prog.fnStatics "set_response_flags" ++ prog.globalEnv).lookup "NGHTTP2_FLAG_END_STREAM" = none) :
    PCMBodyValid prog cfg ext n "set_response_flags" Nghttp2.Lib.Submit.submitTU_fn_set_response_flags (set_response_flags_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibSubmit
