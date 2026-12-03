import Curl.Code.lib.«ws.c»
import Curl.Proof.Inferred.LibWs
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ws.c`: bodies that call functions

`nw_in_recv`, `ws_cw_close`, `ws_cw_init`, `ws_dec_init`, `ws_enc_init`.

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

namespace Curl.Proof.Inferred2.LibWs

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nw_in_recv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_easy_recv`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nw_in_recv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_nw_in_recv.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_nw_in_recv.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_nw_in_recv.retTy rv⌝

theorem nw_in_recv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nw_in_recv" ++ prog.globalEnv).lookup "Curl_easy_recv" = none)
    (hce0 : enumConst? prog.tags "Curl_easy_recv" = none)
    (hcp0 : prog.fnProtos "Curl_easy_recv" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_easy_recv" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "nw_in_recv" Curl.Lib.Ws.sourceTU_fn_nw_in_recv (nw_in_recv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, gc0⟩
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

/-- `ws_cw_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ws_cw_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_cw_close.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_cw_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_cw_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem ws_cw_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ws_cw_close" ++ prog.globalEnv).lookup "Curl_bufq_free" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_free" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_free" (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cwriter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ws_cw_ctx") "buf" = some (32, (.structTy "bufq"))) :
    PCMBodyValid prog cfg ext n "ws_cw_close" Curl.Lib.Ws.sourceTU_fn_ws_cw_close (ws_cw_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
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

/-- `ws_cw_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ws_cw_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_cw_init.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_cw_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 96) (.typedef "CURLcode" (.int .u32)) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 65535).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 65535).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *     2 ^      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)).toNat))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_cw_init.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 96) (.typedef "CURLcode" (.int .u32))

theorem ws_cw_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ws_cw_init" ++ prog.globalEnv).lookup "Curl_bufq_init2" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_init2" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_init2" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_init2" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cwriter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ws_cw_ctx") "result" = some (96, (.typedef "CURLcode" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ws_cw_ctx") "buf" = some (32, (.structTy "bufq")))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "ws_cw_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "ws_cw_init" Curl.Lib.Ws.sourceTU_fn_ws_cw_init (ws_cw_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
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

/-- `ws_dec_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ws_dec_reset`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ws_dec_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_dec_init.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_dec_init.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 52 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.enumTy "ws_dec_state" true) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32) ∗
    PointsToRW tags g.1 (g.2.1 + 52) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_dec_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.enumTy "ws_dec_state" true) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 52) (.int .u8)

theorem ws_dec_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ws_dec_init" ++ prog.globalEnv).lookup "ws_dec_reset" = none)
    (hce0 : enumConst? prog.tags "ws_dec_reset" = none)
    (hcp0 : prog.fnProtos "ws_dec_reset" = some ((Curl.Proof.Inferred.LibWs.ws_dec_reset_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibWs.ws_dec_reset_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibWs.ws_dec_reset_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ws_dec_reset" (Curl.Proof.Inferred.LibWs.ws_dec_reset_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ws_dec_init" Curl.Lib.Ws.sourceTU_fn_ws_dec_init (ws_dec_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ws_enc_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ws_enc_reset`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ws_enc_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_enc_init.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_enc_init.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 29 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .u32) ∗
    PointsToRW tags g.1 (g.2.1 + 29) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_enc_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 29) (.int .u8)

theorem ws_enc_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ws_enc_init" ++ prog.globalEnv).lookup "ws_enc_reset" = none)
    (hce0 : enumConst? prog.tags "ws_enc_reset" = none)
    (hcp0 : prog.fnProtos "ws_enc_reset" = some ((Curl.Proof.Inferred.LibWs.ws_enc_reset_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibWs.ws_enc_reset_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibWs.ws_enc_reset_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ws_enc_reset" (Curl.Proof.Inferred.LibWs.ws_enc_reset_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ws_encoder") "maskpool_left" = some (20, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ws_enc_init" Curl.Lib.Ws.sourceTU_fn_ws_enc_init (ws_enc_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibWs
