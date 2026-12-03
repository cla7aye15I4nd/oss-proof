import Curl.Code.lib.«rtsp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/rtsp.c`: bodies that call functions

`rtsp_do_pollset`, `rtsp_rtp_write_resp_hd`.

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

namespace Curl.Proof.Inferred2.LibRtsp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rtsp_do_pollset`: footprint inferred by `pcm_infer_fn`.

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
def rtsp_do_pollset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Rtsp.sourceTU_fn_rtsp_do_pollset.params.map (·.ty)
  retTy := Curl.Lib.Rtsp.sourceTU_fn_rtsp_do_pollset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 256) g.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Rtsp.sourceTU_fn_rtsp_do_pollset.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 256) g.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.1)

theorem rtsp_do_pollset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rtsp_do_pollset" ++ prog.globalEnv).lookup "Curl_pollset_change" = none)
    (hce0 : enumConst? prog.tags "Curl_pollset_change" = none)
    (hcp0 : prog.fnProtos "Curl_pollset_change" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pollset_change" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain")))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "rtsp_do_pollset" Curl.Lib.Rtsp.sourceTU_fn_rtsp_do_pollset (rtsp_do_pollset_inferred_spec prog.tags P0) := by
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

/-- `rtsp_rtp_write_resp_hd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `rtsp_rtp_write_resp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rtsp_rtp_write_resp_hd_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Rtsp.sourceTU_fn_rtsp_rtp_write_resp_hd.params.map (·.ty)
  retTy := Curl.Lib.Rtsp.sourceTU_fn_rtsp_rtp_write_resp_hd.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u8 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.u8 (if (g.2.2.2.2.2.1.toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Rtsp.sourceTU_fn_rtsp_rtp_write_resp_hd.retTy rv⌝

theorem rtsp_rtp_write_resp_hd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rtsp_rtp_write_resp_hd" ++ prog.globalEnv).lookup "rtsp_rtp_write_resp" = none)
    (hce0 : enumConst? prog.tags "rtsp_rtp_write_resp" = none)
    (hcp0 : prog.fnProtos "rtsp_rtp_write_resp" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rtsp_rtp_write_resp" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), .bool] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "rtsp_rtp_write_resp_hd" Curl.Lib.Rtsp.sourceTU_fn_rtsp_rtp_write_resp_hd (rtsp_rtp_write_resp_hd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Curl.Proof.Inferred2.LibRtsp
