import Curl.Code.lib.«imap.c»
import Curl.Proof.Inferred.LibImap
import Curl.Proof.Inferred.LibProgress
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/imap.c`: bodies that call functions

`imap_dophase_done`, `imap_state_append_resp`.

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

namespace Curl.Proof.Inferred2.LibImap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `imap_dophase_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_xfer_setup_nop`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def imap_dophase_done_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Imap.sourceTU_fn_imap_dophase_done.params.map (·.ty)
  retTy := Curl.Lib.Imap.sourceTU_fn_imap_dophase_done.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "curl_pp_transfer" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Imap.sourceTU_fn_imap_dophase_done.retTy rv⌝

theorem imap_dophase_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "imap_dophase_done" ++ prog.globalEnv).lookup "Curl_xfer_setup_nop" = none)
    (hce0 : enumConst? prog.tags "Curl_xfer_setup_nop" = none)
    (hcp0 : prog.fnProtos "Curl_xfer_setup_nop" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_xfer_setup_nop" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "IMAP") "transfer" = some (0, (.typedef "curl_pp_transfer" (.int .u32))))
    (hen0 : enumConst? prog.tags "PPTRANSFER_BODY" = some 0)
    (hgl0 : (prog.fnStatics "imap_dophase_done" ++ prog.globalEnv).lookup "PPTRANSFER_BODY" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "imap_dophase_done" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "imap_dophase_done" Curl.Lib.Imap.sourceTU_fn_imap_dophase_done (imap_dophase_done_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `imap_state_append_resp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `Curl_pgrsSetUploadSize`, `imap_state`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `Curl_xfer_setup_send`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def imap_state_append_resp_inferred_spec (tags : TypeEnv) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Imap.sourceTU_fn_imap_state_append_resp.params.map (·.ty)
  retTy := Curl.Lib.Imap.sourceTU_fn_imap_state_append_resp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 8 × BitVec 64 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 + 2248 < ptrDiffLimit ∧ g.2.2.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1352) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToRW tags g.1 (g.2.1 + 1788) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2248) g.2.2.2.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 224) (.typedef "imapstate" (.int .u32)) ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Imap.sourceTU_fn_imap_state_append_resp.retTy rv⌝

theorem imap_state_append_resp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "imap_state_append_resp" ++ prog.globalEnv).lookup "Curl_pgrsSetUploadSize" = none)
    (hce0 : enumConst? prog.tags "Curl_pgrsSetUploadSize" = none)
    (hcp0 : prog.fnProtos "Curl_pgrsSetUploadSize" = some ((Curl.Proof.Inferred.LibProgress.Curl_pgrsSetUploadSize_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibProgress.Curl_pgrsSetUploadSize_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibProgress.Curl_pgrsSetUploadSize_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pgrsSetUploadSize" (Curl.Proof.Inferred.LibProgress.Curl_pgrsSetUploadSize_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "imap_state_append_resp" ++ prog.globalEnv).lookup "Curl_xfer_setup_send" = none)
    (hce1 : enumConst? prog.tags "Curl_xfer_setup_send" = none)
    (hcp1 : prog.fnProtos "Curl_xfer_setup_send" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_xfer_setup_send" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P1))
    (hcl2 : (prog.fnStatics "imap_state_append_resp" ++ prog.globalEnv).lookup "imap_state" = none)
    (hce2 : enumConst? prog.tags "imap_state" = none)
    (hcp2 : prog.fnProtos "imap_state" = some ((Curl.Proof.Inferred.LibImap.imap_state_inferred_spec prog.tags).retTy, (Curl.Proof.Inferred.LibImap.imap_state_inferred_spec prog.tags).paramTys, (Curl.Proof.Inferred.LibImap.imap_state_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "imap_state" (Curl.Proof.Inferred.LibImap.imap_state_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "infilesize" = some (456, (.typedef "curl_off_t" (.int .i64))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "imap_state_append_resp" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "CURLE_UPLOAD_FAILED" = some 25)
    (hgl1 : (prog.fnStatics "imap_state_append_resp" ++ prog.globalEnv).lookup "CURLE_UPLOAD_FAILED" = none)
    (hen2 : enumConst? prog.tags "IMAP_STOP" = some 0)
    (hgl2 : (prog.fnStatics "imap_state_append_resp" ++ prog.globalEnv).lookup "IMAP_STOP" = none) :
    PCMBodyValid prog cfg ext n "imap_state_append_resp" Curl.Lib.Imap.sourceTU_fn_imap_state_append_resp (imap_state_append_resp_inferred_spec prog.tags P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibImap
