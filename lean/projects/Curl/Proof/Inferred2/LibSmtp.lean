import Curl.Code.lib.«smtp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/smtp.c`: bodies that call functions

`cr_eob_close`, `cr_eob_init`, `smtp_dophase_done`, `smtp_state_postdata_resp`.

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

namespace Curl.Proof.Inferred2.LibSmtp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_eob_close`: footprint inferred by `pcm_infer_fn`.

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
def cr_eob_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Smtp.sourceTU_fn_cr_eob_close.params.map (·.ty)
  retTy := Curl.Lib.Smtp.sourceTU_fn_cr_eob_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Smtp.sourceTU_fn_cr_eob_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cr_eob_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_eob_close" ++ prog.globalEnv).lookup "Curl_bufq_free" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_free" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_free" (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_eob_ctx") "buf" = some (32, (.structTy "bufq"))) :
    PCMBodyValid prog cfg ext n "cr_eob_close" Curl.Lib.Smtp.sourceTU_fn_cr_eob_close (cr_eob_close_inferred_spec prog.tags P0) := by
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

/-- `cr_eob_init`: footprint inferred by `pcm_infer_fn`.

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
def cr_eob_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Smtp.sourceTU_fn_cr_eob_init.params.map (·.ty)
  retTy := Curl.Lib.Smtp.sourceTU_fn_cr_eob_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 96) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toNat :         Int)) *       if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))).toNat :           Int)) *         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :           Int))).toNat :     Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *     2 ^      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)).toNat))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Smtp.sourceTU_fn_cr_eob_init.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 96) (.typedef "size_t" (.int .u64))

theorem cr_eob_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_eob_init" ++ prog.globalEnv).lookup "Curl_bufq_init2" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_init2" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_init2" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_init2" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_eob_ctx") "n_eob" = some (96, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cr_eob_ctx") "buf" = some (32, (.structTy "bufq")))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cr_eob_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cr_eob_init" Curl.Lib.Smtp.sourceTU_fn_cr_eob_init (cr_eob_init_inferred_spec prog.tags P0) := by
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

/-- `smtp_dophase_done`: footprint inferred by `pcm_infer_fn`.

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
def smtp_dophase_done_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Smtp.sourceTU_fn_smtp_dophase_done.params.map (·.ty)
  retTy := Curl.Lib.Smtp.sourceTU_fn_smtp_dophase_done.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "curl_pp_transfer" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Smtp.sourceTU_fn_smtp_dophase_done.retTy rv⌝

theorem smtp_dophase_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "smtp_dophase_done" ++ prog.globalEnv).lookup "Curl_xfer_setup_nop" = none)
    (hce0 : enumConst? prog.tags "Curl_xfer_setup_nop" = none)
    (hcp0 : prog.fnProtos "Curl_xfer_setup_nop" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_xfer_setup_nop" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "SMTP") "transfer" = some (0, (.typedef "curl_pp_transfer" (.int .u32))))
    (hen0 : enumConst? prog.tags "PPTRANSFER_BODY" = some 0)
    (hgl0 : (prog.fnStatics "smtp_dophase_done" ++ prog.globalEnv).lookup "PPTRANSFER_BODY" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "smtp_dophase_done" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "smtp_dophase_done" Curl.Lib.Smtp.sourceTU_fn_smtp_dophase_done (smtp_dophase_done_inferred_spec prog.tags P0) := by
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

/-- `smtp_state_postdata_resp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `smtp_state`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def smtp_state_postdata_resp_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Smtp.sourceTU_fn_smtp_state_postdata_resp.params.map (·.ty)
  retTy := Curl.Lib.Smtp.sourceTU_fn_smtp_state_postdata_resp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Smtp.sourceTU_fn_smtp_state_postdata_resp.retTy rv⌝

theorem smtp_state_postdata_resp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "smtp_state_postdata_resp" ++ prog.globalEnv).lookup "smtp_state" = none)
    (hce0 : enumConst? prog.tags "smtp_state" = none)
    (hcp0 : prog.fnProtos "smtp_state" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "smtp_conn")), (.typedef "smtpstate" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "smtp_conn")), (.typedef "smtpstate" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "smtp_conn")), (.typedef "smtpstate" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "smtp_state" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "smtp_conn")), (.typedef "smtpstate" (.int .u32))] false .void P0))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "smtp_state_postdata_resp" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "CURLE_WEIRD_SERVER_REPLY" = some 8)
    (hgl1 : (prog.fnStatics "smtp_state_postdata_resp" ++ prog.globalEnv).lookup "CURLE_WEIRD_SERVER_REPLY" = none)
    (hen2 : enumConst? prog.tags "SMTP_STOP" = some 0)
    (hgl2 : (prog.fnStatics "smtp_state_postdata_resp" ++ prog.globalEnv).lookup "SMTP_STOP" = none) :
    PCMBodyValid prog cfg ext n "smtp_state_postdata_resp" Curl.Lib.Smtp.sourceTU_fn_smtp_state_postdata_resp (smtp_state_postdata_resp_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, gc0⟩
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

end Curl.Proof.Inferred2.LibSmtp
