import Curl.Code.lib.«ws.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ws.c`: bodies proved under an inferred footprint

`cr_ws_close`, `cr_ws_init`, `cr_ws_total_length`, `update_meta`, `ws_dec_next_frame`,
`ws_dec_reset`, `ws_enc_reset`, `ws_frame_name_of_op`, `ws_payload_unsent`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibWs

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_ws_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_ws_close_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_cr_ws_close.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_cr_ws_close.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_cr_ws_close.retTy rv⌝

theorem cr_ws_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "cr_ws_close" Curl.Lib.Ws.sourceTU_fn_cr_ws_close (cr_ws_close_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `cr_ws_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_ws_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_cr_ws_init.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_cr_ws_init.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_cr_ws_init.retTy rv⌝

theorem cr_ws_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cr_ws_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cr_ws_init" Curl.Lib.Ws.sourceTU_fn_cr_ws_init (cr_ws_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `cr_ws_total_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_ws_total_length_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_cr_ws_total_length.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_cr_ws_total_length.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_cr_ws_total_length.retTy rv⌝

theorem cr_ws_total_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "cr_ws_total_length" Curl.Lib.Ws.sourceTU_fn_cr_ws_total_length (cr_ws_total_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `update_meta`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def update_meta_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_update_meta.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_update_meta.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1, .int .i64 g.2.2.2.2.1, .int .i64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 + 504 < ptrDiffLimit ∧ (-9223372036854775808 ≤ g.2.2.2.2.2.1.toInt - g.2.2.2.2.1.toInt ∧ g.2.2.2.2.2.1.toInt - g.2.2.2.2.1.toInt ≤ 9223372036854775807)⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 480) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 484) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 488) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 496) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 504) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_update_meta.retTy rv⌝

theorem update_meta_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "websocket") "recvframe" = some (480, (.structTy "curl_ws_frame")))
    (hfl1 : fieldLayout? prog.tags (.structTy "curl_ws_frame") "age" = some (0, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "curl_ws_frame") "flags" = some (4, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "curl_ws_frame") "offset" = some (8, (.typedef "curl_off_t" (.int .i64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "curl_ws_frame") "len" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "curl_ws_frame") "bytesleft" = some (16, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "update_meta" Curl.Lib.Ws.sourceTU_fn_update_meta (update_meta_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4, _x5⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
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
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ws_dec_next_frame`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def ws_dec_next_frame_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_dec_next_frame.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_dec_next_frame.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 44 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2 + 36) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 44) (.enumTy "ws_dec_state" true)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_dec_next_frame.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2 + 36) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 44) (.enumTy "ws_dec_state" true)

theorem ws_dec_next_frame_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ws_decoder") "frame_age" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ws_decoder") "frame_flags" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ws_decoder") "payload_offset" = some (8, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ws_decoder") "payload_len" = some (16, (.typedef "curl_off_t" (.int .i64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ws_decoder") "head_len" = some (36, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ws_decoder") "head_total" = some (40, (.int .i32)))
    (hfl6 : fieldLayout? prog.tags (.structTy "ws_decoder") "state" = some (44, (.enumTy "ws_dec_state" true)))
    (hen0 : enumConst? prog.tags "WS_DEC_INIT" = some 0)
    (hgl0 : (prog.fnStatics "ws_dec_next_frame" ++ prog.globalEnv).lookup "WS_DEC_INIT" = none) :
    PCMBodyValid prog cfg ext n "ws_dec_next_frame" Curl.Lib.Ws.sourceTU_fn_ws_dec_next_frame (ws_dec_next_frame_inferred_spec prog.tags) := by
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

/-- `ws_dec_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def ws_dec_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_dec_reset.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_dec_reset.retTy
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
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_dec_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.enumTy "ws_dec_state" true) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 52) (.int .u8)

theorem ws_dec_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ws_decoder") "frame_age" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ws_decoder") "frame_flags" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ws_decoder") "payload_offset" = some (8, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ws_decoder") "payload_len" = some (16, (.typedef "curl_off_t" (.int .i64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ws_decoder") "head_len" = some (36, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ws_decoder") "head_total" = some (40, (.int .i32)))
    (hfl6 : fieldLayout? prog.tags (.structTy "ws_decoder") "state" = some (44, (.enumTy "ws_dec_state" true)))
    (hfl7 : fieldLayout? prog.tags (.structTy "ws_decoder") "cont_flags" = some (48, (.int .i32)))
    (hfl8 : fieldLayout? prog.tags (.structTy "ws_decoder") "seen_close" = some (52, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hen0 : enumConst? prog.tags "WS_DEC_INIT" = some 0)
    (hgl0 : (prog.fnStatics "ws_dec_reset" ++ prog.globalEnv).lookup "WS_DEC_INIT" = none) :
    PCMBodyValid prog cfg ext n "ws_dec_reset" Curl.Lib.Ws.sourceTU_fn_ws_dec_reset (ws_dec_reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v8⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ws_enc_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def ws_enc_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_enc_reset.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_enc_reset.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 29 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u32) ∗
    PointsToRW tags g.1 (g.2.1 + 29) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_enc_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 29) (.int .u8)

theorem ws_enc_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ws_encoder") "payload_remain" = some (8, (.typedef "curl_off_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ws_encoder") "xori" = some (16, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ws_encoder") "contfragment" = some (29, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "ws_enc_reset" Curl.Lib.Ws.sourceTU_fn_ws_enc_reset (ws_enc_reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ws_frame_name_of_op`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ws_frame_name_of_op_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_frame_name_of_op.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_frame_name_of_op.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_frame_name_of_op.retTy rv⌝

theorem ws_frame_name_of_op_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ws_frame_name_of_op" Curl.Lib.Ws.sourceTU_fn_ws_frame_name_of_op (ws_frame_name_of_op_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ws_payload_unsent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ws_payload_unsent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ws.sourceTU_fn_ws_payload_unsent.params.map (·.ty)
  retTy := Curl.Lib.Ws.sourceTU_fn_ws_payload_unsent.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 800 < ptrDiffLimit ∧ (-9223372036854775808 ≤ g.2.2.2.2.2.toInt - g.2.2.2.2.1.toInt ∧ g.2.2.2.2.2.toInt - g.2.2.2.2.1.toInt ≤ 9223372036854775807)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 784) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 792) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 800) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ws.sourceTU_fn_ws_payload_unsent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 784) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 792) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 800) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.2)

theorem ws_payload_unsent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "websocket") "data_end" = some (800, (.typedef "curl_off_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "websocket") "sendbuf_out" = some (792, (.typedef "curl_off_t" (.int .i64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "websocket") "sendbuf_payload" = some (784, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ws_payload_unsent" Curl.Lib.Ws.sourceTU_fn_ws_payload_unsent (ws_payload_unsent_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibWs
