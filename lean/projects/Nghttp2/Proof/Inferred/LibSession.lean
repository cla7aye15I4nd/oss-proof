import Nghttp2.Code.lib.«nghttp2_session.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_session.c`: bodies proved under an inferred footprint

`check_ext_type_set`, `get_error_code_from_lib_error_code`, `is_non_fatal`,
`nghttp2_session_get_local_window_size`, `nghttp2_session_set_next_stream_id`,
`nghttp2_session_set_user_data`, `session_allow_incoming_new_stream`,
`session_enforce_http_messaging`, `session_is_incoming_concurrent_streams_max`,
`session_is_incoming_concurrent_streams_pending_max`,
`session_is_outgoing_concurrent_streams_max`, `session_trailer_headers`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibSession

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_ext_type_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_ext_type_set_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_check_ext_type_set.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_check_ext_type_set.retTy
  ghost := BlockId × Nat × BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (((((↑g.2.2.1.toNat : Int).bmod 4294967296).tdiv 8).bmod 4294967296).toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_check_ext_type_set.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2

theorem check_ext_type_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "check_ext_type_set" Nghttp2.Lib.Session.sessionTU_fn_check_ext_type_set (check_ext_type_set_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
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

/-- `get_error_code_from_lib_error_code`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_error_code_from_lib_error_code_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_get_error_code_from_lib_error_code.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_get_error_code_from_lib_error_code.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_get_error_code_from_lib_error_code.retTy rv⌝

theorem get_error_code_from_lib_error_code_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "NGHTTP2_STREAM_CLOSED" = some 5)
    (hgl0 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_CLOSED" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_COMPRESSION_ERROR" = some 9)
    (hgl1 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_COMPRESSION_ERROR" = none)
    (hen2 : enumConst? prog.tags "NGHTTP2_FRAME_SIZE_ERROR" = some 6)
    (hgl2 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_FRAME_SIZE_ERROR" = none)
    (hen3 : enumConst? prog.tags "NGHTTP2_FLOW_CONTROL_ERROR" = some 3)
    (hgl3 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_FLOW_CONTROL_ERROR" = none)
    (hen4 : enumConst? prog.tags "NGHTTP2_REFUSED_STREAM" = some 7)
    (hgl4 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_REFUSED_STREAM" = none)
    (hen5 : enumConst? prog.tags "NGHTTP2_PROTOCOL_ERROR" = some 1)
    (hgl5 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_PROTOCOL_ERROR" = none)
    (hen6 : enumConst? prog.tags "NGHTTP2_INTERNAL_ERROR" = some 2)
    (hgl6 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_INTERNAL_ERROR" = none)
    (hen7 : enumConst? prog.tags "NGHTTP2_CANCEL" = some 8)
    (hgl7 : (prog.fnStatics "get_error_code_from_lib_error_code" ++ prog.globalEnv).lookup "NGHTTP2_CANCEL" = none) :
    PCMBodyValid prog cfg ext n "get_error_code_from_lib_error_code" Nghttp2.Lib.Session.sessionTU_fn_get_error_code_from_lib_error_code (get_error_code_from_lib_error_code_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_non_fatal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_non_fatal_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_is_non_fatal.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_is_non_fatal.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_is_non_fatal.retTy rv⌝

theorem is_non_fatal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_FATAL" = some (-900))
    (hgl0 : (prog.fnStatics "is_non_fatal" ++ prog.globalEnv).lookup "NGHTTP2_ERR_FATAL" = none) :
    PCMBodyValid prog cfg ext n "is_non_fatal" Nghttp2.Lib.Session.sessionTU_fn_is_non_fatal (is_non_fatal_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_session_get_local_window_size`: footprint inferred by `pcm_infer_fn`.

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
def nghttp2_session_get_local_window_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_get_local_window_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_get_local_window_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2740 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.toInt - g.2.2.2.1.toInt ∧ g.2.2.2.2.toInt - g.2.2.2.1.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2728) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2740) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_get_local_window_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2728) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2740) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.2)

theorem nghttp2_session_get_local_window_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "local_window_size" = some (2740, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_session") "recv_window_size" = some (2728, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) :
    PCMBodyValid prog cfg ext n "nghttp2_session_get_local_window_size" Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_get_local_window_size (nghttp2_session_get_local_window_size_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_session_set_next_stream_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_session_set_next_stream_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_next_stream_id.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_next_stream_id.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 2831 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 2696) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2831) g.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_next_stream_id.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2696) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsTo tags g.1 (g.2.1 + 2831) g.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2)

theorem nghttp2_session_set_next_stream_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "next_stream_id" = some (2696, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_session") "server" = some (2831, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_ARGUMENT" = some (-501))
    (hgl0 : (prog.fnStatics "nghttp2_session_set_next_stream_id" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_ARGUMENT" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_session_set_next_stream_id" Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_next_stream_id (nghttp2_session_set_next_stream_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_session_set_user_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_session_set_user_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_user_data.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_user_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 2488 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2488) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_user_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2488) (.ptr .void)

theorem nghttp2_session_set_user_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "user_data" = some (2488, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "nghttp2_session_set_user_data" Nghttp2.Lib.Session.sessionTU_fn_nghttp2_session_set_user_data (nghttp2_session_set_user_data_inferred_spec prog.tags) := by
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

/-- `session_allow_incoming_new_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def session_allow_incoming_new_stream_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_session_allow_incoming_new_stream.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_session_allow_incoming_new_stream.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2832 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2832) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_session_allow_incoming_new_stream.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2832) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)

theorem session_allow_incoming_new_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "goaway_flags" = some (2832, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "session_allow_incoming_new_stream" Nghttp2.Lib.Session.sessionTU_fn_session_allow_incoming_new_stream (session_allow_incoming_new_stream_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `session_enforce_http_messaging`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def session_enforce_http_messaging_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_session_enforce_http_messaging.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_session_enforce_http_messaging.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2812 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2812) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_session_enforce_http_messaging.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2812) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem session_enforce_http_messaging_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "opt_flags" = some (2812, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "session_enforce_http_messaging" Nghttp2.Lib.Session.sessionTU_fn_session_enforce_http_messaging (session_enforce_http_messaging_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `session_is_incoming_concurrent_streams_max`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def session_is_incoming_concurrent_streams_max_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_max.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_max.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2788 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2788) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_max.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2788) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem session_is_incoming_concurrent_streams_max_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "local_settings" = some (2780, (.typedef "nghttp2_settings_storage" (.anonStruct [("header_table_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_push", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_concurrent_streams", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("initial_window_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_frame_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_header_list_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_connect_protocol", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("no_rfc7540_priorities", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("header_table_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_push", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_concurrent_streams", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("initial_window_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_frame_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_header_list_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_connect_protocol", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("no_rfc7540_priorities", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]) "max_concurrent_streams" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_session") "num_incoming_streams" = some (2584, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp2_session") "num_incoming_closing_streams" = some (2592, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "session_is_incoming_concurrent_streams_max" Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_max (session_is_incoming_concurrent_streams_max_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `session_is_incoming_concurrent_streams_pending_max`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def session_is_incoming_concurrent_streams_pending_max_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_pending_max.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_pending_max.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2816 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2816) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_pending_max.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2584) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2816) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)

theorem session_is_incoming_concurrent_streams_pending_max_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "pending_local_max_concurrent_stream" = some (2816, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_session") "num_incoming_streams" = some (2584, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "session_is_incoming_concurrent_streams_pending_max" Nghttp2.Lib.Session.sessionTU_fn_session_is_incoming_concurrent_streams_pending_max (session_is_incoming_concurrent_streams_pending_max_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `session_is_outgoing_concurrent_streams_max`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def session_is_outgoing_concurrent_streams_max_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_session_is_outgoing_concurrent_streams_max.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_session_is_outgoing_concurrent_streams_max.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2756 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2576) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2756) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_session_is_outgoing_concurrent_streams_max.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2576) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2756) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)

theorem session_is_outgoing_concurrent_streams_max_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_session") "remote_settings" = some (2748, (.typedef "nghttp2_settings_storage" (.anonStruct [("header_table_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_push", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_concurrent_streams", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("initial_window_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_frame_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_header_list_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_connect_protocol", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("no_rfc7540_priorities", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("header_table_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_push", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_concurrent_streams", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("initial_window_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_frame_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_header_list_size", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("enable_connect_protocol", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("no_rfc7540_priorities", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]) "max_concurrent_streams" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_session") "num_outgoing_streams" = some (2576, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "session_is_outgoing_concurrent_streams_max" Nghttp2.Lib.Session.sessionTU_fn_session_is_outgoing_concurrent_streams_max (session_is_outgoing_concurrent_streams_max_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `session_trailer_headers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def session_trailer_headers_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Session.sessionTU_fn_session_trailer_headers.params.map (·.ty)
  retTy := Nghttp2.Lib.Session.sessionTU_fn_session_trailer_headers.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 32 × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 2831 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2831) g.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 12) g.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 56) g.2.2.2.2.2.2.1 (.typedef "nghttp2_headers_category" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Session.sessionTU_fn_session_trailer_headers.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2831) g.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 12) g.2.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 56) g.2.2.2.2.2.2.1 (.typedef "nghttp2_headers_category" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)

theorem session_trailer_headers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "type" = some (12, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_session") "server" = some (2831, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("padlen", (.typedef "size_t" (.int .u64))), ("pri_spec", (.typedef "nghttp2_priority_spec" (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("weight", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("exclusive", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("nva", (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), ("nvlen", (.typedef "size_t" (.int .u64))), ("cat", (.typedef "nghttp2_headers_category" (.int .u32)))]) "cat" = some (56, (.typedef "nghttp2_headers_category" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "http_flags" = some (112, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hen0 : enumConst? prog.tags "NGHTTP2_HEADERS" = some 1)
    (hgl0 : (prog.fnStatics "session_trailer_headers" ++ prog.globalEnv).lookup "NGHTTP2_HEADERS" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_HCAT_HEADERS" = some 3)
    (hgl1 : (prog.fnStatics "session_trailer_headers" ++ prog.globalEnv).lookup "NGHTTP2_HCAT_HEADERS" = none) :
    PCMBodyValid prog cfg ext n "session_trailer_headers" Nghttp2.Lib.Session.sessionTU_fn_session_trailer_headers (session_trailer_headers_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, v3, v0, v2⟩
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

end Nghttp2.Proof.Inferred.LibSession
