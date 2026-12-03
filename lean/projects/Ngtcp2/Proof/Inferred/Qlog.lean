import Ngtcp2.Code.lib.«ngtcp2_qlog.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_qlog.c`: bodies proved under an inferred footprint

`ngtcp2_qlog_init`, `qlog_error`, `qlog_pkt_has_pkt_num`, `qlog_pkt_has_token`, `qlog_pkt_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Qlog

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_qlog_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_qlog_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Qlog.sourceTU_fn_ngtcp2_qlog_init.params.map (·.ty)
  retTy := Ngtcp2.Qlog.sourceTU_fn_ngtcp2_qlog_init.retTy
  ghost := BlockId × Nat × Val × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ngtcp2_qlog_write" (.fnPtr .void [(.ptr .void), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Qlog.sourceTU_fn_ngtcp2_qlog_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ngtcp2_qlog_write" (.fnPtr .void [(.ptr .void), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr .void)

theorem ngtcp2_qlog_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_qlog") "write" = some (0, (.typedef "ngtcp2_qlog_write" (.fnPtr .void [(.ptr .void), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_qlog") "ts" = some (8, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_qlog") "last_ts" = some (16, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_qlog") "user_data" = some (56, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ngtcp2_qlog_init" Ngtcp2.Qlog.sourceTU_fn_ngtcp2_qlog_init (ngtcp2_qlog_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qlog_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def qlog_error_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) (_b4 : BlockId) (_b5 : BlockId) (_b6 : BlockId) (_b7 : BlockId) (_b8 : BlockId) (_b9 : BlockId) (_b10 : BlockId) (_b11 : BlockId) (_b12 : BlockId) (_b13 : BlockId) (_b14 : BlockId) (_b15 : BlockId) (_b16 : BlockId) (_b17 : BlockId) (_b18 : BlockId) : PCMFnSpec where
  paramTys := Ngtcp2.Qlog.sourceTU_fn_qlog_error.params.map (·.ty)
  retTy := Ngtcp2.Qlog.sourceTU_fn_qlog_error.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Qlog.sourceTU_fn_qlog_error.retTy rv⌝

theorem qlog_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId} {b8 : BlockId} {b9 : BlockId} {b10 : BlockId} {b11 : BlockId} {b12 : BlockId} {b13 : BlockId} {b14 : BlockId} {b15 : BlockId} {b16 : BlockId} {b17 : BlockId} {b18 : BlockId}
    (hgv1 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_no_error" = some (b1, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv2 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_internal_error" = some (b2, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv3 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_connection_refused" = some (b3, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv4 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_flow_control_error" = some (b4, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv5 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_stream_limit_error" = some (b5, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv6 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_stream_state_error" = some (b6, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv7 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_final_size_error" = some (b7, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv8 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_frame_encoding_error" = some (b8, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv9 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_transport_parameter_error" = some (b9, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv10 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_connection_id_limit_error" = some (b10, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv11 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_protocol_violation" = some (b11, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv12 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_invalid_token" = some (b12, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv13 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_application_error" = some (b13, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv14 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_crypto_buffer_exceeded" = some (b14, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv15 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_key_update_error" = some (b15, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv16 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_aead_limit_reached" = some (b16, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv17 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_err_no_viable_path" = some (b17, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv18 : (prog.fnStatics "qlog_error" ++ prog.globalEnv).lookup "vec_unknown" = some (b18, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec"))))) :
    PCMBodyValid prog cfg ext n "qlog_error" Ngtcp2.Qlog.sourceTU_fn_qlog_error (qlog_error_inferred_spec prog.tags b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qlog_pkt_has_pkt_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qlog_pkt_has_pkt_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_pkt_num.params.map (·.ty)
  retTy := Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_pkt_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 109 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 109) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_pkt_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 109) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2)

theorem qlog_pkt_has_pkt_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_hd") "flags" = some (109, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_hd") "type" = some (108, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "NGTCP2_PKT_1RTT" = some 64)
    (hgl0 : (prog.fnStatics "qlog_pkt_has_pkt_num" ++ prog.globalEnv).lookup "NGTCP2_PKT_1RTT" = none) :
    PCMBodyValid prog cfg ext n "qlog_pkt_has_pkt_num" Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_pkt_num (qlog_pkt_has_pkt_num_inferred_spec prog.tags) := by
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

/-- `qlog_pkt_has_token`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qlog_pkt_has_token_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_token.params.map (·.ty)
  retTy := Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_token.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 109 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 109) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_token.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 109) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2)

theorem qlog_pkt_has_token_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_hd") "tokenlen" = some (80, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_hd") "flags" = some (109, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_hd") "type" = some (108, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "NGTCP2_PKT_INITIAL" = some 16)
    (hgl0 : (prog.fnStatics "qlog_pkt_has_token" ++ prog.globalEnv).lookup "NGTCP2_PKT_INITIAL" = none)
    (hen1 : enumConst? prog.tags "NGTCP2_PKT_RETRY" = some 19)
    (hgl1 : (prog.fnStatics "qlog_pkt_has_token" ++ prog.globalEnv).lookup "NGTCP2_PKT_RETRY" = none) :
    PCMBodyValid prog cfg ext n "qlog_pkt_has_token" Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_has_token (qlog_pkt_has_token_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qlog_pkt_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qlog_pkt_type_inferred_spec (tags : TypeEnv) (_b1 : BlockId) (_b2 : BlockId) (_b3 : BlockId) (_b4 : BlockId) (_b5 : BlockId) (_b6 : BlockId) (_b7 : BlockId) (_b8 : BlockId) : PCMFnSpec where
  paramTys := Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_type.params.map (·.ty)
  retTy := Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 108 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)

theorem qlog_pkt_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId} {b8 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_hd") "type" = some (108, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hgv1 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_initial" = some (b1, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv2 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_0rtt" = some (b2, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv3 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_handshake" = some (b3, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv4 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_retry" = some (b4, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv5 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_1rtt" = some (b5, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv6 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_version_negotiation" = some (b6, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv7 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_pkt_type_stateless_reset" = some (b7, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec")))))
    (hgv8 : (prog.fnStatics "qlog_pkt_type" ++ prog.globalEnv).lookup "vec_unknown" = some (b8, (.const_ (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec"))))) :
    PCMBodyValid prog cfg ext n "qlog_pkt_type" Ngtcp2.Qlog.sourceTU_fn_qlog_pkt_type (qlog_pkt_type_inferred_spec prog.tags b1 b2 b3 b4 b5 b6 b7 b8) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred.Qlog
