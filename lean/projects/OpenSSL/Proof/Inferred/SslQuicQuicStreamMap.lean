import OpenSSL.Code.ssl.quic.«quic_stream_map.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_stream_map.c`: bodies proved under an inferred footprint

`cmp_stream`, `hash_stream`, `ossl_quic_stream_map_ensure_send_part_id`,
`ossl_quic_stream_map_get_accept_queue_len`, `ossl_quic_stream_map_is_shutdown_flush_finished`,
`ossl_quic_stream_map_notify_app_read_reset_recv_part`,
`ossl_quic_stream_map_notify_reset_stream_acked`,
`ossl_quic_stream_map_notify_size_known_recv_part`,
`ossl_quic_stream_map_notify_totally_received`, `ossl_quic_stream_map_set_rr_stepping`,
`qsm_recv_part_is_terminal`, `qsm_send_part_permits_gc`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicStreamMap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cmp_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cmp_stream_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_cmp_stream.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_cmp_stream.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_cmp_stream.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2)

theorem cmp_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "id" = some (56, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "cmp_stream" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_cmp_stream (cmp_stream_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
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

/-- `hash_stream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hash_stream_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_hash_stream.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_hash_stream.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_hash_stream.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem hash_stream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "id" = some (56, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "hash_stream" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_hash_stream (hash_stream_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_map_ensure_send_part_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_ensure_send_part_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_ensure_send_part_id.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_ensure_send_part_id.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 257 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 257) (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_ensure_send_part_id.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 257) (.int .u8)

theorem ossl_quic_stream_map_ensure_send_part_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_ensure_send_part_id" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_ensure_send_part_id (ossl_quic_stream_map_ensure_send_part_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `ossl_quic_stream_map_get_accept_queue_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_get_accept_queue_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_accept_queue_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_accept_queue_len.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_accept_queue_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem ossl_quic_stream_map_get_accept_queue_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "num_accept_uni" = some (88, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "num_accept_bidi" = some (80, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_get_accept_queue_len" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_accept_queue_len (ossl_quic_stream_map_get_accept_queue_len_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_stream_map_is_shutdown_flush_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_is_shutdown_flush_finished_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_is_shutdown_flush_finished.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_is_shutdown_flush_finished.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_is_shutdown_flush_finished.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_stream_map_is_shutdown_flush_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "num_shutdown_flush" = some (96, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_is_shutdown_flush_finished" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_is_shutdown_flush_finished (ossl_quic_stream_map_is_shutdown_flush_finished_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_map_notify_app_read_reset_recv_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_notify_app_read_reset_recv_part_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_app_read_reset_recv_part.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_app_read_reset_recv_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 258 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 258) (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_app_read_reset_recv_part.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 258) (.int .u8)

theorem ossl_quic_stream_map_notify_app_read_reset_recv_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_notify_app_read_reset_recv_part" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_app_read_reset_recv_part (ossl_quic_stream_map_notify_app_read_reset_recv_part_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `ossl_quic_stream_map_notify_reset_stream_acked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_notify_reset_stream_acked_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_reset_stream_acked.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_reset_stream_acked.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 257 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 257) (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_reset_stream_acked.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 257) (.int .u8)

theorem ossl_quic_stream_map_notify_reset_stream_acked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_notify_reset_stream_acked" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_reset_stream_acked (ossl_quic_stream_map_notify_reset_stream_acked_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `ossl_quic_stream_map_notify_size_known_recv_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_notify_size_known_recv_part_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_size_known_recv_part.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_size_known_recv_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 258 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 258) (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_size_known_recv_part.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 258) (.int .u8)

theorem ossl_quic_stream_map_notify_size_known_recv_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_notify_size_known_recv_part" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_size_known_recv_part (ossl_quic_stream_map_notify_size_known_recv_part_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, v0⟩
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

/-- `ossl_quic_stream_map_notify_totally_received`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_notify_totally_received_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_totally_received.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_totally_received.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 260 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 258) (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 260) (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_totally_received.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 258) (.int .u8) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 260) (.int .u8)

theorem ossl_quic_stream_map_notify_totally_received_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_stream_st") "want_stop_sending" = some (260, (.bitField (.int .u32) 1 2))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_notify_totally_received" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_notify_totally_received (ossl_quic_stream_map_notify_totally_received_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1⟩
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

/-- `ossl_quic_stream_map_set_rr_stepping`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_set_rr_stepping_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_set_rr_stepping.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_set_rr_stepping.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_set_rr_stepping.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64))

theorem ossl_quic_stream_map_set_rr_stepping_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "rr_stepping" = some (64, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "rr_counter" = some (72, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_set_rr_stepping" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_set_rr_stepping (ossl_quic_stream_map_set_rr_stepping_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qsm_recv_part_is_terminal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qsm_recv_part_is_terminal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_recv_part_is_terminal.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_recv_part_is_terminal.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 258 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_recv_part_is_terminal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem qsm_recv_part_is_terminal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "qsm_recv_part_is_terminal" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_recv_part_is_terminal (qsm_recv_part_is_terminal_inferred_spec prog.tags) := by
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

/-- `qsm_send_part_permits_gc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qsm_send_part_permits_gc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_send_part_permits_gc.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_send_part_permits_gc.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 257 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_send_part_permits_gc.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem qsm_send_part_permits_gc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "qsm_send_part_permits_gc" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_send_part_permits_gc (qsm_send_part_permits_gc_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicStreamMap
