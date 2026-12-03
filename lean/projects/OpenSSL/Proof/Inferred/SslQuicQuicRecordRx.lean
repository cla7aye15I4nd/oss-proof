import OpenSSL.Code.ssl.quic.«quic_record_rx.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_record_rx.c`: bodies proved under an inferred footprint

`ossl_list_rxe_head`, `ossl_list_rxe_is_empty`, `ossl_list_rxe_next`, `ossl_list_rxe_prev`,
`ossl_qrx_get_bytes_received`, `ossl_qrx_get_cur_forged_pkt_count`,
`ossl_qrx_get_short_hdr_conn_id_len`, `ossl_qrx_newref`, `ossl_qrx_pkt_orphan`,
`ossl_qrx_pkt_up_ref`, `ossl_qrx_set_key_update_cb`, `ossl_qrx_set_late_validation_cb`,
`ossl_qrx_set_msg_callback`, `ossl_qrx_set_msg_callback_arg`, `qrx_determine_enc_level`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicRecordRx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_rxe_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_rxe_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "RXE" (.structTy "rxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "RXE" (.structTy "rxe_st"))) g.2.2.2

theorem ossl_list_rxe_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_rxe") "alpha" = some (0, (.ptr (.typedef "RXE" (.structTy "rxe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_rxe_head" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_head (ossl_list_rxe_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_rxe_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_rxe_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_rxe_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_rxe") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_rxe_is_empty" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_is_empty (ossl_list_rxe_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_rxe_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_rxe_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "RXE" (.structTy "rxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "RXE" (.structTy "rxe_st"))) g.2.2.2

theorem ossl_list_rxe_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rxe_st") "ossl_list_rxe" = some (72, (.anonStruct [("next", (.ptr (.typedef "RXE" (.structTy "rxe_st")))), ("prev", (.ptr (.typedef "RXE" (.structTy "rxe_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "RXE" (.structTy "rxe_st")))), ("prev", (.ptr (.typedef "RXE" (.structTy "rxe_st"))))]) "next" = some (0, (.ptr (.typedef "RXE" (.structTy "rxe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_rxe_next" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_next (ossl_list_rxe_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_rxe_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_rxe_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "RXE" (.structTy "rxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "RXE" (.structTy "rxe_st"))) g.2.2.2

theorem ossl_list_rxe_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rxe_st") "ossl_list_rxe" = some (72, (.anonStruct [("next", (.ptr (.typedef "RXE" (.structTy "rxe_st")))), ("prev", (.ptr (.typedef "RXE" (.structTy "rxe_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "RXE" (.structTy "rxe_st")))), ("prev", (.ptr (.typedef "RXE" (.structTy "rxe_st"))))]) "prev" = some (8, (.ptr (.typedef "RXE" (.structTy "rxe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_rxe_prev" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_list_rxe_prev (ossl_list_rxe_prev_inferred_spec prog.tags) := by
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

/-- `ossl_qrx_get_bytes_received`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_get_bytes_received_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_bytes_received.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_bytes_received.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 1000 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1000) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_bytes_received.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1000) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_qrx_get_bytes_received_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "bytes_received" = some (1000, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_get_bytes_received" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_bytes_received (ossl_qrx_get_bytes_received_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_qrx_get_cur_forged_pkt_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_get_cur_forged_pkt_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_cur_forged_pkt_count.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_cur_forged_pkt_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1008 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1008) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_cur_forged_pkt_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1008) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_qrx_get_cur_forged_pkt_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "forged_pkt_count" = some (1008, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_get_cur_forged_pkt_count" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_cur_forged_pkt_count (ossl_qrx_get_cur_forged_pkt_count_inferred_spec prog.tags) := by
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

/-- `ossl_qrx_get_short_hdr_conn_id_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_get_short_hdr_conn_id_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_short_hdr_conn_id_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_short_hdr_conn_id_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_short_hdr_conn_id_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_qrx_get_short_hdr_conn_id_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "short_conn_id_len" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_get_short_hdr_conn_id_len" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_get_short_hdr_conn_id_len (ossl_qrx_get_short_hdr_conn_id_len_inferred_spec prog.tags) := by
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

/-- `ossl_qrx_newref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_newref_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_newref.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_newref.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1088 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1088) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_newref.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1088) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem ossl_qrx_newref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "refcount" = some (1088, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_newref" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_newref (ossl_qrx_newref_inferred_spec prog.tags) := by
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

/-- `ossl_qrx_pkt_orphan`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_pkt_orphan_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_orphan.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_orphan.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_orphan.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64))

theorem ossl_qrx_pkt_orphan_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rxe_st") "refcount" = some (104, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_pkt_orphan" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_orphan (ossl_qrx_pkt_orphan_inferred_spec prog.tags) := by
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

/-- `ossl_qrx_pkt_up_ref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_pkt_up_ref_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_up_ref.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_up_ref.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_up_ref.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64))

theorem ossl_qrx_pkt_up_ref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rxe_st") "refcount" = some (104, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_pkt_up_ref" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_pkt_up_ref (ossl_qrx_pkt_up_ref_inferred_spec prog.tags) := by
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

/-- `ossl_qrx_set_key_update_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_set_key_update_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_key_update_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_key_update_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 1048 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1040) (.typedef "ossl_qrx_key_update_cb *" (.fnPtr .void [(.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1048) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_key_update_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1040) (.typedef "ossl_qrx_key_update_cb *" (.fnPtr .void [(.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1048) (.ptr .void)

theorem ossl_qrx_set_key_update_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "key_update_cb" = some (1040, (.typedef "ossl_qrx_key_update_cb *" (.fnPtr .void [(.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "key_update_cb_arg" = some (1048, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_set_key_update_cb" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_key_update_cb (ossl_qrx_set_key_update_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_qrx_set_late_validation_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_set_late_validation_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_late_validation_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_late_validation_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 1032 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1024) (.typedef "ossl_qrx_late_validation_cb *" (.fnPtr (.int .i32) [(.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.int .i32), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1032) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_late_validation_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1024) (.typedef "ossl_qrx_late_validation_cb *" (.fnPtr (.int .i32) [(.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.int .i32), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1032) (.ptr .void)

theorem ossl_qrx_set_late_validation_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "validation_cb" = some (1024, (.typedef "ossl_qrx_late_validation_cb *" (.fnPtr (.int .i32) [(.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), (.int .i32), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "validation_cb_arg" = some (1032, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_set_late_validation_cb" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_late_validation_cb (ossl_qrx_set_late_validation_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_qrx_set_msg_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_set_msg_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 1080 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1064) (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1080) (.ptr (.typedef "SSL" (.structTy "ssl_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1064) (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1080) (.ptr (.typedef "SSL" (.structTy "ssl_st")))

theorem ossl_qrx_set_msg_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "msg_callback" = some (1064, (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "msg_callback_ssl" = some (1080, (.ptr (.typedef "SSL" (.structTy "ssl_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_set_msg_callback" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback (ossl_qrx_set_msg_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_qrx_set_msg_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_set_msg_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback_arg.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 1072 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1072) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback_arg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1072) (.ptr .void)

theorem ossl_qrx_set_msg_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "msg_callback_arg" = some (1072, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_set_msg_callback_arg" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_set_msg_callback_arg (ossl_qrx_set_msg_callback_arg_inferred_spec prog.tags) := by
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

/-- `qrx_determine_enc_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qrx_determine_enc_level_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_qrx_determine_enc_level.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_qrx_determine_enc_level.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_qrx_determine_enc_level.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem qrx_determine_enc_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_pkt_hdr_st") "type" = some (0, (.bitField (.int .u32) 8 0)))
    (hen0 : enumConst? prog.tags "QUIC_ENC_LEVEL_INITIAL" = some 0)
    (hgl0 : (prog.fnStatics "qrx_determine_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_INITIAL" = none)
    (hen1 : enumConst? prog.tags "QUIC_ENC_LEVEL_HANDSHAKE" = some 2)
    (hgl1 : (prog.fnStatics "qrx_determine_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_HANDSHAKE" = none)
    (hen2 : enumConst? prog.tags "QUIC_ENC_LEVEL_0RTT" = some 1)
    (hgl2 : (prog.fnStatics "qrx_determine_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_0RTT" = none)
    (hen3 : enumConst? prog.tags "QUIC_ENC_LEVEL_1RTT" = some 3)
    (hgl3 : (prog.fnStatics "qrx_determine_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_1RTT" = none) :
    PCMBodyValid prog cfg ext n "qrx_determine_enc_level" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_qrx_determine_enc_level (qrx_determine_enc_level_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicRecordRx
