import OpenSSL.Code.ssl.quic.«quic_port.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_port.c`: bodies proved under an inferred footprint

`ossl_list_incoming_ch_head`, `ossl_list_incoming_ch_is_empty`, `ossl_list_incoming_ch_next`,
`ossl_list_incoming_ch_num`, `ossl_list_incoming_ch_prev`, `ossl_list_incoming_ch_tail`,
`ossl_quic_port_get0_demux`, `ossl_quic_port_get0_engine`,
`ossl_quic_port_get_ack_delay_exponent`, `ossl_quic_port_get_active_conn_id_limit`,
`ossl_quic_port_get_channel_ctx`, `ossl_quic_port_get_disable_active_migration`,
`ossl_quic_port_get_init_max_data`, `ossl_quic_port_get_init_max_stream_data`,
`ossl_quic_port_get_init_max_streams`, `ossl_quic_port_get_max_ack_delay`,
`ossl_quic_port_get_max_idle_timeout`, `ossl_quic_port_get_max_pending_channels`,
`ossl_quic_port_get_max_udp_payload_size`, `ossl_quic_port_get_net_rbio`,
`ossl_quic_port_get_net_wbio`, `ossl_quic_port_get_rx_short_dcid_len`,
`ossl_quic_port_get_tx_init_dcid_len`, `ossl_quic_port_is_addressed_r`,
`ossl_quic_port_is_addressed_w`, `ossl_quic_port_is_running`,
`ossl_quic_port_set_ack_delay_exponent`, `ossl_quic_port_set_active_conn_id_limit`,
`ossl_quic_port_set_allow_incoming`, `ossl_quic_port_set_disable_active_migration`,
`ossl_quic_port_set_init_max_data`, `ossl_quic_port_set_init_max_stream_data`,
`ossl_quic_port_set_init_max_streams`, `ossl_quic_port_set_max_ack_delay`,
`ossl_quic_port_set_max_idle_timeout`, `ossl_quic_port_set_max_pending_channels`,
`ossl_quic_port_set_max_udp_payload_size`, `ossl_quic_port_set_new_channel_cb`,
`ossl_quic_port_test_and_set_peeloff`, `port_transition_failed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicPort

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_incoming_ch_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_incoming_ch_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_incoming_ch_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_incoming_ch") "alpha" = some (0, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_incoming_ch_head" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_head (ossl_list_incoming_ch_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_incoming_ch_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_incoming_ch_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_incoming_ch_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_incoming_ch") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_incoming_ch_is_empty" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_is_empty (ossl_list_incoming_ch_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_incoming_ch_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_incoming_ch_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_incoming_ch_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "ossl_list_incoming_ch" = some (24, (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))]) "next" = some (0, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_incoming_ch_next" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_next (ossl_list_incoming_ch_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_incoming_ch_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_incoming_ch_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_incoming_ch_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_incoming_ch") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_incoming_ch_num" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_num (ossl_list_incoming_ch_num_inferred_spec prog.tags) := by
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

/-- `ossl_list_incoming_ch_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_incoming_ch_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_incoming_ch_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "ossl_list_incoming_ch" = some (24, (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))]) "prev" = some (8, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_incoming_ch_prev" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_prev (ossl_list_incoming_ch_prev_inferred_spec prog.tags) := by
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

/-- `ossl_list_incoming_ch_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_incoming_ch_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_incoming_ch_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_incoming_ch") "omega" = some (8, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_incoming_ch_tail" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_list_incoming_ch_tail (ossl_list_incoming_ch_tail_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get0_demux`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get0_demux_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_demux.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_demux.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "QUIC_DEMUX" (.structTy "quic_demux_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_demux.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "QUIC_DEMUX" (.structTy "quic_demux_st"))) g.2.2.2

theorem ossl_quic_port_get0_demux_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "demux" = some (64, (.ptr (.typedef "QUIC_DEMUX" (.structTy "quic_demux_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get0_demux" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_demux (ossl_quic_port_get0_demux_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get0_engine`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get0_engine_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_engine.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_engine.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_ENGINE" (.structTy "quic_engine_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_engine.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_ENGINE" (.structTy "quic_engine_st"))) g.2.2.2

theorem ossl_quic_port_get0_engine_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "engine" = some (0, (.ptr (.typedef "QUIC_ENGINE" (.structTy "quic_engine_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get0_engine" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get0_engine (ossl_quic_port_get0_engine_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_ack_delay_exponent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_ack_delay_exponent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_ack_delay_exponent.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_ack_delay_exponent.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 264 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 264) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_ack_delay_exponent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 264) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_get_ack_delay_exponent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "ack_delay_exponent" = some (264, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_ack_delay_exponent" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_ack_delay_exponent (ossl_quic_port_get_ack_delay_exponent_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_active_conn_id_limit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_active_conn_id_limit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_active_conn_id_limit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_active_conn_id_limit.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_active_conn_id_limit.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_active_conn_id_limit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "active_conn_id_limit" = some (256, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_active_conn_id_limit" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_active_conn_id_limit (ossl_quic_port_get_active_conn_id_limit_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_channel_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_channel_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_channel_ctx.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_channel_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_channel_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) g.2.2.2

theorem ossl_quic_port_get_channel_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "channel_ctx" = some (40, (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_channel_ctx" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_channel_ctx (ossl_quic_port_get_channel_ctx_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_disable_active_migration`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_disable_active_migration_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_disable_active_migration.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_disable_active_migration.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 265 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 265) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_disable_active_migration.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 265) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_get_disable_active_migration_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "disable_active_migration" = some (265, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_disable_active_migration" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_disable_active_migration (ossl_quic_port_get_disable_active_migration_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_init_max_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_init_max_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_data.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 200 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_init_max_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_data" = some (200, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_init_max_data" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_data (ossl_quic_port_get_init_max_data_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_init_max_stream_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_init_max_stream_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_stream_data.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_stream_data.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_stream_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem ossl_quic_port_get_init_max_stream_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_stream_data_uni" = some (224, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_stream_data_bidi_remote" = some (216, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_stream_data_bidi_local" = some (208, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_init_max_stream_data" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_stream_data (ossl_quic_port_get_init_max_stream_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_port_get_init_max_streams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_init_max_streams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_streams.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_streams.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_streams.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem ossl_quic_port_get_init_max_streams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_streams_uni" = some (240, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_streams_bidi" = some (232, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_init_max_streams" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_init_max_streams (ossl_quic_port_get_init_max_streams_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_max_ack_delay`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_max_ack_delay_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_ack_delay.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_ack_delay.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 248 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 248) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_ack_delay.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 248) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_max_ack_delay_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_ack_delay" = some (248, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_max_ack_delay" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_ack_delay (ossl_quic_port_get_max_ack_delay_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_max_idle_timeout`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_max_idle_timeout_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_idle_timeout.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_idle_timeout.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_idle_timeout.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_max_idle_timeout_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_idle_timeout" = some (184, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_max_idle_timeout" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_idle_timeout (ossl_quic_port_get_max_idle_timeout_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_max_pending_channels`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_max_pending_channels_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_pending_channels.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_pending_channels.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_pending_channels.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_max_pending_channels_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_pending_channels" = some (272, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_max_pending_channels" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_pending_channels (ossl_quic_port_get_max_pending_channels_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_max_udp_payload_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_max_udp_payload_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_udp_payload_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_udp_payload_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_udp_payload_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_max_udp_payload_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_udp_payload_size" = some (192, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_max_udp_payload_size" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_max_udp_payload_size (ossl_quic_port_get_max_udp_payload_size_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_net_rbio`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_net_rbio_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_rbio.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_rbio.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_rbio.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2

theorem ossl_quic_port_get_net_rbio_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "net_rbio" = some (48, (.ptr (.typedef "BIO" (.structTy "bio_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_net_rbio" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_rbio (ossl_quic_port_get_net_rbio_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_net_wbio`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_net_wbio_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_wbio.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_wbio.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_wbio.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "BIO" (.structTy "bio_st"))) g.2.2.2

theorem ossl_quic_port_get_net_wbio_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "net_wbio" = some (56, (.ptr (.typedef "BIO" (.structTy "bio_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_net_wbio" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_net_wbio (ossl_quic_port_get_net_wbio_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_rx_short_dcid_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_rx_short_dcid_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_rx_short_dcid_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_rx_short_dcid_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_rx_short_dcid_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_get_rx_short_dcid_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "rx_short_dcid_len" = some (168, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_rx_short_dcid_len" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_rx_short_dcid_len (ossl_quic_port_get_rx_short_dcid_len_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_get_tx_init_dcid_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_tx_init_dcid_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_tx_init_dcid_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_tx_init_dcid_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 169 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 169) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_tx_init_dcid_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 169) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_get_tx_init_dcid_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "tx_init_dcid_len" = some (169, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_tx_init_dcid_len" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_tx_init_dcid_len (ossl_quic_port_get_tx_init_dcid_len_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_is_addressed_r`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_is_addressed_r_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_r.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_r.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 170 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_r.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_is_addressed_r_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "addressed_mode_r" = some (170, (.bitField (.int .u32) 1 7))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_is_addressed_r" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_r (ossl_quic_port_is_addressed_r_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_is_addressed_w`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_is_addressed_w_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_w.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_w.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 170 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_w.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_is_addressed_w_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "addressed_mode_w" = some (170, (.bitField (.int .u32) 1 6))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_is_addressed_w" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed_w (ossl_quic_port_is_addressed_w_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_is_running`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_is_running_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_running.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_running.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 170 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_running.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_is_running_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "state" = some (170, (.bitField (.int .u32) 1 0)))
    (hen0 : enumConst? prog.tags "QUIC_PORT_STATE_RUNNING" = some 0)
    (hgl0 : (prog.fnStatics "ossl_quic_port_is_running" ++ prog.globalEnv).lookup "QUIC_PORT_STATE_RUNNING" = none) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_is_running" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_running (ossl_quic_port_is_running_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_ack_delay_exponent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_ack_delay_exponent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_ack_delay_exponent.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_ack_delay_exponent.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 264 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 264) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_ack_delay_exponent.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 264) (.int .u8)

theorem ossl_quic_port_set_ack_delay_exponent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "ack_delay_exponent" = some (264, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_ack_delay_exponent" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_ack_delay_exponent (ossl_quic_port_set_ack_delay_exponent_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_active_conn_id_limit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_active_conn_id_limit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_active_conn_id_limit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_active_conn_id_limit.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 256) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_active_conn_id_limit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 256) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_active_conn_id_limit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "active_conn_id_limit" = some (256, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_active_conn_id_limit" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_active_conn_id_limit (ossl_quic_port_set_active_conn_id_limit_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_allow_incoming`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_allow_incoming_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_allow_incoming.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_allow_incoming.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 170 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 170) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_allow_incoming.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 170) (.int .u8)

theorem ossl_quic_port_set_allow_incoming_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "allow_incoming" = some (170, (.bitField (.int .u32) 1 4))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_allow_incoming" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_allow_incoming (ossl_quic_port_set_allow_incoming_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_disable_active_migration`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_disable_active_migration_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_disable_active_migration.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_disable_active_migration.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 265 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 265) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_disable_active_migration.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 265) (.int .u8)

theorem ossl_quic_port_set_disable_active_migration_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "disable_active_migration" = some (265, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_disable_active_migration" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_disable_active_migration (ossl_quic_port_set_disable_active_migration_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_init_max_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_init_max_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_data.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_data.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 200 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 200) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 200) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_init_max_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_data" = some (200, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_init_max_data" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_data (ossl_quic_port_set_init_max_data_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_init_max_stream_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_init_max_stream_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_stream_data.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_stream_data.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .i32 g.2.2.2.1, .int .i32 g.2.2.2.2] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 216) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_stream_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 216) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 224) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_init_max_stream_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_stream_data_uni" = some (224, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_stream_data_bidi_remote" = some (216, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_stream_data_bidi_local" = some (208, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_init_max_stream_data" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_stream_data (ossl_quic_port_set_init_max_stream_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_port_set_init_max_streams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_init_max_streams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_streams.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_streams.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .i32 g.2.2.2] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 240) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_streams.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 240) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_init_max_streams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_streams_uni" = some (240, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_port_st") "init_max_streams_bidi" = some (232, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_init_max_streams" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_init_max_streams (ossl_quic_port_set_init_max_streams_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_port_set_max_ack_delay`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_max_ack_delay_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_ack_delay.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_ack_delay.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 248 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_ack_delay.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 248) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_max_ack_delay_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_ack_delay" = some (248, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_max_ack_delay" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_ack_delay (ossl_quic_port_set_max_ack_delay_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_max_idle_timeout`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_max_idle_timeout_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_idle_timeout.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_idle_timeout.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_idle_timeout.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 184) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_max_idle_timeout_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_idle_timeout" = some (184, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_max_idle_timeout" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_idle_timeout (ossl_quic_port_set_max_idle_timeout_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_max_pending_channels`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_max_pending_channels_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_pending_channels.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_pending_channels.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 272) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_pending_channels.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 272) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_max_pending_channels_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_pending_channels" = some (272, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_max_pending_channels" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_pending_channels (ossl_quic_port_set_max_pending_channels_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_max_udp_payload_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_max_udp_payload_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_udp_payload_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_udp_payload_size.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_udp_payload_size.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_port_set_max_udp_payload_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "max_udp_payload_size" = some (192, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_max_udp_payload_size" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_max_udp_payload_size (ossl_quic_port_set_max_udp_payload_size_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_set_new_channel_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_set_new_channel_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_new_channel_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_new_channel_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "ossl_quic_port_new_channel_cb_fn" (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_new_channel_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "ossl_quic_port_new_channel_cb_fn" (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr .void)

theorem ossl_quic_port_set_new_channel_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "new_channel_cb" = some (128, (.typedef "ossl_quic_port_new_channel_cb_fn" (.fnPtr .void [(.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_port_st") "new_channel_cb_arg" = some (136, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_set_new_channel_cb" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_set_new_channel_cb (ossl_quic_port_set_new_channel_cb_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_test_and_set_peeloff`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_test_and_set_peeloff_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_test_and_set_peeloff.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_test_and_set_peeloff.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 172 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 172) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_test_and_set_peeloff.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 172) (.int .i32)

theorem ossl_quic_port_test_and_set_peeloff_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "peeloff_mode" = some (172, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_test_and_set_peeloff" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_test_and_set_peeloff (ossl_quic_port_test_and_set_peeloff_inferred_spec prog.tags) := by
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

/-- `port_transition_failed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def port_transition_failed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_port_transition_failed.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_port_transition_failed.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 170 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 170) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_port_transition_failed.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 170) (.int .u8)

theorem port_transition_failed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "state" = some (170, (.bitField (.int .u32) 1 0)))
    (hen0 : enumConst? prog.tags "QUIC_PORT_STATE_FAILED" = some 1)
    (hgl0 : (prog.fnStatics "port_transition_failed" ++ prog.globalEnv).lookup "QUIC_PORT_STATE_FAILED" = none) :
    PCMBodyValid prog cfg ext n "port_transition_failed" OpenSSL.SslQuic.QuicPort.sourceTU_fn_port_transition_failed (port_transition_failed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicPort
