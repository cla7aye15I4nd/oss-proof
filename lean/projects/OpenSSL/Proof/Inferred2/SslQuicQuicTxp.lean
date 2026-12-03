import OpenSSL.Code.ssl.quic.«quic_txp.c»
import OpenSSL.Proof.Inferred.SslQuicQuicFifd
import OpenSSL.Proof.Inferred.SslQuicQuicTxpim
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_txp.c`: bodies that call functions

`ossl_quic_tx_packetiser_set_qlog_cb`, `txp_pkt_is_ack_only`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.SslQuicQuicTxp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_tx_packetiser_set_qlog_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_fifd_set_qlog_cb`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_set_qlog_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_qlog_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_qlog_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 440 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 432) (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 440) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_qlog_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 432) (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 440) (.ptr .void)

theorem ossl_quic_tx_packetiser_set_qlog_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_tx_packetiser_set_qlog_cb" ++ prog.globalEnv).lookup "ossl_quic_fifd_set_qlog_cb" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_fifd_set_qlog_cb" = none)
    (hcp0 : prog.fnProtos "ossl_quic_fifd_set_qlog_cb" = some ((OpenSSL.Proof.Inferred.SslQuicQuicFifd.ossl_quic_fifd_set_qlog_cb_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicFifd.ossl_quic_fifd_set_qlog_cb_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicFifd.ossl_quic_fifd_set_qlog_cb_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_fifd_set_qlog_cb" (OpenSSL.Proof.Inferred.SslQuicQuicFifd.ossl_quic_fifd_set_qlog_cb_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "fifd" = some (344, (.typedef "QUIC_FIFD" (.structTy "quic_fifd_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_set_qlog_cb" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_qlog_cb (ossl_quic_tx_packetiser_set_qlog_cb_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `txp_pkt_is_ack_only`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_txpim_pkt_get_num_chunks`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def txp_pkt_is_ack_only_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_pkt_is_ack_only.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_pkt_is_ack_only.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × Val × BitVec 8 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 121) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_pkt_is_ack_only.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 121) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)

theorem txp_pkt_is_ack_only_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "txp_pkt_is_ack_only" ++ prog.globalEnv).lookup "ossl_quic_txpim_pkt_get_num_chunks" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_txpim_pkt_get_num_chunks" = none)
    (hcp0 : prog.fnProtos "ossl_quic_txpim_pkt_get_num_chunks" = some ((OpenSSL.Proof.Inferred.SslQuicQuicTxpim.ossl_quic_txpim_pkt_get_num_chunks_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicTxpim.ossl_quic_txpim_pkt_get_num_chunks_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicTxpim.ossl_quic_txpim_pkt_get_num_chunks_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_txpim_pkt_get_num_chunks" (OpenSSL.Proof.Inferred.SslQuicQuicTxpim.ossl_quic_txpim_pkt_get_num_chunks_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "had_ack_frame" = some (121, (.bitField (.int .u32) 1 4)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "ackm_pkt" = some (0, (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_ackm_tx_pkt_st") "is_inflight" = some (32, (.bitField (.int .u32) 1 2)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_ackm_tx_pkt_st") "is_ack_eliciting" = some (32, (.bitField (.int .u32) 1 3)))
    (hfl4 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "had_handshake_done_frame" = some (121, (.bitField (.int .u32) 1 0)))
    (hfl5 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "had_max_data_frame" = some (121, (.bitField (.int .u32) 1 1)))
    (hfl6 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "had_max_streams_bidi_frame" = some (121, (.bitField (.int .u32) 1 2)))
    (hfl7 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "had_max_streams_uni_frame" = some (121, (.bitField (.int .u32) 1 3)))
    (hfl8 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "had_conn_close" = some (121, (.bitField (.int .u32) 1 5)))
    (hfl9 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "retx_head" = some (104, (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))))) :
    PCMBodyValid prog cfg ext n "txp_pkt_is_ack_only" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_pkt_is_ack_only (txp_pkt_is_ack_only_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v0, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicTxp
