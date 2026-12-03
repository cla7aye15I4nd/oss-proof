import OpenSSL.Code.ssl.quic.«quic_record_rx.c»
import OpenSSL.Proof.Inferred.SslD1Lib
import OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers
import OpenSSL.Proof.Inferred.SslQuicQuicChannel
import OpenSSL.Proof.Inferred.SslQuicQuicRecordRx
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_record_rx.c`: bodies that call functions

`ossl_qrx_processed_read_pending`, `ossl_qrx_unprocessed_read_pending`,
`ossl_quic_pkt_type_can_share_dgram`, `rxe_determine_pn_space`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicRecordRx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_qrx_processed_read_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_list_rxe_is_empty`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_processed_read_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_processed_read_pending.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_processed_read_pending.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_processed_read_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_qrx_processed_read_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_qrx_processed_read_pending" ++ prog.globalEnv).lookup "ossl_list_rxe_is_empty" = none)
    (hce0 : enumConst? prog.tags "ossl_list_rxe_is_empty" = none)
    (hcp0 : prog.fnProtos "ossl_list_rxe_is_empty" = some ((OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.ossl_list_rxe_is_empty_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.ossl_list_rxe_is_empty_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.ossl_list_rxe_is_empty_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_list_rxe_is_empty" (OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.ossl_list_rxe_is_empty_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "rx_pending" = some (120, (.typedef "RXE_LIST" (.typedef "OSSL_LIST_rxe" (.structTy "ossl_list_st_rxe"))))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_processed_read_pending" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_processed_read_pending (ossl_qrx_processed_read_pending_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ossl_qrx_unprocessed_read_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_list_urxe_is_empty`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qrx_unprocessed_read_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_unprocessed_read_pending.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_unprocessed_read_pending.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_unprocessed_read_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ossl_qrx_unprocessed_read_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_qrx_unprocessed_read_pending" ++ prog.globalEnv).lookup "ossl_list_urxe_is_empty" = none)
    (hce0 : enumConst? prog.tags "ossl_list_urxe_is_empty" = none)
    (hcp0 : prog.fnProtos "ossl_list_urxe_is_empty" = some ((OpenSSL.Proof.Inferred.SslD1Lib.ossl_list_urxe_is_empty_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslD1Lib.ossl_list_urxe_is_empty_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslD1Lib.ossl_list_urxe_is_empty_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_list_urxe_is_empty" (OpenSSL.Proof.Inferred.SslD1Lib.ossl_list_urxe_is_empty_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "urx_pending" = some (48, (.typedef "QUIC_URXE_LIST" (.typedef "DGRAM_URXE_LIST" (.typedef "OSSL_LIST_urxe" (.structTy "ossl_list_st_urxe"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qrx_st") "urx_deferred" = some (72, (.typedef "QUIC_URXE_LIST" (.typedef "DGRAM_URXE_LIST" (.typedef "OSSL_LIST_urxe" (.structTy "ossl_list_st_urxe")))))) :
    PCMBodyValid prog cfg ext n "ossl_qrx_unprocessed_read_pending" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_qrx_unprocessed_read_pending (ossl_qrx_unprocessed_read_pending_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pkt_type_can_share_dgram`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_pkt_type_is_encrypted`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pkt_type_can_share_dgram_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_quic_pkt_type_can_share_dgram.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_quic_pkt_type_can_share_dgram.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_quic_pkt_type_can_share_dgram.retTy rv⌝

theorem ossl_quic_pkt_type_can_share_dgram_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_pkt_type_can_share_dgram" ++ prog.globalEnv).lookup "ossl_quic_pkt_type_is_encrypted" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_pkt_type_is_encrypted" = none)
    (hcp0 : prog.fnProtos "ossl_quic_pkt_type_is_encrypted" = some ((OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers.ossl_quic_pkt_type_is_encrypted_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers.ossl_quic_pkt_type_is_encrypted_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers.ossl_quic_pkt_type_is_encrypted_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_pkt_type_is_encrypted" (OpenSSL.Proof.Inferred.SslQuicQlogEventHelpers.ossl_quic_pkt_type_is_encrypted_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_quic_pkt_type_can_share_dgram" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_ossl_quic_pkt_type_can_share_dgram (ossl_quic_pkt_type_can_share_dgram_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rxe_determine_pn_space`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `qrx_determine_enc_level`, `ossl_quic_enc_level_to_pn_space`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rxe_determine_pn_space_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_rxe_determine_pn_space.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_rxe_determine_pn_space.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_rxe_determine_pn_space.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem rxe_determine_pn_space_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "rxe_determine_pn_space" ++ prog.globalEnv).lookup "qrx_determine_enc_level" = none)
    (hce0 : enumConst? prog.tags "qrx_determine_enc_level" = none)
    (hcp0 : prog.fnProtos "qrx_determine_enc_level" = some ((OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.qrx_determine_enc_level_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.qrx_determine_enc_level_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.qrx_determine_enc_level_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "qrx_determine_enc_level" (OpenSSL.Proof.Inferred.SslQuicQuicRecordRx.qrx_determine_enc_level_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "rxe_determine_pn_space" ++ prog.globalEnv).lookup "ossl_quic_enc_level_to_pn_space" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_enc_level_to_pn_space" = none)
    (hcp1 : prog.fnProtos "ossl_quic_enc_level_to_pn_space" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_enc_level_to_pn_space_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_enc_level_to_pn_space_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_enc_level_to_pn_space_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_enc_level_to_pn_space" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_enc_level_to_pn_space_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "rxe_st") "hdr" = some (112, (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))) :
    PCMBodyValid prog cfg ext n "rxe_determine_pn_space" OpenSSL.SslQuic.QuicRecordRx.sourceTU_fn_rxe_determine_pn_space (rxe_determine_pn_space_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicRecordRx
