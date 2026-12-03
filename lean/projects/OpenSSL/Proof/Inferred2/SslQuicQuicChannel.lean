import OpenSSL.Code.ssl.quic.«quic_channel.c»
import OpenSSL.Proof.Inferred.SslQuicQuicChannel
import OpenSSL.Proof.Inferred.SslQuicQuicFc
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_channel.c`: bodies that call functions

`ossl_quic_channel_is_terminating`, `ossl_quic_channel_set_active_conn_id_limit_request`,
`ossl_quic_channel_set_disable_active_migration_request`,
`ossl_quic_channel_set_max_idle_timeout_request`,
`ossl_quic_channel_set_max_stream_data_request`,
`ossl_quic_channel_set_max_udp_payload_size_request`, `txfc_bump_cwm_bidi`, `txfc_bump_cwm_uni`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicChannel

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_is_terminating`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_channel_is_closing`, `ossl_quic_channel_is_draining`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_terminating_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminating.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminating.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1640 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminating.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_terminating_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_channel_is_terminating" ++ prog.globalEnv).lookup "ossl_quic_channel_is_closing" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_channel_is_closing" = none)
    (hcp0 : prog.fnProtos "ossl_quic_channel_is_closing" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_closing_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_closing_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_closing_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_is_closing" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_closing_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ossl_quic_channel_is_terminating" ++ prog.globalEnv).lookup "ossl_quic_channel_is_draining" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_channel_is_draining" = none)
    (hcp1 : prog.fnProtos "ossl_quic_channel_is_draining" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_draining_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_draining_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_draining_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_is_draining" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_is_draining_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_terminating" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminating (ossl_quic_channel_is_terminating_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_set_active_conn_id_limit_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_channel_have_generated_transport_params`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_active_conn_id_limit_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_active_conn_id_limit_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_active_conn_id_limit_request.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1352) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_active_conn_id_limit_request.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1352) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)

theorem ossl_quic_channel_set_active_conn_id_limit_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_channel_set_active_conn_id_limit_request" ++ prog.globalEnv).lookup "ossl_quic_channel_have_generated_transport_params" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_channel_have_generated_transport_params" = none)
    (hcp0 : prog.fnProtos "ossl_quic_channel_have_generated_transport_params" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_have_generated_transport_params" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_active_conn_id_limit" = some (1352, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_active_conn_id_limit_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_active_conn_id_limit_request (ossl_quic_channel_set_active_conn_id_limit_request_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_set_disable_active_migration_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_channel_have_generated_transport_params`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_disable_active_migration_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_disable_active_migration_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_disable_active_migration_request.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1345) (.int .u8) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_disable_active_migration_request.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1345) (.int .u8) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)

theorem ossl_quic_channel_set_disable_active_migration_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_channel_set_disable_active_migration_request" ++ prog.globalEnv).lookup "ossl_quic_channel_have_generated_transport_params" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_channel_have_generated_transport_params" = none)
    (hcp0 : prog.fnProtos "ossl_quic_channel_have_generated_transport_params" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_have_generated_transport_params" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_disable_active_migration" = some (1345, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_disable_active_migration_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_disable_active_migration_request (ossl_quic_channel_set_disable_active_migration_request_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_set_max_idle_timeout_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_channel_have_generated_transport_params`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_max_idle_timeout_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_idle_timeout_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_idle_timeout_request.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1448) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_idle_timeout_request.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1448) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)

theorem ossl_quic_channel_set_max_idle_timeout_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_channel_set_max_idle_timeout_request" ++ prog.globalEnv).lookup "ossl_quic_channel_have_generated_transport_params" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_channel_have_generated_transport_params" = none)
    (hcp0 : prog.fnProtos "ossl_quic_channel_have_generated_transport_params" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_have_generated_transport_params" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_idle_timeout_local_req" = some (1448, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_max_idle_timeout_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_idle_timeout_request (ossl_quic_channel_set_max_idle_timeout_request_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_set_max_stream_data_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_channel_have_generated_transport_params`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_max_stream_data_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_stream_data_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_stream_data_request.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .i32 g.2.2.2.1, .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1296) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 1304) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 1312) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_stream_data_request.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1296) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 1304) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 1312) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem ossl_quic_channel_set_max_stream_data_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_channel_set_max_stream_data_request" ++ prog.globalEnv).lookup "ossl_quic_channel_have_generated_transport_params" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_channel_have_generated_transport_params" = none)
    (hcp0 : prog.fnProtos "ossl_quic_channel_have_generated_transport_params" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_have_generated_transport_params" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_stream_data_uni" = some (1312, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_stream_data_bidi_remote" = some (1304, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_stream_data_bidi_local" = some (1296, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_max_stream_data_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_stream_data_request (ossl_quic_channel_set_max_stream_data_request_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, q, v0⟩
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

/-- `ossl_quic_channel_set_max_udp_payload_size_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_channel_have_generated_transport_params`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_max_udp_payload_size_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_udp_payload_size_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_udp_payload_size_request.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1480) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_udp_payload_size_request.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1480) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)

theorem ossl_quic_channel_set_max_udp_payload_size_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_channel_set_max_udp_payload_size_request" ++ prog.globalEnv).lookup "ossl_quic_channel_have_generated_transport_params" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_channel_have_generated_transport_params" = none)
    (hcp0 : prog.fnProtos "ossl_quic_channel_have_generated_transport_params" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_channel_have_generated_transport_params" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_max_udp_payload_size" = some (1480, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_max_udp_payload_size_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_max_udp_payload_size_request (ossl_quic_channel_set_max_udp_payload_size_request_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `txfc_bump_cwm_bidi`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_stream_is_bidi`, `ossl_quic_stream_is_server_init`, `ossl_quic_txfc_bump_cwm`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def txfc_bump_cwm_bidi_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_bidi.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_bidi.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 8 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 256 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 144) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_bidi.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem txfc_bump_cwm_bidi_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "txfc_bump_cwm_bidi" ++ prog.globalEnv).lookup "ossl_quic_stream_is_bidi" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_stream_is_bidi" = none)
    (hcp0 : prog.fnProtos "ossl_quic_stream_is_bidi" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_is_bidi" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "txfc_bump_cwm_bidi" ++ prog.globalEnv).lookup "ossl_quic_stream_is_server_init" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_stream_is_server_init" = none)
    (hcp1 : prog.fnProtos "ossl_quic_stream_is_server_init" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_is_server_init" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "txfc_bump_cwm_bidi" ++ prog.globalEnv).lookup "ossl_quic_txfc_bump_cwm" = none)
    (hce2 : enumConst? prog.tags "ossl_quic_txfc_bump_cwm" = none)
    (hcp2 : prog.fnProtos "ossl_quic_txfc_bump_cwm" = some ((OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_txfc_bump_cwm" (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "txfc" = some (128, (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st")))) :
    PCMBodyValid prog cfg ext n "txfc_bump_cwm_bidi" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_bidi (txfc_bump_cwm_bidi_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0, v1⟩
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

/-- `txfc_bump_cwm_uni`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_stream_is_bidi`, `ossl_quic_stream_is_server_init`, `ossl_quic_txfc_bump_cwm`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def txfc_bump_cwm_uni_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_uni.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_uni.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 8 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 256 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 144) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_uni.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem txfc_bump_cwm_uni_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "txfc_bump_cwm_uni" ++ prog.globalEnv).lookup "ossl_quic_stream_is_bidi" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_stream_is_bidi" = none)
    (hcp0 : prog.fnProtos "ossl_quic_stream_is_bidi" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_is_bidi" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "txfc_bump_cwm_uni" ++ prog.globalEnv).lookup "ossl_quic_stream_is_server_init" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_stream_is_server_init" = none)
    (hcp1 : prog.fnProtos "ossl_quic_stream_is_server_init" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_is_server_init" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "txfc_bump_cwm_uni" ++ prog.globalEnv).lookup "ossl_quic_txfc_bump_cwm" = none)
    (hce2 : enumConst? prog.tags "ossl_quic_txfc_bump_cwm" = none)
    (hcp2 : prog.fnProtos "ossl_quic_txfc_bump_cwm" = some ((OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_txfc_bump_cwm" (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_txfc_bump_cwm_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "txfc" = some (128, (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st")))) :
    PCMBodyValid prog cfg ext n "txfc_bump_cwm_uni" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_txfc_bump_cwm_uni (txfc_bump_cwm_uni_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicChannel
