import OpenSSL.Code.ssl.quic.«quic_stream_map.c»
import OpenSSL.Proof.Inferred.CryptoLhashLhash
import OpenSSL.Proof.Inferred.SslQuicQuicChannel
import OpenSSL.Proof.Inferred.SslQuicQuicImpl
import OpenSSL.Proof.Inferred.SslQuicQuicStreamMap
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_stream_map.c`: bodies that call functions

`lh_QUIC_STREAM_error`, `lh_QUIC_STREAM_get_down_load`, `lh_QUIC_STREAM_num_items`,
`lh_QUIC_STREAM_set_down_load`, `ossl_quic_stream_map_get_total_accept_queue_len`,
`qsm_get_max_streams_rxfc`, `qsm_ready_for_gc`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicStreamMap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `lh_QUIC_STREAM_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_error`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_STREAM_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_error.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_error.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem lh_QUIC_STREAM_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_STREAM_error" ++ prog.globalEnv).lookup "OPENSSL_LH_error" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_error" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_error" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_error" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_STREAM_error" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_error (lh_QUIC_STREAM_error_inferred_spec prog.tags) := by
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

/-- `lh_QUIC_STREAM_get_down_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_get_down_load`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_STREAM_get_down_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_get_down_load.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_get_down_load.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_get_down_load.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem lh_QUIC_STREAM_get_down_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_STREAM_get_down_load" ++ prog.globalEnv).lookup "OPENSSL_LH_get_down_load" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_get_down_load" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_get_down_load" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_get_down_load" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_STREAM_get_down_load" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_get_down_load (lh_QUIC_STREAM_get_down_load_inferred_spec prog.tags) := by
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

/-- `lh_QUIC_STREAM_num_items`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_num_items`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_STREAM_num_items_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_num_items.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_num_items.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_num_items.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem lh_QUIC_STREAM_num_items_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_STREAM_num_items" ++ prog.globalEnv).lookup "OPENSSL_LH_num_items" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_num_items" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_num_items" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_num_items" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_STREAM_num_items" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_num_items (lh_QUIC_STREAM_num_items_inferred_spec prog.tags) := by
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

/-- `lh_QUIC_STREAM_set_down_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_set_down_load`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_STREAM_set_down_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_set_down_load.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_set_down_load.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_set_down_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u64)

theorem lh_QUIC_STREAM_set_down_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_STREAM_set_down_load" ++ prog.globalEnv).lookup "OPENSSL_LH_set_down_load" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_set_down_load" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_set_down_load" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_set_down_load" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_STREAM_set_down_load" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_lh_QUIC_STREAM_set_down_load (lh_QUIC_STREAM_set_down_load_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ossl_quic_stream_map_get_total_accept_queue_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_stream_map_get_accept_queue_len`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_map_get_total_accept_queue_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_total_accept_queue_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_total_accept_queue_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_total_accept_queue_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ossl_quic_stream_map_get_total_accept_queue_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_stream_map_get_total_accept_queue_len" ++ prog.globalEnv).lookup "ossl_quic_stream_map_get_accept_queue_len" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_stream_map_get_accept_queue_len" = none)
    (hcp0 : prog.fnProtos "ossl_quic_stream_map_get_accept_queue_len" = some ((OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.ossl_quic_stream_map_get_accept_queue_len_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.ossl_quic_stream_map_get_accept_queue_len_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.ossl_quic_stream_map_get_accept_queue_len_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_map_get_accept_queue_len" (OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.ossl_quic_stream_map_get_accept_queue_len_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_map_get_total_accept_queue_len" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_ossl_quic_stream_map_get_total_accept_queue_len (ossl_quic_stream_map_get_total_accept_queue_len_inferred_spec prog.tags) := by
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

/-- `qsm_get_max_streams_rxfc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_stream_is_bidi`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qsm_get_max_streams_rxfc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_get_max_streams_rxfc.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_get_max_streams_rxfc.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit ∧ g.2.2.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 256) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_get_max_streams_rxfc.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 256) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)

theorem qsm_get_max_streams_rxfc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "qsm_get_max_streams_rxfc" ++ prog.globalEnv).lookup "ossl_quic_stream_is_bidi" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_stream_is_bidi" = none)
    (hcp0 : prog.fnProtos "ossl_quic_stream_is_bidi" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_is_bidi" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_bidi_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "max_streams_bidi_rxfc" = some (128, (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_stream_map_st") "max_streams_uni_rxfc" = some (136, (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))))) :
    PCMBodyValid prog cfg ext n "qsm_get_max_streams_rxfc" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_get_max_streams_rxfc (qsm_get_max_streams_rxfc_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v0⟩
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

/-- `qsm_ready_for_gc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `qsm_recv_part_is_terminal`, `ossl_quic_stream_has_recv`, `ossl_quic_stream_has_send`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qsm_ready_for_gc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_ready_for_gc.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_ready_for_gc.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 260 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 257) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 258) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 260) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_ready_for_gc.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 257) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 258) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 260) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)

theorem qsm_ready_for_gc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "qsm_ready_for_gc" ++ prog.globalEnv).lookup "qsm_recv_part_is_terminal" = none)
    (hce0 : enumConst? prog.tags "qsm_recv_part_is_terminal" = none)
    (hcp0 : prog.fnProtos "qsm_recv_part_is_terminal" = some ((OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.qsm_recv_part_is_terminal_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.qsm_recv_part_is_terminal_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.qsm_recv_part_is_terminal_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "qsm_recv_part_is_terminal" (OpenSSL.Proof.Inferred.SslQuicQuicStreamMap.qsm_recv_part_is_terminal_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "qsm_ready_for_gc" ++ prog.globalEnv).lookup "ossl_quic_stream_has_recv" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_stream_has_recv" = none)
    (hcp1 : prog.fnProtos "ossl_quic_stream_has_recv" = some ((OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_recv_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_recv_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_recv_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_has_recv" (OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_recv_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "qsm_ready_for_gc" ++ prog.globalEnv).lookup "ossl_quic_stream_has_send" = none)
    (hce2 : enumConst? prog.tags "ossl_quic_stream_has_send" = none)
    (hcp2 : prog.fnProtos "ossl_quic_stream_has_send" = some ((OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_send_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_send_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_send_inferred_spec prog.tags).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_has_send" (OpenSSL.Proof.Inferred.SslQuicQuicImpl.ossl_quic_stream_has_send_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "deleted" = some (260, (.bitField (.int .u32) 1 5)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_stream_st") "acked_stop_sending" = some (260, (.bitField (.int .u32) 1 4))) :
    PCMBodyValid prog cfg ext n "qsm_ready_for_gc" OpenSSL.SslQuic.QuicStreamMap.sourceTU_fn_qsm_ready_for_gc (qsm_ready_for_gc_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred2.SslQuicQuicStreamMap
