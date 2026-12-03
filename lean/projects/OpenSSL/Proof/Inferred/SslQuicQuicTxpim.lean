import OpenSSL.Code.ssl.quic.«quic_txpim.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_txpim.c`: bodies proved under an inferred footprint

`ossl_quic_txpim_get_in_use`, `ossl_quic_txpim_pkt_add_cfq_item`,
`ossl_quic_txpim_pkt_clear_chunks`, `ossl_quic_txpim_pkt_get_num_chunks`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicTxpim

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_txpim_get_in_use`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txpim_get_in_use_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_get_in_use.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_get_in_use.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_get_in_use.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_txpim_get_in_use_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txpim_st") "in_use" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txpim_get_in_use" OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_get_in_use (ossl_quic_txpim_get_in_use_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txpim_pkt_add_cfq_item`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txpim_pkt_add_cfq_item_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_add_cfq_item.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_add_cfq_item.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 104) (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))) g.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_add_cfq_item.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st")))

theorem ossl_quic_txpim_pkt_add_cfq_item_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_st") "pkt_next" = some (8, (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_st") "retx_head" = some (104, (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_cfq_item_st") "pkt_prev" = some (0, (.ptr (.typedef "QUIC_CFQ_ITEM" (.structTy "quic_cfq_item_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txpim_pkt_add_cfq_item" OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_add_cfq_item (ossl_quic_txpim_pkt_add_cfq_item_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txpim_pkt_clear_chunks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txpim_pkt_clear_chunks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_clear_chunks.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_clear_chunks.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 152 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 152) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_clear_chunks.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 152) (.typedef "size_t" (.int .u64))

theorem ossl_quic_txpim_pkt_clear_chunks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_ex_st") "num_chunks" = some (152, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txpim_pkt_clear_chunks" OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_clear_chunks (ossl_quic_txpim_pkt_clear_chunks_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txpim_pkt_get_num_chunks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txpim_pkt_get_num_chunks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_get_num_chunks.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_get_num_chunks.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_get_num_chunks.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_txpim_pkt_get_num_chunks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txpim_pkt_ex_st") "num_chunks" = some (152, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txpim_pkt_get_num_chunks" OpenSSL.SslQuic.QuicTxpim.sourceTU_fn_ossl_quic_txpim_pkt_get_num_chunks (ossl_quic_txpim_pkt_get_num_chunks_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicTxpim
