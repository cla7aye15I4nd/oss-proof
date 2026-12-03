import OpenSSL.Code.ssl.quic.«quic_record_tx.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_record_tx.c`: bodies proved under an inferred footprint

`ossl_list_txe_head`, `ossl_list_txe_is_empty`, `ossl_list_txe_next`, `ossl_list_txe_num`,
`ossl_list_txe_prev`, `ossl_list_txe_tail`, `ossl_qtx_get_cur_dgram_len_bytes`,
`ossl_qtx_get_mdpl`, `ossl_qtx_get_queue_len_bytes`, `ossl_qtx_get_queue_len_datagrams`,
`ossl_qtx_get_unflushed_pkt_count`, `ossl_qtx_set_msg_callback`, `ossl_qtx_set_msg_callback_arg`,
`ossl_qtx_set_mtu`, `ossl_qtx_set_mutator`, `ossl_qtx_set_qlog_cb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicRecordTx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_txe_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_txe_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2

theorem ossl_list_txe_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_txe") "alpha" = some (0, (.ptr (.typedef "TXE" (.structTy "txe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_txe_head" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_head (ossl_list_txe_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_txe_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_txe_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_txe_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_txe") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_txe_is_empty" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_is_empty (ossl_list_txe_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_txe_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_txe_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2

theorem ossl_list_txe_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "txe_st") "ossl_list_txe" = some (0, (.anonStruct [("next", (.ptr (.typedef "TXE" (.structTy "txe_st")))), ("prev", (.ptr (.typedef "TXE" (.structTy "txe_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "TXE" (.structTy "txe_st")))), ("prev", (.ptr (.typedef "TXE" (.structTy "txe_st"))))]) "next" = some (0, (.ptr (.typedef "TXE" (.structTy "txe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_txe_next" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_next (ossl_list_txe_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_txe_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_txe_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_txe_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_txe") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_txe_num" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_num (ossl_list_txe_num_inferred_spec prog.tags) := by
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

/-- `ossl_list_txe_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_txe_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2

theorem ossl_list_txe_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "txe_st") "ossl_list_txe" = some (0, (.anonStruct [("next", (.ptr (.typedef "TXE" (.structTy "txe_st")))), ("prev", (.ptr (.typedef "TXE" (.structTy "txe_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "TXE" (.structTy "txe_st")))), ("prev", (.ptr (.typedef "TXE" (.structTy "txe_st"))))]) "prev" = some (8, (.ptr (.typedef "TXE" (.structTy "txe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_txe_prev" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_prev (ossl_list_txe_prev_inferred_spec prog.tags) := by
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

/-- `ossl_list_txe_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_txe_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) g.2.2.2

theorem ossl_list_txe_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_txe") "omega" = some (8, (.ptr (.typedef "TXE" (.structTy "txe_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_txe_tail" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_list_txe_tail (ossl_list_txe_tail_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_get_cur_dgram_len_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_get_cur_dgram_len_bytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_cur_dgram_len_bytes.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_cur_dgram_len_bytes.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 952 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 952) g.2.2.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_cur_dgram_len_bytes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 952) g.2.2.2.2.1 (.ptr (.typedef "TXE" (.structTy "txe_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem ossl_qtx_get_cur_dgram_len_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "cons" = some (952, (.ptr (.typedef "TXE" (.structTy "txe_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "txe_st") "data_len" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_get_cur_dgram_len_bytes" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_cur_dgram_len_bytes (ossl_qtx_get_cur_dgram_len_bytes_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_qtx_get_mdpl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_get_mdpl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_mdpl.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_mdpl.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 872 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 872) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_mdpl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 872) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_qtx_get_mdpl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "mdpl" = some (872, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_get_mdpl" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_mdpl (ossl_qtx_get_mdpl_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_get_queue_len_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_get_queue_len_bytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_bytes.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_bytes.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 944 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 944) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_bytes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 944) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_qtx_get_queue_len_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "pending_bytes" = some (944, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_get_queue_len_bytes" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_bytes (ossl_qtx_get_queue_len_bytes_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_get_queue_len_datagrams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_get_queue_len_datagrams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_datagrams.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_datagrams.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 936 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 936) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_datagrams.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 936) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_qtx_get_queue_len_datagrams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "pending_count" = some (936, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_get_queue_len_datagrams" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_queue_len_datagrams (ossl_qtx_get_queue_len_datagrams_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_get_unflushed_pkt_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_get_unflushed_pkt_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_unflushed_pkt_count.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_unflushed_pkt_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 960 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 960) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_unflushed_pkt_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 960) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_qtx_get_unflushed_pkt_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "cons_count" = some (960, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_get_unflushed_pkt_count" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_get_unflushed_pkt_count (ossl_qtx_get_unflushed_pkt_count_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_set_msg_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_set_msg_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 1024 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1008) (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1024) (.ptr (.typedef "SSL" (.structTy "ssl_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1008) (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1024) (.ptr (.typedef "SSL" (.structTy "ssl_st")))

theorem ossl_qtx_set_msg_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "msg_callback" = some (1008, (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "msg_callback_ssl" = some (1024, (.ptr (.typedef "SSL" (.structTy "ssl_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_set_msg_callback" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback (ossl_qtx_set_msg_callback_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_set_msg_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_set_msg_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback_arg.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 1016 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1016) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback_arg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1016) (.ptr .void)

theorem ossl_qtx_set_msg_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "msg_callback_arg" = some (1016, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_set_msg_callback_arg" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_msg_callback_arg (ossl_qtx_set_msg_callback_arg_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_set_mtu`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_set_mtu_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mtu.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mtu.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 880 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 880) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mtu.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 880) (.typedef "size_t" (.int .u64))

theorem ossl_qtx_set_mtu_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "mtu" = some (880, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_set_mtu" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mtu (ossl_qtx_set_mtu_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_set_mutator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_set_mutator_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mutator.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mutator.retTy
  ghost := BlockId × Nat × Val × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 + 1000 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 984) (.typedef "ossl_mutate_packet_cb" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))), (.ptr (.const_ (.typedef "OSSL_QTX_IOVEC" (.structTy "ossl_qtx_iovec_st")))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))), (.ptr (.ptr (.const_ (.typedef "OSSL_QTX_IOVEC" (.structTy "ossl_qtx_iovec_st"))))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 992) (.typedef "ossl_finish_mutate_cb" (.fnPtr .void [(.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1000) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mutator.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 984) (.typedef "ossl_mutate_packet_cb" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))), (.ptr (.const_ (.typedef "OSSL_QTX_IOVEC" (.structTy "ossl_qtx_iovec_st")))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))), (.ptr (.ptr (.const_ (.typedef "OSSL_QTX_IOVEC" (.structTy "ossl_qtx_iovec_st"))))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 992) (.typedef "ossl_finish_mutate_cb" (.fnPtr .void [(.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 1000) (.ptr .void)

theorem ossl_qtx_set_mutator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "mutatecb" = some (984, (.typedef "ossl_mutate_packet_cb" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))), (.ptr (.const_ (.typedef "OSSL_QTX_IOVEC" (.structTy "ossl_qtx_iovec_st")))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "QUIC_PKT_HDR" (.structTy "quic_pkt_hdr_st")))), (.ptr (.ptr (.const_ (.typedef "OSSL_QTX_IOVEC" (.structTy "ossl_qtx_iovec_st"))))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "finishmutatecb" = some (992, (.typedef "ossl_finish_mutate_cb" (.fnPtr .void [(.ptr .void)] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "mutatearg" = some (1000, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_set_mutator" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_mutator (ossl_qtx_set_mutator_inferred_spec prog.tags) := by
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

/-- `ossl_qtx_set_qlog_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qtx_set_qlog_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_qlog_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_qlog_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 864 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 856) (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 864) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_qlog_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 856) (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 864) (.ptr .void)

theorem ossl_qtx_set_qlog_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "get_qlog_cb" = some (856, (.fnPtr (.ptr (.typedef "QLOG" (.structTy "qlog_st"))) [(.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qtx_st") "get_qlog_cb_arg" = some (864, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_qtx_set_qlog_cb" OpenSSL.SslQuic.QuicRecordTx.sourceTU_fn_ossl_qtx_set_qlog_cb (ossl_qtx_set_qlog_cb_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.SslQuicQuicRecordTx
