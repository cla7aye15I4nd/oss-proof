import OpenSSL.Code.ssl.quic.«quic_engine.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_engine.c`: bodies proved under an inferred footprint

`ossl_list_port_head`, `ossl_list_port_is_empty`, `ossl_list_port_next`, `ossl_list_port_num`,
`ossl_list_port_prev`, `ossl_list_port_tail`, `ossl_quic_engine_get0_libctx`,
`ossl_quic_engine_get0_mutex`, `ossl_quic_engine_get0_propq`, `ossl_quic_engine_get0_reactor`,
`ossl_quic_engine_set_inhibit_tick`, `ossl_quic_engine_set_time_cb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicEngine

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_port_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_port_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2

theorem ossl_list_port_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_port") "alpha" = some (0, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_port_head" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_head (ossl_list_port_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_port_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_port_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_port_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_port") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_port_is_empty" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_is_empty (ossl_list_port_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_port_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_port_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2

theorem ossl_list_port_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "ossl_list_port" = some (8, (.anonStruct [("next", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st")))), ("prev", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st")))), ("prev", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))]) "next" = some (0, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_port_next" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_next (ossl_list_port_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_port_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_port_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_port_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_port") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_port_num" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_num (ossl_list_port_num_inferred_spec prog.tags) := by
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

/-- `ossl_list_port_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_port_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2

theorem ossl_list_port_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "ossl_list_port" = some (8, (.anonStruct [("next", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st")))), ("prev", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st")))), ("prev", (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))]) "prev" = some (8, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_port_prev" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_prev (ossl_list_port_prev_inferred_spec prog.tags) := by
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

/-- `ossl_list_port_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_port_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2

theorem ossl_list_port_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_port") "omega" = some (8, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_port_tail" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_list_port_tail (ossl_list_port_tail_inferred_spec prog.tags) := by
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

/-- `ossl_quic_engine_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_engine_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_quic_engine_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_engine_st") "libctx" = some (0, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_engine_get0_libctx" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_libctx (ossl_quic_engine_get0_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_quic_engine_get0_mutex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_engine_get0_mutex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_mutex.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_mutex.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "CRYPTO_MUTEX" (.structTy "crypto_mutex_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_mutex.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "CRYPTO_MUTEX" (.structTy "crypto_mutex_st"))) g.2.2.2

theorem ossl_quic_engine_get0_mutex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_engine_st") "mutex" = some (16, (.ptr (.typedef "CRYPTO_MUTEX" (.structTy "crypto_mutex_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_engine_get0_mutex" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_mutex (ossl_quic_engine_get0_mutex_inferred_spec prog.tags) := by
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

/-- `ossl_quic_engine_get0_propq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_engine_get0_propq_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_propq.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_propq.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_propq.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2

theorem ossl_quic_engine_get0_propq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_engine_st") "propq" = some (8, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_engine_get0_propq" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_propq (ossl_quic_engine_get0_propq_inferred_spec prog.tags) := by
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

/-- `ossl_quic_engine_get0_reactor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_engine_get0_reactor_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_reactor.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_reactor.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_reactor.retTy rv⌝

theorem ossl_quic_engine_get0_reactor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_engine_st") "rtor" = some (40, (.typedef "QUIC_REACTOR" (.structTy "quic_reactor_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_engine_get0_reactor" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_get0_reactor (ossl_quic_engine_get0_reactor_inferred_spec prog.tags) := by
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

/-- `ossl_quic_engine_set_inhibit_tick`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_engine_set_inhibit_tick_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_inhibit_tick.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_inhibit_tick.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 168) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_inhibit_tick.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.int .u8)

theorem ossl_quic_engine_set_inhibit_tick_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_engine_st") "inhibit_tick" = some (168, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_engine_set_inhibit_tick" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_inhibit_tick (ossl_quic_engine_set_inhibit_tick_inferred_spec prog.tags) := by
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

/-- `ossl_quic_engine_set_time_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_engine_set_time_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_time_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_time_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_time_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])) [(.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr .void)

theorem ossl_quic_engine_set_time_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_engine_st") "now_cb" = some (24, (.fnPtr (.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])) [(.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_engine_st") "now_cb_arg" = some (32, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_quic_engine_set_time_cb" OpenSSL.SslQuic.QuicEngine.sourceTU_fn_ossl_quic_engine_set_time_cb (ossl_quic_engine_set_time_cb_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.SslQuicQuicEngine
