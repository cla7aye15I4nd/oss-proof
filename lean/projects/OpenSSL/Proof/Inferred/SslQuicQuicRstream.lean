import OpenSSL.Code.ssl.quic.«quic_rstream.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_rstream.c`: bodies proved under an inferred footprint

`ossl_quic_rstream_get_chunk_count`, `ossl_quic_rstream_get_range_count`,
`ossl_quic_rstream_set_cleanse`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicRstream

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_rstream_get_chunk_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rstream_get_chunk_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_chunk_count.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_chunk_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_chunk_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_rstream_get_chunk_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rstream_st") "fs" = some (0, (.typedef "SFRAME_SET" (.structTy "sframe_set_t"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sframe_set_t") "stream_chunks" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rstream_get_chunk_count" OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_chunk_count (ossl_quic_rstream_get_chunk_count_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rstream_get_range_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rstream_get_range_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_range_count.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_range_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_range_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_rstream_get_range_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rstream_st") "fs" = some (0, (.typedef "SFRAME_SET" (.structTy "sframe_set_t"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sframe_set_t") "stream_ranges" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rstream_get_range_count" OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_get_range_count (ossl_quic_rstream_get_range_count_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rstream_set_cleanse`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rstream_set_cleanse_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_set_cleanse.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_set_cleanse.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 68 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 68) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_set_cleanse.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 68) (.int .i32)

theorem ossl_quic_rstream_set_cleanse_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rstream_st") "fs" = some (0, (.typedef "SFRAME_SET" (.structTy "sframe_set_t"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sframe_set_t") "cleanse" = some (68, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rstream_set_cleanse" OpenSSL.SslQuic.QuicRstream.sourceTU_fn_ossl_quic_rstream_set_cleanse (ossl_quic_rstream_set_cleanse_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicRstream
