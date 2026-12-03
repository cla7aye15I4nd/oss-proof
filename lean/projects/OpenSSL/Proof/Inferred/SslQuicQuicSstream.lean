import OpenSSL.Code.ssl.quic.«quic_sstream.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_sstream.c`: bodies proved under an inferred footprint

`ossl_list_uint_set_next`, `ossl_quic_sstream_fin`, `ossl_quic_sstream_get_buffer_size`,
`ossl_quic_sstream_get_cur_size`, `ossl_quic_sstream_get_final_size`,
`ossl_quic_sstream_mark_acked_fin`, `ossl_quic_sstream_mark_lost_fin`,
`ossl_quic_sstream_mark_transmitted_fin`, `ossl_quic_sstream_set_cleanse`, `ring_buf_init`,
`ring_buf_used`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicSstream

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_uint_set_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_uint_set_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_list_uint_set_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_list_uint_set_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_list_uint_set_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2

theorem ossl_list_uint_set_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "uint_set_item_st") "ossl_list_uint_set" = some (0, (.anonStruct [("next", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st")))), ("prev", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st")))), ("prev", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))]) "next" = some (0, (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_uint_set_next" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_list_uint_set_next (ossl_list_uint_set_next_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_fin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_fin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_fin.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_fin.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_fin.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u8)

theorem ossl_quic_sstream_fin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "have_final_size" = some (80, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_fin" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_fin (ossl_quic_sstream_fin_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_get_buffer_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_get_buffer_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_sstream_get_buffer_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "ring_buf" = some (0, (.structTy "ring_buf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ring_buf") "alloc" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_get_buffer_size" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_size (ossl_quic_sstream_get_buffer_size_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_get_cur_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_get_cur_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_cur_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_cur_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_cur_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_sstream_get_cur_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "ring_buf" = some (0, (.structTy "ring_buf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ring_buf") "head_offset" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_get_cur_size" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_cur_size (ossl_quic_sstream_get_cur_size_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_get_final_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_get_final_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_final_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_final_size.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_final_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_sstream_get_final_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "have_final_size" = some (80, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "ring_buf" = some (0, (.structTy "ring_buf")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ring_buf") "head_offset" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_get_final_size" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_final_size (ossl_quic_sstream_get_final_size_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0⟩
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

/-- `ossl_quic_sstream_mark_acked_fin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_mark_acked_fin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_acked_fin.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_acked_fin.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_acked_fin.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u8)

theorem ossl_quic_sstream_mark_acked_fin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "have_final_size" = some (80, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "acked_final_size" = some (80, (.bitField (.int .u32) 1 2))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_mark_acked_fin" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_acked_fin (ossl_quic_sstream_mark_acked_fin_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_mark_lost_fin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_mark_lost_fin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_lost_fin.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_lost_fin.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_lost_fin.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u8)

theorem ossl_quic_sstream_mark_lost_fin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "acked_final_size" = some (80, (.bitField (.int .u32) 1 2)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "sent_final_size" = some (80, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_mark_lost_fin" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_lost_fin (ossl_quic_sstream_mark_lost_fin_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_mark_transmitted_fin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_mark_transmitted_fin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_transmitted_fin.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_transmitted_fin.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_transmitted_fin.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u8)

theorem ossl_quic_sstream_mark_transmitted_fin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "have_final_size" = some (80, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "ring_buf" = some (0, (.structTy "ring_buf")))
    (hfl2 : fieldLayout? prog.tags (.structTy "ring_buf") "head_offset" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "sent_final_size" = some (80, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_mark_transmitted_fin" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_mark_transmitted_fin (ossl_quic_sstream_mark_transmitted_fin_inferred_spec prog.tags) := by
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

/-- `ossl_quic_sstream_set_cleanse`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_set_cleanse_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_set_cleanse.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_set_cleanse.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_set_cleanse.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u8)

theorem ossl_quic_sstream_set_cleanse_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "cleanse" = some (80, (.bitField (.int .u32) 1 3))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_set_cleanse" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_set_cleanse (ossl_quic_sstream_set_cleanse_inferred_spec prog.tags) := by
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

/-- `ring_buf_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ring_buf_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_init.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ring_buf_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ring_buf") "start" = some (0, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ring_buf") "alloc" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ring_buf") "head_offset" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ring_buf") "ctail_offset" = some (24, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ring_buf_init" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_init (ring_buf_init_inferred_spec prog.tags) := by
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

/-- `ring_buf_used`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ring_buf_used_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_used.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_used.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_used.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem ring_buf_used_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ring_buf") "head_offset" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ring_buf") "ctail_offset" = some (24, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ring_buf_used" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_used (ring_buf_used_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicSstream
