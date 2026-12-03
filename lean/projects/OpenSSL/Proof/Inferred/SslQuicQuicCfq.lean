import OpenSSL.Code.ssl.quic.«quic_cfq.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_cfq.c`: bodies proved under an inferred footprint

`compare`, `list_remove`, `ossl_quic_cfq_item_get_encoded`, `ossl_quic_cfq_item_get_encoded_len`,
`ossl_quic_cfq_item_get_frame_type`, `ossl_quic_cfq_item_get_pn_space`,
`ossl_quic_cfq_item_get_state`, `ossl_quic_cfq_item_is_unreliable`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicCfq

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `compare`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def compare_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_compare.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_compare.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 76 < ptrDiffLimit ∧ g.2.2.2.1 + 76 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 76) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 76) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_compare.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 76) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 76) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)

theorem compare_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "pn_space" = some (76, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "priority" = some (72, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "compare" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_compare (compare_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, v0, v3, v1⟩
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

/-- `list_remove`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def list_remove_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_list_remove.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_list_remove.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) g.2.2.2.2.2.2.2.2.2 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 24) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_list_remove.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 24) (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st")))

theorem list_remove_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_list_st") "head" = some (0, (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "next" = some (24, (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_cfq_item_list_st") "tail" = some (8, (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "prev" = some (16, (.ptr (.typedef "QUIC_CFQ_ITEM_EX" (.structTy "quic_cfq_item_ex_st"))))) :
    PCMBodyValid prog cfg ext n "list_remove" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_list_remove (list_remove_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_cfq_item_get_encoded`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_cfq_item_get_encoded_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .u8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .u8)) g.2.2.2

theorem ossl_quic_cfq_item_get_encoded_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "encoded" = some (32, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_cfq_item_get_encoded" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded (ossl_quic_cfq_item_get_encoded_inferred_spec prog.tags) := by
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

/-- `ossl_quic_cfq_item_get_encoded_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_cfq_item_get_encoded_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_cfq_item_get_encoded_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "encoded_len" = some (64, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_cfq_item_get_encoded_len" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_encoded_len (ossl_quic_cfq_item_get_encoded_len_inferred_spec prog.tags) := by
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

/-- `ossl_quic_cfq_item_get_frame_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_cfq_item_get_frame_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_frame_type.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_frame_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_frame_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_cfq_item_get_frame_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "frame_type" = some (56, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_cfq_item_get_frame_type" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_frame_type (ossl_quic_cfq_item_get_frame_type_inferred_spec prog.tags) := by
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

/-- `ossl_quic_cfq_item_get_pn_space`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_cfq_item_get_pn_space_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_pn_space.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_pn_space.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 76 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 76) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_pn_space.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 76) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem ossl_quic_cfq_item_get_pn_space_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "pn_space" = some (76, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_cfq_item_get_pn_space" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_pn_space (ossl_quic_cfq_item_get_pn_space_inferred_spec prog.tags) := by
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

/-- `ossl_quic_cfq_item_get_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_cfq_item_get_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_state.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 84 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_state.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_quic_cfq_item_get_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "state" = some (84, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_quic_cfq_item_get_state" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_get_state (ossl_quic_cfq_item_get_state_inferred_spec prog.tags) := by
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

/-- `ossl_quic_cfq_item_is_unreliable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_cfq_item_is_unreliable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_is_unreliable.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_is_unreliable.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_is_unreliable.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem ossl_quic_cfq_item_is_unreliable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_cfq_item_ex_st") "flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_cfq_item_is_unreliable" OpenSSL.SslQuic.QuicCfq.sourceTU_fn_ossl_quic_cfq_item_is_unreliable (ossl_quic_cfq_item_is_unreliable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicCfq
