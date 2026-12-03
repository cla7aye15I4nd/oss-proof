import OpenSSL.Code.ssl.quic.«quic_fc.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_fc.c`: bodies proved under an inferred footprint

`on_rx_controlled_bytes`, `ossl_quic_rxfc_get_cwm`, `ossl_quic_rxfc_get_error`,
`ossl_quic_rxfc_get_final_size`, `ossl_quic_rxfc_get_parent`, `ossl_quic_rxfc_get_rwm`,
`ossl_quic_rxfc_get_swm`, `ossl_quic_rxfc_has_cwm_changed`, `ossl_quic_rxfc_set_max_window_size`,
`ossl_quic_txfc_bump_cwm`, `ossl_quic_txfc_get_credit_local`, `ossl_quic_txfc_get_cwm`,
`ossl_quic_txfc_get_parent`, `ossl_quic_txfc_get_swm`, `ossl_quic_txfc_has_become_blocked`,
`ossl_quic_txfc_init`, `safe_abs_uint64_t`, `safe_div_uint64_t`, `safe_mod_uint64_t`,
`safe_neg_uint64_t`, `safe_sub_uint64_t`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicFc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `on_rx_controlled_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def on_rx_controlled_bytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_on_rx_controlled_bytes.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_on_rx_controlled_bytes.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_on_rx_controlled_bytes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u8)

theorem on_rx_controlled_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "cwm" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "swm" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "error_code" = some (88, (.int .u8))) :
    PCMBodyValid prog cfg ext n "on_rx_controlled_bytes" OpenSSL.SslQuic.QuicFc.sourceTU_fn_on_rx_controlled_bytes (on_rx_controlled_bytes_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_rxfc_get_cwm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_cwm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_cwm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_cwm.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_cwm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_rxfc_get_cwm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "cwm" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_cwm" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_cwm (ossl_quic_rxfc_get_cwm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rxfc_get_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_error.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_error.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.1 (g.2.1 + 88) (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.2.1 (g.2.2.2.2.1 + 88) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u8) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 88) (.int .u8)

theorem ossl_quic_rxfc_get_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "error_code" = some (88, (.int .u8)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "parent" = some (80, (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_error" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_error (ossl_quic_rxfc_get_error_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_rxfc_get_final_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_final_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_final_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_final_size.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 90 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 90) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_final_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 90) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_rxfc_get_final_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "is_fin" = some (90, (.int .u8)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "hwm" = some (32, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_final_size" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_final_size (ossl_quic_rxfc_get_final_size_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rxfc_get_parent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_parent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_parent.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_parent.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_parent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))) g.2.2.2

theorem ossl_quic_rxfc_get_parent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "parent" = some (80, (.ptr (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_parent" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_parent (ossl_quic_rxfc_get_parent_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rxfc_get_rwm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_rwm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_rwm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_rwm.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_rwm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_rxfc_get_rwm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "rwm" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_rwm" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_rwm (ossl_quic_rxfc_get_rwm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rxfc_get_swm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_swm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_swm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_swm.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_swm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_rxfc_get_swm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "swm" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_swm" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_swm (ossl_quic_rxfc_get_swm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rxfc_has_cwm_changed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_has_cwm_changed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_has_cwm_changed.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_has_cwm_changed.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 89 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 89) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_has_cwm_changed.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 89) (.int .u8)

theorem ossl_quic_rxfc_has_cwm_changed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "has_cwm_changed" = some (89, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_has_cwm_changed" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_has_cwm_changed (ossl_quic_rxfc_has_cwm_changed_inferred_spec prog.tags) := by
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

/-- `ossl_quic_rxfc_set_max_window_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_set_max_window_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_set_max_window_size.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_set_max_window_size.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_set_max_window_size.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_rxfc_set_max_window_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_rxfc_st") "max_window_size" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_set_max_window_size" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_set_max_window_size (ossl_quic_rxfc_set_max_window_size_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_bump_cwm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_bump_cwm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_bump_cwm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_bump_cwm.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_bump_cwm.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_txfc_bump_cwm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "cwm" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_bump_cwm" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_bump_cwm (ossl_quic_txfc_bump_cwm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_get_credit_local`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_get_credit_local_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_credit_local.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_credit_local.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_credit_local.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem ossl_quic_txfc_get_credit_local_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "cwm" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "swm" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_get_credit_local" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_credit_local (ossl_quic_txfc_get_credit_local_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_get_cwm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_get_cwm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_cwm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_cwm.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_cwm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_txfc_get_cwm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "cwm" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_get_cwm" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_cwm (ossl_quic_txfc_get_cwm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_get_parent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_get_parent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_parent.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_parent.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_parent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))) g.2.2.2

theorem ossl_quic_txfc_get_parent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "parent" = some (0, (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_get_parent" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_parent (ossl_quic_txfc_get_parent_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_get_swm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_get_swm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_swm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_swm.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_swm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_txfc_get_swm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "swm" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_get_swm" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_get_swm (ossl_quic_txfc_get_swm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_has_become_blocked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_has_become_blocked_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_has_become_blocked.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_has_become_blocked.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.int .i8) (.int .i8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_has_become_blocked.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .i8)

theorem ossl_quic_txfc_has_become_blocked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "has_become_blocked" = some (24, (.int .i8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_has_become_blocked" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_has_become_blocked (ossl_quic_txfc_has_become_blocked_inferred_spec prog.tags) := by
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

/-- `ossl_quic_txfc_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_txfc_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_init.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .i8) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .i8) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st"))) g.2.2.2.2.2

theorem ossl_quic_txfc_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "parent" = some (0, (.ptr (.typedef "QUIC_TXFC" (.structTy "quic_txfc_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "swm" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "cwm" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_txfc_st") "has_become_blocked" = some (24, (.int .i8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_txfc_init" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_txfc_init (ossl_quic_txfc_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `safe_abs_uint64_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def safe_abs_uint64_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_abs_uint64_t.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_abs_uint64_t.retTy
  ghost := BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_abs_uint64_t.retTy rv⌝

theorem safe_abs_uint64_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_abs_uint64_t" OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_abs_uint64_t (safe_abs_uint64_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_div_uint64_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_div_uint64_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_div_uint64_t.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_div_uint64_t.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_div_uint64_t.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_div_uint64_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_div_uint64_t" OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_div_uint64_t (safe_div_uint64_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_mod_uint64_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_mod_uint64_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_mod_uint64_t.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_mod_uint64_t.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_mod_uint64_t.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_mod_uint64_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_mod_uint64_t" OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_mod_uint64_t (safe_mod_uint64_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_neg_uint64_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_neg_uint64_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_neg_uint64_t.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_neg_uint64_t.retTy
  ghost := BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.1 (g.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_neg_uint64_t.retTy rv⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 0) (.int .i32)

theorem safe_neg_uint64_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_neg_uint64_t" OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_neg_uint64_t (safe_neg_uint64_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_sub_uint64_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_sub_uint64_t_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_sub_uint64_t.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_sub_uint64_t.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_sub_uint64_t.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_sub_uint64_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_sub_uint64_t" OpenSSL.SslQuic.QuicFc.sourceTU_fn_safe_sub_uint64_t (safe_sub_uint64_t_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicFc
