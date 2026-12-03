import OpenSSL.Code.ssl.quic.«quic_reactor_wait_ctx.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_reactor_wait_ctx.c`: bodies proved under an inferred footprint

`ossl_list_quic_reactor_wait_slot_head`, `ossl_list_quic_reactor_wait_slot_is_empty`,
`ossl_list_quic_reactor_wait_slot_next`, `ossl_list_quic_reactor_wait_slot_num`,
`ossl_list_quic_reactor_wait_slot_prev`, `ossl_list_quic_reactor_wait_slot_tail`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicReactorWaitCtx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_quic_reactor_wait_slot_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_quic_reactor_wait_slot_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2

theorem ossl_list_quic_reactor_wait_slot_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_quic_reactor_wait_slot") "alpha" = some (0, (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_quic_reactor_wait_slot_head" OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_head (ossl_list_quic_reactor_wait_slot_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_quic_reactor_wait_slot_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_quic_reactor_wait_slot_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_quic_reactor_wait_slot_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_quic_reactor_wait_slot") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_quic_reactor_wait_slot_is_empty" OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_is_empty (ossl_list_quic_reactor_wait_slot_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_quic_reactor_wait_slot_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_quic_reactor_wait_slot_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2

theorem ossl_list_quic_reactor_wait_slot_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_wait_slot_st") "ossl_list_quic_reactor_wait_slot" = some (0, (.anonStruct [("next", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st")))), ("prev", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st")))), ("prev", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))]) "next" = some (0, (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_quic_reactor_wait_slot_next" OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_next (ossl_list_quic_reactor_wait_slot_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_quic_reactor_wait_slot_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_quic_reactor_wait_slot_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_quic_reactor_wait_slot_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_quic_reactor_wait_slot") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_quic_reactor_wait_slot_num" OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_num (ossl_list_quic_reactor_wait_slot_num_inferred_spec prog.tags) := by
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

/-- `ossl_list_quic_reactor_wait_slot_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_quic_reactor_wait_slot_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2

theorem ossl_list_quic_reactor_wait_slot_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_reactor_wait_slot_st") "ossl_list_quic_reactor_wait_slot" = some (0, (.anonStruct [("next", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st")))), ("prev", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st")))), ("prev", (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))]) "prev" = some (8, (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_quic_reactor_wait_slot_prev" OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_prev (ossl_list_quic_reactor_wait_slot_prev_inferred_spec prog.tags) := by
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

/-- `ossl_list_quic_reactor_wait_slot_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_quic_reactor_wait_slot_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))) g.2.2.2

theorem ossl_list_quic_reactor_wait_slot_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_quic_reactor_wait_slot") "omega" = some (8, (.ptr (.typedef "QUIC_REACTOR_WAIT_SLOT" (.structTy "quic_reactor_wait_slot_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_quic_reactor_wait_slot_tail" OpenSSL.SslQuic.QuicReactorWaitCtx.sourceTU_fn_ossl_list_quic_reactor_wait_slot_tail (ossl_list_quic_reactor_wait_slot_tail_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicReactorWaitCtx
