import OpenSSL.Code.crypto.«trace.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/trace.c`: bodies proved under an inferred footprint

`OSSL_trace_begin`, `OSSL_trace_enabled`, `OSSL_trace_end`, `OSSL_trace_set_callback`,
`OSSL_trace_set_channel`, `OSSL_trace_set_prefix`, `OSSL_trace_set_suffix`, `ossl_trace_cleanup`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoTrace

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_trace_begin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_begin_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_begin.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_begin.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_begin.retTy rv⌝

theorem OSSL_trace_begin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_begin" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_begin (OSSL_trace_begin_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_trace_enabled`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_enabled_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_enabled.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_enabled.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_enabled.retTy rv⌝

theorem OSSL_trace_enabled_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_enabled" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_enabled (OSSL_trace_enabled_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_trace_end`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_end_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_end.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_end.retTy
  ghost := BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_end.retTy rv⌝

theorem OSSL_trace_end_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_end" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_end (OSSL_trace_end_inferred_spec prog.tags) := by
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

/-- `OSSL_trace_set_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_set_callback_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_callback.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_callback.retTy
  ghost := BitVec 32 × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_callback.retTy rv⌝

theorem OSSL_trace_set_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_set_callback" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_callback (OSSL_trace_set_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2⟩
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

/-- `OSSL_trace_set_channel`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_set_channel_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_channel.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_channel.retTy
  ghost := BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_channel.retTy rv⌝

theorem OSSL_trace_set_channel_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_set_channel" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_channel (OSSL_trace_set_channel_inferred_spec prog.tags) := by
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

/-- `OSSL_trace_set_prefix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_set_prefix_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_prefix.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_prefix.retTy
  ghost := BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_prefix.retTy rv⌝

theorem OSSL_trace_set_prefix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_set_prefix" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_prefix (OSSL_trace_set_prefix_inferred_spec prog.tags) := by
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

/-- `OSSL_trace_set_suffix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_trace_set_suffix_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_suffix.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_suffix.retTy
  ghost := BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_suffix.retTy rv⌝

theorem OSSL_trace_set_suffix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OSSL_trace_set_suffix" OpenSSL.Crypto.Trace.sourceTU_fn_OSSL_trace_set_suffix (OSSL_trace_set_suffix_inferred_spec prog.tags) := by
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

/-- `ossl_trace_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_trace_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Trace.sourceTU_fn_ossl_trace_cleanup.params.map (·.ty)
  retTy := OpenSSL.Crypto.Trace.sourceTU_fn_ossl_trace_cleanup.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Trace.sourceTU_fn_ossl_trace_cleanup.retTy rv⌝

theorem ossl_trace_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_trace_cleanup" OpenSSL.Crypto.Trace.sourceTU_fn_ossl_trace_cleanup (ossl_trace_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoTrace
