import Curl.Code.lib.«bufq.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/bufq.c`: bodies proved under an inferred footprint

`chunk_is_empty`, `chunk_is_full`, `chunk_len`, `chunk_reset`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibBufq

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chunk_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chunk_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_chunk_is_empty.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_chunk_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_chunk_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem chunk_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "buf_chunk") "r_offset" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "buf_chunk") "w_offset" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "chunk_is_empty" Curl.Lib.Bufq.sourceTU_fn_chunk_is_empty (chunk_is_empty_inferred_spec prog.tags) := by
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

/-- `chunk_is_full`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chunk_is_full_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_chunk_is_full.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_chunk_is_full.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_chunk_is_full.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem chunk_is_full_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "buf_chunk") "w_offset" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "buf_chunk") "dlen" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "chunk_is_full" Curl.Lib.Bufq.sourceTU_fn_chunk_is_full (chunk_is_full_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chunk_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chunk_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_chunk_len.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_chunk_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_chunk_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem chunk_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "buf_chunk") "w_offset" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "buf_chunk") "r_offset" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "chunk_len" Curl.Lib.Bufq.sourceTU_fn_chunk_len (chunk_len_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chunk_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chunk_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Bufq.sourceTU_fn_chunk_reset.params.map (·.ty)
  retTy := Curl.Lib.Bufq.sourceTU_fn_chunk_reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.structTy "buf_chunk")) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Bufq.sourceTU_fn_chunk_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.structTy "buf_chunk")) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "size_t" (.int .u64))

theorem chunk_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "buf_chunk") "next" = some (0, (.ptr (.structTy "buf_chunk"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "buf_chunk") "r_offset" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "buf_chunk") "w_offset" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "chunk_reset" Curl.Lib.Bufq.sourceTU_fn_chunk_reset (chunk_reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibBufq
