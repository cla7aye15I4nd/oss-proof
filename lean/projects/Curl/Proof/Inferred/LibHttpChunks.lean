import Curl.Code.lib.«http_chunks.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/http_chunks.c`: bodies proved under an inferred footprint

`Curl_chunked_strerror`, `Curl_httpchunk_is_done`, `cr_chunked_total_length`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibHttpChunks

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_chunked_strerror`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_chunked_strerror_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_Curl_chunked_strerror.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_Curl_chunked_strerror.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_Curl_chunked_strerror.retTy rv⌝

theorem Curl_chunked_strerror_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "Curl_chunked_strerror" Curl.Lib.HttpChunks.sourceTU_fn_Curl_chunked_strerror (Curl_chunked_strerror_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_httpchunk_is_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_httpchunk_is_done_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_is_done.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_is_done.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "ChunkyState" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_is_done.retTy rv⌝

theorem Curl_httpchunk_is_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_chunker") "state" = some (8, (.typedef "ChunkyState" (.int .u32))))
    (hen0 : enumConst? prog.tags "CHUNK_DONE" = some 8)
    (hgl0 : (prog.fnStatics "Curl_httpchunk_is_done" ++ prog.globalEnv).lookup "CHUNK_DONE" = none) :
    PCMBodyValid prog cfg ext n "Curl_httpchunk_is_done" Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_is_done (Curl_httpchunk_is_done_inferred_spec prog.tags) := by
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

/-- `cr_chunked_total_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_chunked_total_length_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_total_length.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_total_length.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_total_length.retTy rv⌝

theorem cr_chunked_total_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "cr_chunked_total_length" Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_total_length (cr_chunked_total_length_inferred_spec prog.tags) := by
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

end Curl.Proof.Inferred.LibHttpChunks
