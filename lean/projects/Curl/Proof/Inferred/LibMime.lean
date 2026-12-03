import Curl.Code.lib.«mime.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/mime.c`: bodies proved under an inferred footprint

`cleanup_encoder_state`, `cr_mime_is_paused`, `cr_mime_needs_rewind`, `cr_mime_total_length`,
`encoder_nop_size`, `encoder_qp_size`, `mimesetstate`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibMime

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cleanup_encoder_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cleanup_encoder_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_cleanup_encoder_state.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_cleanup_encoder_state.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_cleanup_encoder_state.retTy rv⌝

theorem cleanup_encoder_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "mime_encoder_state") "pos" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "mime_encoder_state") "bufbeg" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "mime_encoder_state") "bufend" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "cleanup_encoder_state" Curl.Lib.Mime.sourceTU_fn_cleanup_encoder_state (cleanup_encoder_state_inferred_spec prog.tags) := by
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

/-- `cr_mime_is_paused`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_mime_is_paused_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_cr_mime_is_paused.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_cr_mime_is_paused.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 432 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 432) g.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_cr_mime_is_paused.retTy rv⌝

theorem cr_mime_is_paused_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "part" = some (32, (.ptr (.typedef "curl_mimepart" (.structTy "curl_mimepart")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "curl_mimepart") "lastreadstatus" = some (432, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "cr_mime_is_paused" Curl.Lib.Mime.sourceTU_fn_cr_mime_is_paused (cr_mime_is_paused_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v2⟩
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

/-- `cr_mime_needs_rewind`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_mime_needs_rewind_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_cr_mime_needs_rewind.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_cr_mime_needs_rewind.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_cr_mime_needs_rewind.retTy rv⌝

theorem cr_mime_needs_rewind_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "read_len" = some (48, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "cr_mime_needs_rewind" Curl.Lib.Mime.sourceTU_fn_cr_mime_needs_rewind (cr_mime_needs_rewind_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_mime_total_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cr_mime_total_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_cr_mime_total_length.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_cr_mime_total_length.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_cr_mime_total_length.retTy rv⌝

theorem cr_mime_total_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cr_mime_ctx") "total_len" = some (40, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "cr_mime_total_length" Curl.Lib.Mime.sourceTU_fn_cr_mime_total_length (cr_mime_total_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `encoder_nop_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def encoder_nop_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_encoder_nop_size.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_encoder_nop_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_encoder_nop_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2)

theorem encoder_nop_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_mimepart") "datasize" = some (112, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "encoder_nop_size" Curl.Lib.Mime.sourceTU_fn_encoder_nop_size (encoder_nop_size_inferred_spec prog.tags) := by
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

/-- `encoder_qp_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def encoder_qp_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_encoder_qp_size.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_encoder_qp_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_encoder_qp_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2)

theorem encoder_qp_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_mimepart") "datasize" = some (112, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "encoder_qp_size" Curl.Lib.Mime.sourceTU_fn_encoder_qp_size (encoder_qp_size_inferred_spec prog.tags) := by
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

/-- `mimesetstate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def mimesetstate_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mime.sourceTU_fn_mimesetstate.params.map (·.ty)
  retTy := Curl.Lib.Mime.sourceTU_fn_mimesetstate.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "mimestate" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "curl_off_t" (.int .i64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mime.sourceTU_fn_mimesetstate.retTy rv⌝

theorem mimesetstate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "mime_state") "state" = some (0, (.enumTy "mimestate" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "mime_state") "ptr" = some (8, (.ptr .void)))
    (hfl2 : fieldLayout? prog.tags (.structTy "mime_state") "offset" = some (16, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "mimesetstate" Curl.Lib.Mime.sourceTU_fn_mimesetstate (mimesetstate_inferred_spec prog.tags) := by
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

end Curl.Proof.Inferred.LibMime
