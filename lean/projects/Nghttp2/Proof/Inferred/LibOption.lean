import Nghttp2.Code.lib.«nghttp2_option.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_option.c`: bodies proved under an inferred footprint

`nghttp2_option_set_glitch_rate_limit`, `nghttp2_option_set_max_continuations`,
`nghttp2_option_set_max_deflate_dynamic_table_size`, `nghttp2_option_set_max_outbound_ack`,
`nghttp2_option_set_max_outbound_queue_size`, `nghttp2_option_set_max_reserved_remote_streams`,
`nghttp2_option_set_max_send_header_block_length`, `nghttp2_option_set_max_settings`,
`nghttp2_option_set_no_auto_ping_ack`, `nghttp2_option_set_no_auto_window_update`,
`nghttp2_option_set_no_closed_streams`, `nghttp2_option_set_no_http_messaging`,
`nghttp2_option_set_no_recv_client_magic`,
`nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation`,
`nghttp2_option_set_peer_max_concurrent_streams`,
`nghttp2_option_set_server_fallback_rfc7540_priorities`,
`nghttp2_option_set_stream_reset_rate_limit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibOption

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_option_set_glitch_rate_limit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_glitch_rate_limit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_glitch_rate_limit.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_glitch_rate_limit.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_glitch_rate_limit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_glitch_rate_limit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "glitch_burst" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_option") "glitch_rate" = some (24, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_glitch_rate_limit" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_glitch_rate_limit (nghttp2_option_set_glitch_rate_limit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_option_set_max_continuations`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_continuations_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_continuations.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_continuations.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_continuations.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_continuations_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_continuations" = some (64, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_continuations" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_continuations (nghttp2_option_set_max_continuations_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_max_deflate_dynamic_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_deflate_dynamic_table_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_deflate_dynamic_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_deflate_dynamic_table_size.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_deflate_dynamic_table_size.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_deflate_dynamic_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_deflate_dynamic_table_size" = some (40, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_deflate_dynamic_table_size" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_deflate_dynamic_table_size (nghttp2_option_set_max_deflate_dynamic_table_size_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_max_outbound_ack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_outbound_ack_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_ack.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_ack.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_ack.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_outbound_ack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_outbound_ack" = some (48, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_outbound_ack" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_ack (nghttp2_option_set_max_outbound_ack_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_max_outbound_queue_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_outbound_queue_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_queue_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_queue_size.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_queue_size.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_outbound_queue_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_outbound_queue_size" = some (72, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_outbound_queue_size" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_outbound_queue_size (nghttp2_option_set_max_outbound_queue_size_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_max_reserved_remote_streams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_reserved_remote_streams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_reserved_remote_streams.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_reserved_remote_streams.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_reserved_remote_streams.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_reserved_remote_streams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_reserved_remote_streams" = some (88, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_reserved_remote_streams" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_reserved_remote_streams (nghttp2_option_set_max_reserved_remote_streams_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_max_send_header_block_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_send_header_block_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_send_header_block_length.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_send_header_block_length.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_send_header_block_length.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_send_header_block_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_send_header_block_length" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_send_header_block_length" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_send_header_block_length (nghttp2_option_set_max_send_header_block_length_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_max_settings`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_max_settings_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_settings.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_settings.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_settings.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_max_settings_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "max_settings" = some (56, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_max_settings" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_max_settings (nghttp2_option_set_max_settings_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_no_auto_ping_ack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_no_auto_ping_ack_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_ping_ack.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_ping_ack.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 108 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 108) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_ping_ack.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 108) (.int .i32)

theorem nghttp2_option_set_no_auto_ping_ack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "no_auto_ping_ack" = some (108, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_no_auto_ping_ack" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_ping_ack (nghttp2_option_set_no_auto_ping_ack_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_no_auto_window_update`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_no_auto_window_update_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_window_update.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_window_update.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_window_update.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.int .i32)

theorem nghttp2_option_set_no_auto_window_update_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "no_auto_window_update" = some (96, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_no_auto_window_update" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_auto_window_update (nghttp2_option_set_no_auto_window_update_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_no_closed_streams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_no_closed_streams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_closed_streams.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_closed_streams.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_closed_streams.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.int .i32)

theorem nghttp2_option_set_no_closed_streams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "no_closed_streams" = some (112, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_no_closed_streams" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_closed_streams (nghttp2_option_set_no_closed_streams_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_no_http_messaging`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_no_http_messaging_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_http_messaging.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_http_messaging.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_http_messaging.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.int .i32)

theorem nghttp2_option_set_no_http_messaging_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "no_http_messaging" = some (104, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_no_http_messaging" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_http_messaging (nghttp2_option_set_no_http_messaging_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_no_recv_client_magic`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_no_recv_client_magic_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_recv_client_magic.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_recv_client_magic.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 100 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 100) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_recv_client_magic.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 100) (.int .i32)

theorem nghttp2_option_set_no_recv_client_magic_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "no_recv_client_magic" = some (100, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_no_recv_client_magic" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_recv_client_magic (nghttp2_option_set_no_recv_client_magic_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .i32)

theorem nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "no_rfc9113_leading_and_trailing_ws_validation" = some (120, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation (nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_peer_max_concurrent_streams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_peer_max_concurrent_streams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_peer_max_concurrent_streams.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_peer_max_concurrent_streams.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 84 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 84) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_peer_max_concurrent_streams.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 84) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_peer_max_concurrent_streams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "peer_max_concurrent_streams" = some (84, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_peer_max_concurrent_streams" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_peer_max_concurrent_streams (nghttp2_option_set_peer_max_concurrent_streams_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_server_fallback_rfc7540_priorities`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_server_fallback_rfc7540_priorities_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_server_fallback_rfc7540_priorities.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_server_fallback_rfc7540_priorities.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 116 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 116) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_server_fallback_rfc7540_priorities.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 116) (.int .i32)

theorem nghttp2_option_set_server_fallback_rfc7540_priorities_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "server_fallback_rfc7540_priorities" = some (116, (.int .i32))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_server_fallback_rfc7540_priorities" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_server_fallback_rfc7540_priorities (nghttp2_option_set_server_fallback_rfc7540_priorities_inferred_spec prog.tags) := by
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

/-- `nghttp2_option_set_stream_reset_rate_limit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_option_set_stream_reset_rate_limit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_stream_reset_rate_limit.params.map (·.ty)
  retTy := Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_stream_reset_rate_limit.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_stream_reset_rate_limit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem nghttp2_option_set_stream_reset_rate_limit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_option") "opt_set_mask" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_option") "stream_reset_burst" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_option") "stream_reset_rate" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "nghttp2_option_set_stream_reset_rate_limit" Nghttp2.Lib.Option.optionTU_fn_nghttp2_option_set_stream_reset_rate_limit (nghttp2_option_set_stream_reset_rate_limit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred.LibOption
