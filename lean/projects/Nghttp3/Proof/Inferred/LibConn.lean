import Nghttp3.Code.lib.«nghttp3_conn.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp3_conn.c`: bodies proved under an inferred footprint

`conn_remote_stream_uni`, `frame_fin`, `nghttp3_max_char`, `nghttp3_max_int`,
`nghttp3_max_long_int`, `nghttp3_max_long_long_int`, `nghttp3_max_short_int`,
`nghttp3_max_signed_char`, `nghttp3_max_unsigned_char`, `nghttp3_max_unsigned_int`,
`nghttp3_max_unsigned_long_long_int`, `nghttp3_max_unsigned_short_int`, `nghttp3_min_char`,
`nghttp3_min_int`, `nghttp3_min_long_int`, `nghttp3_min_long_long_int`, `nghttp3_min_short_int`,
`nghttp3_min_signed_char`, `nghttp3_min_unsigned_char`, `nghttp3_min_unsigned_int`,
`nghttp3_min_unsigned_long_long_int`, `nghttp3_min_unsigned_short_int`,
`nghttp3_qpack_huffman_estimate_decode_length`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred.LibConn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `conn_remote_stream_uni`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def conn_remote_stream_uni_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_conn_remote_stream_uni.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_conn_remote_stream_uni.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 2128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2128) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_conn_remote_stream_uni.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2128) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem conn_remote_stream_uni_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_conn") "server" = some (2128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "conn_remote_stream_uni" Nghttp3.Lib.Conn.connTU_fn_conn_remote_stream_uni (conn_remote_stream_uni_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `frame_fin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def frame_fin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_frame_fin.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_frame_fin.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_frame_fin.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem frame_fin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_stream_read_state") "left" = some (64, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "frame_fin" Nghttp3.Lib.Conn.connTU_fn_frame_fin (frame_fin_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_char_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_char.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_char.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_char.retTy rv⌝

theorem nghttp3_max_char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_char" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_char (nghttp3_max_char_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_int.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_int.retTy rv⌝

theorem nghttp3_max_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_int (nghttp3_max_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_long_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_long_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_int.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_int.retTy rv⌝

theorem nghttp3_max_long_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_long_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_int (nghttp3_max_long_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_long_long_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_long_long_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_long_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_long_int.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_long_int.retTy rv⌝

theorem nghttp3_max_long_long_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_long_long_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_long_long_int (nghttp3_max_long_long_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_short_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_short_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_short_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_short_int.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .i16 g.1, .int .i16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_short_int.retTy rv⌝

theorem nghttp3_max_short_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_short_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_short_int (nghttp3_max_short_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_signed_char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_signed_char_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_signed_char.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_signed_char.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_signed_char.retTy rv⌝

theorem nghttp3_max_signed_char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_signed_char" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_signed_char (nghttp3_max_signed_char_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_unsigned_char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_unsigned_char_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_char.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_char.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_char.retTy rv⌝

theorem nghttp3_max_unsigned_char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_unsigned_char" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_char (nghttp3_max_unsigned_char_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_unsigned_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_unsigned_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_int.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_int.retTy rv⌝

theorem nghttp3_max_unsigned_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_unsigned_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_int (nghttp3_max_unsigned_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_unsigned_long_long_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_unsigned_long_long_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_long_long_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_long_long_int.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_long_long_int.retTy rv⌝

theorem nghttp3_max_unsigned_long_long_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_unsigned_long_long_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_long_long_int (nghttp3_max_unsigned_long_long_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_max_unsigned_short_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_max_unsigned_short_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_short_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_short_int.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g.1, .int .u16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_short_int.retTy rv⌝

theorem nghttp3_max_unsigned_short_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_max_unsigned_short_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_max_unsigned_short_int (nghttp3_max_unsigned_short_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_char_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_char.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_char.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_char.retTy rv⌝

theorem nghttp3_min_char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_char" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_char (nghttp3_min_char_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_int.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_int.retTy rv⌝

theorem nghttp3_min_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_int (nghttp3_min_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_long_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_long_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_int.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_int.retTy rv⌝

theorem nghttp3_min_long_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_long_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_int (nghttp3_min_long_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_long_long_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_long_long_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_long_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_long_int.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_long_int.retTy rv⌝

theorem nghttp3_min_long_long_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_long_long_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_long_long_int (nghttp3_min_long_long_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_short_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_short_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_short_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_short_int.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .i16 g.1, .int .i16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_short_int.retTy rv⌝

theorem nghttp3_min_short_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_short_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_short_int (nghttp3_min_short_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_signed_char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_signed_char_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_signed_char.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_signed_char.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_signed_char.retTy rv⌝

theorem nghttp3_min_signed_char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_signed_char" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_signed_char (nghttp3_min_signed_char_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_unsigned_char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_unsigned_char_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_char.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_char.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_char.retTy rv⌝

theorem nghttp3_min_unsigned_char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_char" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_char (nghttp3_min_unsigned_char_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_unsigned_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_unsigned_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_int.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_int.retTy rv⌝

theorem nghttp3_min_unsigned_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_int (nghttp3_min_unsigned_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_unsigned_long_long_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_unsigned_long_long_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_long_long_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_long_long_int.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_long_long_int.retTy rv⌝

theorem nghttp3_min_unsigned_long_long_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_long_long_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_long_long_int (nghttp3_min_unsigned_long_long_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_min_unsigned_short_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_min_unsigned_short_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_short_int.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_short_int.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g.1, .int .u16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_short_int.retTy rv⌝

theorem nghttp3_min_unsigned_short_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_short_int" Nghttp3.Lib.Conn.connTU_fn_nghttp3_min_unsigned_short_int (nghttp3_min_unsigned_short_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_huffman_estimate_decode_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_qpack_huffman_estimate_decode_length_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Conn.connTU_fn_nghttp3_qpack_huffman_estimate_decode_length.params.map (·.ty)
  retTy := Nghttp3.Lib.Conn.connTU_fn_nghttp3_qpack_huffman_estimate_decode_length.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Conn.connTU_fn_nghttp3_qpack_huffman_estimate_decode_length.retTy rv⌝

theorem nghttp3_qpack_huffman_estimate_decode_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_huffman_estimate_decode_length" Nghttp3.Lib.Conn.connTU_fn_nghttp3_qpack_huffman_estimate_decode_length (nghttp3_qpack_huffman_estimate_decode_length_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Nghttp3.Proof.Inferred.LibConn
