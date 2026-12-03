import Nghttp2.Code.lib.«nghttp2_alpn.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_alpn.c`: bodies proved under an inferred footprint

`nghttp2_max_int16`, `nghttp2_max_int32`, `nghttp2_max_int64`, `nghttp2_max_int8`,
`nghttp2_max_size`, `nghttp2_max_uint16`, `nghttp2_max_uint32`, `nghttp2_max_uint64`,
`nghttp2_max_uint8`, `nghttp2_min_int16`, `nghttp2_min_int32`, `nghttp2_min_int64`,
`nghttp2_min_int8`, `nghttp2_min_size`, `nghttp2_min_uint16`, `nghttp2_min_uint32`,
`nghttp2_min_uint8`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibAlpn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_int16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_int16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int16.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int16.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .i16 g.1, .int .i16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int16.retTy rv⌝

theorem nghttp2_max_int16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_int16" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int16 (nghttp2_max_int16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_int32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_int32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int32.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int32.retTy rv⌝

theorem nghttp2_max_int32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_int32" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int32 (nghttp2_max_int32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_int64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_int64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int64.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int64.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int64.retTy rv⌝

theorem nghttp2_max_int64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_int64" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int64 (nghttp2_max_int64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_int8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_int8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int8.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int8.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int8.retTy rv⌝

theorem nghttp2_max_int8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_int8" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_int8 (nghttp2_max_int8_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_size.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_size.retTy rv⌝

theorem nghttp2_max_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_size" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_size (nghttp2_max_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_uint16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_uint16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint16.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint16.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g.1, .int .u16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint16.retTy rv⌝

theorem nghttp2_max_uint16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_uint16" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint16 (nghttp2_max_uint16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_uint32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_uint32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint32.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint32.retTy rv⌝

theorem nghttp2_max_uint32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_uint32" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint32 (nghttp2_max_uint32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_uint64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_uint64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint64.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint64.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint64.retTy rv⌝

theorem nghttp2_max_uint64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_uint64" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint64 (nghttp2_max_uint64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_max_uint8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_max_uint8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint8.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint8.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint8.retTy rv⌝

theorem nghttp2_max_uint8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_max_uint8" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_max_uint8 (nghttp2_max_uint8_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_int16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_int16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int16.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int16.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .i16 g.1, .int .i16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int16.retTy rv⌝

theorem nghttp2_min_int16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_int16" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int16 (nghttp2_min_int16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_int32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_int32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int32.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int32.retTy rv⌝

theorem nghttp2_min_int32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_int32" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int32 (nghttp2_min_int32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_int64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_int64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int64.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int64.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int64.retTy rv⌝

theorem nghttp2_min_int64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_int64" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int64 (nghttp2_min_int64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_int8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_int8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int8.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int8.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .int .i8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int8.retTy rv⌝

theorem nghttp2_min_int8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_int8" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_int8 (nghttp2_min_int8_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_size.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_size.retTy rv⌝

theorem nghttp2_min_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_size" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_size (nghttp2_min_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_uint16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_uint16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint16.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint16.retTy
  ghost := BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g.1, .int .u16 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint16.retTy rv⌝

theorem nghttp2_min_uint16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_uint16" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint16 (nghttp2_min_uint16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_uint32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_uint32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint32.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint32.retTy rv⌝

theorem nghttp2_min_uint32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_uint32" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint32 (nghttp2_min_uint32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_min_uint8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_min_uint8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint8.params.map (·.ty)
  retTy := Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint8.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint8.retTy rv⌝

theorem nghttp2_min_uint8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_uint8" Nghttp2.Lib.Alpn.alpnTU_fn_nghttp2_min_uint8 (nghttp2_min_uint8_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Nghttp2.Proof.Inferred.LibAlpn
