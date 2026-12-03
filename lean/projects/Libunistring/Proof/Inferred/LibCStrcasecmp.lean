import Libunistring.Code.lib.«c-strcasecmp.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/c-strcasecmp.c`: bodies proved under an inferred footprint

`libunistring_c_isalnum`, `libunistring_c_isalpha`, `libunistring_c_isblank`,
`libunistring_c_iscntrl`, `libunistring_c_isdigit`, `libunistring_c_isgraph`,
`libunistring_c_islower`, `libunistring_c_isprint`, `libunistring_c_ispunct`,
`libunistring_c_isspace`, `libunistring_c_isupper`, `libunistring_c_isxdigit`,
`libunistring_c_tolower`, `libunistring_c_toupper`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibCStrcasecmp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isalnum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isalnum_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalnum.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalnum.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalnum.retTy rv⌝

theorem libunistring_c_isalnum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isalnum" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalnum (libunistring_c_isalnum_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isalpha`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isalpha_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalpha.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalpha.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalpha.retTy rv⌝

theorem libunistring_c_isalpha_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isalpha" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isalpha (libunistring_c_isalpha_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isblank`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isblank_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isblank.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isblank.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isblank.retTy rv⌝

theorem libunistring_c_isblank_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isblank" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isblank (libunistring_c_isblank_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_iscntrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_iscntrl_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_iscntrl.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_iscntrl.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_iscntrl.retTy rv⌝

theorem libunistring_c_iscntrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_iscntrl" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_iscntrl (libunistring_c_iscntrl_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isdigit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isdigit.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isdigit.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isdigit.retTy rv⌝

theorem libunistring_c_isdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isdigit" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isdigit (libunistring_c_isdigit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isgraph`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isgraph_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isgraph.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isgraph.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isgraph.retTy rv⌝

theorem libunistring_c_isgraph_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isgraph" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isgraph (libunistring_c_isgraph_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_islower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_islower_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_islower.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_islower.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_islower.retTy rv⌝

theorem libunistring_c_islower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_islower" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_islower (libunistring_c_islower_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isprint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isprint_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isprint.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isprint.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isprint.retTy rv⌝

theorem libunistring_c_isprint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isprint" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isprint (libunistring_c_isprint_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_ispunct`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_ispunct_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_ispunct.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_ispunct.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_ispunct.retTy rv⌝

theorem libunistring_c_ispunct_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_ispunct" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_ispunct (libunistring_c_ispunct_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isspace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isspace_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isspace.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isspace.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isspace.retTy rv⌝

theorem libunistring_c_isspace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isspace" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isspace (libunistring_c_isspace_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isupper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isupper_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isupper.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isupper.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isupper.retTy rv⌝

theorem libunistring_c_isupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isupper" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isupper (libunistring_c_isupper_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_isxdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_isxdigit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isxdigit.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isxdigit.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isxdigit.retTy rv⌝

theorem libunistring_c_isxdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_isxdigit" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_isxdigit (libunistring_c_isxdigit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_tolower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 2 conditions under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_tolower_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_tolower.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_tolower.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g] ∧ (-2147483648 ≤ (BitVec.toInt g).bmod 4294967296 - (Int.ofNat 65).bmod 4294967296 ∧  (BitVec.toInt g).bmod 4294967296 - (Int.ofNat 65).bmod 4294967296 ≤ 2147483647) ∧ (-2147483648 ≤   ((BitVec.toInt g).bmod 4294967296 - (Int.ofNat 65).bmod 4294967296).bmod 4294967296 +    (Int.ofNat 97).bmod 4294967296 ∧  ((BitVec.toInt g).bmod 4294967296 - (Int.ofNat 65).bmod 4294967296).bmod 4294967296 +    (Int.ofNat 97).bmod 4294967296 ≤   2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_tolower.retTy rv⌝

theorem libunistring_c_tolower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_tolower" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_tolower (libunistring_c_tolower_inferred_spec prog.tags) := by
  pcm_enter
  have ⟨⟨heq, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c_toupper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 2 conditions under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c_toupper_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_toupper.params.map (·.ty)
  retTy := Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_toupper.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g] ∧ (-2147483648 ≤ (BitVec.toInt g).bmod 4294967296 - (Int.ofNat 97).bmod 4294967296 ∧  (BitVec.toInt g).bmod 4294967296 - (Int.ofNat 97).bmod 4294967296 ≤ 2147483647) ∧ (-2147483648 ≤   ((BitVec.toInt g).bmod 4294967296 - (Int.ofNat 97).bmod 4294967296).bmod 4294967296 +    (Int.ofNat 65).bmod 4294967296 ∧  ((BitVec.toInt g).bmod 4294967296 - (Int.ofNat 97).bmod 4294967296).bmod 4294967296 +    (Int.ofNat 65).bmod 4294967296 ≤   2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_toupper.retTy rv⌝

theorem libunistring_c_toupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_c_toupper" Libunistring.Lib.CStrcasecmp.sourceTU_fn_libunistring_c_toupper (libunistring_c_toupper_inferred_spec prog.tags) := by
  pcm_enter
  have ⟨⟨heq, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Libunistring.Proof.Inferred.LibCStrcasecmp
