import Curl.Code.lib.«parsedate.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/parsedate.c`: bodies proved under an inferred footprint

`datecheck`, `initwhen`, `mktimet`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibParsedate

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `datecheck`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def datecheck_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Parsedate.sourceTU_fn_datecheck.params.map (·.ty)
  retTy := Curl.Lib.Parsedate.sourceTU_fn_datecheck.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 12) (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Parsedate.sourceTU_fn_datecheck.retTy rv⌝

theorem datecheck_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "when") "dsecs" = some (12, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "when") "mday" = some (8, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "when") "mon" = some (4, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "when") "year" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "datecheck" Curl.Lib.Parsedate.sourceTU_fn_datecheck (datecheck_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v1, v0, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `initwhen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def initwhen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Parsedate.sourceTU_fn_initwhen.params.map (·.ty)
  retTy := Curl.Lib.Parsedate.sourceTU_fn_initwhen.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 20 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 12) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 16) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 20) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Parsedate.sourceTU_fn_initwhen.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 12) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 16) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 20) (.int .i32)

theorem initwhen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "when") "wday" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "when") "mon" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "when") "mday" = some (8, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "when") "dsecs" = some (12, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "when") "year" = some (16, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "when") "tzoff" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "initwhen" Curl.Lib.Parsedate.sourceTU_fn_initwhen (initwhen_inferred_spec prog.tags) := by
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

/-- `mktimet`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def mktimet_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Parsedate.sourceTU_fn_mktimet.params.map (·.ty)
  retTy := Curl.Lib.Parsedate.sourceTU_fn_mktimet.retTy
  ghost := BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.1 (g.2.2 + 0) (.typedef "time_t" (.typedef "__time_t" (.int .i64)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Parsedate.sourceTU_fn_mktimet.retTy rv⌝

theorem mktimet_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "mktimet" Curl.Lib.Parsedate.sourceTU_fn_mktimet (mktimet_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibParsedate
