import Libunistring.Code.lib.unistdio.«u16-printf-parse.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/unistdio/u16-printf-parse.c`: bodies proved under an inferred footprint

`libunistring_xmax`, `libunistring_xsum`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_xmax`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_xmax_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xmax.params.map (·.ty)
  retTy := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xmax.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xmax.retTy rv⌝

theorem libunistring_xmax_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_xmax" Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xmax (libunistring_xmax_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_xsum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_xsum_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum.params.map (·.ty)
  retTy := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum.retTy rv⌝

theorem libunistring_xsum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "libunistring_xsum" Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum (libunistring_xsum_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse
