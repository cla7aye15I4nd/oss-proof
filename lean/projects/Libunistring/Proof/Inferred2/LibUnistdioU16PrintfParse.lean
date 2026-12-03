import Libunistring.Code.lib.unistdio.«u16-printf-parse.c»
import Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse
import SepLogic.PCM.AutoSegment

/-!
# `lib/unistdio/u16-printf-parse.c`: bodies that call functions

`libunistring_xsum3`, `libunistring_xsum4`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libunistring/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred2.LibUnistdioU16PrintfParse

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_xsum3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `libunistring_xsum`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_xsum3_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum3.params.map (·.ty)
  retTy := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum3.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .int .u64 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum3.retTy rv⌝

theorem libunistring_xsum3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "libunistring_xsum3" ++ prog.globalEnv).lookup "libunistring_xsum" = none)
    (hce0 : enumConst? prog.tags "libunistring_xsum" = none)
    (hcp0 : prog.fnProtos "libunistring_xsum" = some ((Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags).retTy, (Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags).paramTys, (Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_xsum" (Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "libunistring_xsum3" Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum3 (libunistring_xsum3_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_xsum4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `libunistring_xsum`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_xsum4_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum4.params.map (·.ty)
  retTy := Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum4.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .int .u64 g.2.2.1, .int .u64 g.2.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum4.retTy rv⌝

theorem libunistring_xsum4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "libunistring_xsum4" ++ prog.globalEnv).lookup "libunistring_xsum" = none)
    (hce0 : enumConst? prog.tags "libunistring_xsum" = none)
    (hcp0 : prog.fnProtos "libunistring_xsum" = some ((Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags).retTy, (Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags).paramTys, (Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_xsum" (Libunistring.Proof.Inferred.LibUnistdioU16PrintfParse.libunistring_xsum_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "libunistring_xsum4" Libunistring.LibUnistdio.U16PrintfParse.sourceTU_fn_libunistring_xsum4 (libunistring_xsum4_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end Libunistring.Proof.Inferred2.LibUnistdioU16PrintfParse
