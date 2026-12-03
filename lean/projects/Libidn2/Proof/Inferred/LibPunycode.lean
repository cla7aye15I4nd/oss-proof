import Libidn2.Code.lib.«punycode.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/punycode.c`: bodies proved under an inferred footprint

`decode_digit`, `encode_digit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libidn2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libidn2.Proof.Inferred.LibPunycode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `decode_digit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def decode_digit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libidn2.Lib.Punycode.sourceTU_fn_decode_digit.params.map (·.ty)
  retTy := Libidn2.Lib.Punycode.sourceTU_fn_decode_digit.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libidn2.Lib.Punycode.sourceTU_fn_decode_digit.retTy rv⌝

theorem decode_digit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "decode_digit" Libidn2.Lib.Punycode.sourceTU_fn_decode_digit (decode_digit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `encode_digit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_digit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libidn2.Lib.Punycode.sourceTU_fn_encode_digit.params.map (·.ty)
  retTy := Libidn2.Lib.Punycode.sourceTU_fn_encode_digit.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libidn2.Lib.Punycode.sourceTU_fn_encode_digit.retTy rv⌝

theorem encode_digit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "encode_digit" Libidn2.Lib.Punycode.sourceTU_fn_encode_digit (encode_digit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Libidn2.Proof.Inferred.LibPunycode
