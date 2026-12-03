import Brotli.Code.c.enc.«enc_static_init.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/enc_static_init.c`: bodies proved under an inferred footprint

`BrotliEncoderEnsureStaticInit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.EncStaticInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliEncoderEnsureStaticInit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliEncoderEnsureStaticInit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.EncStaticInit.initTU_fn_BrotliEncoderEnsureStaticInit.params.map (·.ty)
  retTy := Brotli.EncStaticInit.initTU_fn_BrotliEncoderEnsureStaticInit.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.EncStaticInit.initTU_fn_BrotliEncoderEnsureStaticInit.retTy rv⌝

theorem BrotliEncoderEnsureStaticInit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliEncoderEnsureStaticInit" Brotli.EncStaticInit.initTU_fn_BrotliEncoderEnsureStaticInit (BrotliEncoderEnsureStaticInit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Brotli.Proof.Inferred.EncStaticInit
