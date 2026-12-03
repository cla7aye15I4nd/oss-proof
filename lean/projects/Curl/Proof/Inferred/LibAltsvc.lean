import Curl.Code.lib.«altsvc.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/altsvc.c`: bodies proved under an inferred footprint

`Curl_alpnid2str`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibAltsvc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_alpnid2str`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_alpnid2str_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Altsvc.sourceTU_fn_Curl_alpnid2str.params.map (·.ty)
  retTy := Curl.Lib.Altsvc.sourceTU_fn_Curl_alpnid2str.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Altsvc.sourceTU_fn_Curl_alpnid2str.retTy rv⌝

theorem Curl_alpnid2str_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "Curl_alpnid2str" Curl.Lib.Altsvc.sourceTU_fn_Curl_alpnid2str (Curl_alpnid2str_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibAltsvc
