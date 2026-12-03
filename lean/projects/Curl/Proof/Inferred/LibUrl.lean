import Curl.Code.lib.«url.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/url.c`: bodies proved under an inferred footprint

`Curl_1st_fatal`, `Curl_uc_to_curlcode`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibUrl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_1st_fatal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_1st_fatal_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Url.sourceTU_fn_Curl_1st_fatal.params.map (·.ty)
  retTy := Curl.Lib.Url.sourceTU_fn_Curl_1st_fatal.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Url.sourceTU_fn_Curl_1st_fatal.retTy rv⌝

theorem Curl_1st_fatal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_AGAIN" = some 81)
    (hgl0 : (prog.fnStatics "Curl_1st_fatal" ++ prog.globalEnv).lookup "CURLE_AGAIN" = none) :
    PCMBodyValid prog cfg ext n "Curl_1st_fatal" Curl.Lib.Url.sourceTU_fn_Curl_1st_fatal (Curl_1st_fatal_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_uc_to_curlcode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_uc_to_curlcode_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Url.sourceTU_fn_Curl_uc_to_curlcode.params.map (·.ty)
  retTy := Curl.Lib.Url.sourceTU_fn_Curl_uc_to_curlcode.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Url.sourceTU_fn_Curl_uc_to_curlcode.retTy rv⌝

theorem Curl_uc_to_curlcode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_UNSUPPORTED_PROTOCOL" = some 1)
    (hgl0 : (prog.fnStatics "Curl_uc_to_curlcode" ++ prog.globalEnv).lookup "CURLE_UNSUPPORTED_PROTOCOL" = none)
    (hen1 : enumConst? prog.tags "CURLE_OUT_OF_MEMORY" = some 27)
    (hgl1 : (prog.fnStatics "Curl_uc_to_curlcode" ++ prog.globalEnv).lookup "CURLE_OUT_OF_MEMORY" = none)
    (hen2 : enumConst? prog.tags "CURLE_LOGIN_DENIED" = some 67)
    (hgl2 : (prog.fnStatics "Curl_uc_to_curlcode" ++ prog.globalEnv).lookup "CURLE_LOGIN_DENIED" = none)
    (hen3 : enumConst? prog.tags "CURLE_URL_MALFORMAT" = some 3)
    (hgl3 : (prog.fnStatics "Curl_uc_to_curlcode" ++ prog.globalEnv).lookup "CURLE_URL_MALFORMAT" = none) :
    PCMBodyValid prog cfg ext n "Curl_uc_to_curlcode" Curl.Lib.Url.sourceTU_fn_Curl_uc_to_curlcode (Curl_uc_to_curlcode_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibUrl
