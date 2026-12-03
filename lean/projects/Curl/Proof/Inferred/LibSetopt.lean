import Curl.Code.lib.«setopt.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/setopt.c`: bodies proved under an inferred footprint

`setopt_HTTP_VERSION`, `setopt_RTSP_REQUEST`, `setopt_set_timeout_ms`, `setopt_set_timeout_sec`,
`value_range`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibSetopt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `setopt_HTTP_VERSION`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def setopt_HTTP_VERSION_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_setopt_HTTP_VERSION.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_setopt_HTTP_VERSION.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 1284 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1284) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_setopt_HTTP_VERSION.retTy rv⌝

theorem setopt_HTTP_VERSION_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UserDefined") "httpwant" = some (916, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "setopt_HTTP_VERSION" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen1 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl1 : (prog.fnStatics "setopt_HTTP_VERSION" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none)
    (hen2 : enumConst? prog.tags "CURLE_UNSUPPORTED_PROTOCOL" = some 1)
    (hgl2 : (prog.fnStatics "setopt_HTTP_VERSION" ++ prog.globalEnv).lookup "CURLE_UNSUPPORTED_PROTOCOL" = none) :
    PCMBodyValid prog cfg ext n "setopt_HTTP_VERSION" Curl.Lib.Setopt.sourceTU_fn_setopt_HTTP_VERSION (setopt_HTTP_VERSION_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `setopt_RTSP_REQUEST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def setopt_RTSP_REQUEST_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_setopt_RTSP_REQUEST.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_setopt_RTSP_REQUEST.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 1274 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1274) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_setopt_RTSP_REQUEST.retTy rv⌝

theorem setopt_RTSP_REQUEST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UserDefined") "rtspreq" = some (906, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hen0 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl0 : (prog.fnStatics "setopt_RTSP_REQUEST" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "setopt_RTSP_REQUEST" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "setopt_RTSP_REQUEST" Curl.Lib.Setopt.sourceTU_fn_setopt_RTSP_REQUEST (setopt_RTSP_REQUEST_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `setopt_set_timeout_ms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def setopt_set_timeout_ms_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_ms.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_ms.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_ms.retTy rv⌝

theorem setopt_set_timeout_ms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl0 : (prog.fnStatics "setopt_set_timeout_ms" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "setopt_set_timeout_ms" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "setopt_set_timeout_ms" Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_ms (setopt_set_timeout_ms_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `setopt_set_timeout_sec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def setopt_set_timeout_sec_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_sec.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_sec.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_sec.retTy rv⌝

theorem setopt_set_timeout_sec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl0 : (prog.fnStatics "setopt_set_timeout_sec" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "setopt_set_timeout_sec" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "setopt_set_timeout_sec" Curl.Lib.Setopt.sourceTU_fn_setopt_set_timeout_sec (setopt_set_timeout_sec_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `value_range`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def value_range_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Setopt.sourceTU_fn_value_range.params.map (·.ty)
  retTy := Curl.Lib.Setopt.sourceTU_fn_value_range.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1, .int .i64 g.2.2.2.1, .int .i64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .i64) (.int .i64 g.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Setopt.sourceTU_fn_value_range.retTy rv⌝

theorem value_range_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgl0 : (prog.fnStatics "value_range" ++ prog.globalEnv).lookup "CURLE_BAD_FUNCTION_ARGUMENT" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "value_range" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "value_range" Curl.Lib.Setopt.sourceTU_fn_value_range (value_range_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibSetopt
