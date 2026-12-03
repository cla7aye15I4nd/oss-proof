import Curl.Code.lib.vtls.«keylog.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vtls/keylog.c`: bodies proved under an inferred footprint

`Curl_tls_keylog_enabled`, `Curl_tls_keylog_file_name`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVtlsKeylog

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_tls_keylog_enabled`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_tls_keylog_enabled_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_enabled.params.map (·.ty)
  retTy := Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_enabled.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_enabled.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))) g.2

theorem Curl_tls_keylog_enabled_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "Curl_tls_keylog_enabled" ++ prog.globalEnv).lookup "keylog_file_fp" = some (b0, (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))))) :
    PCMBodyValid prog cfg ext n "Curl_tls_keylog_enabled" Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_enabled (Curl_tls_keylog_enabled_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_tls_keylog_file_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_tls_keylog_file_name_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_file_name.params.map (·.ty)
  retTy := Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_file_name.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.int .i8)) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_file_name.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.int .i8)) g.2

theorem Curl_tls_keylog_file_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "Curl_tls_keylog_file_name" ++ prog.globalEnv).lookup "keylog_file_name" = some (b0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "Curl_tls_keylog_file_name" Curl.LibVtls.Keylog.sourceTU_fn_Curl_tls_keylog_file_name (Curl_tls_keylog_file_name_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end Curl.Proof.Inferred.LibVtlsKeylog
