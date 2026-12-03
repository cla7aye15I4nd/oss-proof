import Curl.Code.lib.«cshutdn.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cshutdn.c`: bodies proved under an inferred footprint

`Curl_cshutdn_clear_timer`, `Curl_cshutdn_count`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCshutdn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cshutdn_clear_timer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_cshutdn_clear_timer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_clear_timer.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_clear_timer.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64)))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_clear_timer.retTy rv⌝

theorem Curl_cshutdn_clear_timer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "shutdown_start_ms" = some (24, (.typedef "timediff_t" (.typedef "curl_off_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "Curl_cshutdn_clear_timer" Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_clear_timer (Curl_cshutdn_clear_timer_inferred_spec prog.tags) := by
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

/-- `Curl_cshutdn_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_cshutdn_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_count.params.map (·.ty)
  retTy := Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_count.retTy rv⌝

theorem Curl_cshutdn_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cshutdn") "conns" = some (0, (.structTy "ptrarray")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ptrarray") "n" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_cshutdn_count" Curl.Lib.Cshutdn.sourceTU_fn_Curl_cshutdn_count (Curl_cshutdn_count_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibCshutdn
