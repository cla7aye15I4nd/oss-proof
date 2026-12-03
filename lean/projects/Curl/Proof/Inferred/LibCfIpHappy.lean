import Curl.Code.lib.«cf-ip-happy.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cf-ip-happy.c`: bodies proved under an inferred footprint

`cf_ai_iter_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCfIpHappy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_ai_iter_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cf_ai_iter_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfIpHappy.sourceTU_fn_cf_ai_iter_init.params.map (·.ty)
  retTy := Curl.Lib.CfIpHappy.sourceTU_fn_cf_ai_iter_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2] ∧ g.2.1 + 20 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_cfilter")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "Curl_peer")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .u32)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfIpHappy.sourceTU_fn_cf_ai_iter_init.retTy rv⌝

theorem cf_ai_iter_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_ai_iter") "cf" = some (0, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "cf_ai_iter") "peer" = some (8, (.ptr (.structTy "Curl_peer"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cf_ai_iter") "ai_family" = some (16, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "cf_ai_iter") "n" = some (20, (.int .u32))) :
    PCMBodyValid prog cfg ext n "cf_ai_iter_init" Curl.Lib.CfIpHappy.sourceTU_fn_cf_ai_iter_init (cf_ai_iter_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Curl.Proof.Inferred.LibCfIpHappy
