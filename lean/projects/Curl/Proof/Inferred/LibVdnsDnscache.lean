import Curl.Code.lib.vdns.«dnscache.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vdns/dnscache.c`: bodies proved under an inferred footprint

`dnscache_get`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVdnsDnscache

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dnscache_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def dnscache_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_get.params.map (·.ty)
  retTy := Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_get.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_multi")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_share")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 4) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_get.retTy rv⌝

theorem dnscache_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "share" = some (40, (.ptr (.structTy "Curl_share"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "multi" = some (16, (.ptr (.structTy "Curl_multi"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_multi") "dnscache" = some (184, (.structTy "Curl_dnscache")))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_share") "specifier" = some (4, (.int .u32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_share") "dnscache" = some (224, (.structTy "Curl_dnscache")))
    (hen0 : enumConst? prog.tags "CURL_LOCK_DATA_DNS" = some 3)
    (hgl0 : (prog.fnStatics "dnscache_get" ++ prog.globalEnv).lookup "CURL_LOCK_DATA_DNS" = none) :
    PCMBodyValid prog cfg ext n "dnscache_get" Curl.LibVdns.Dnscache.sourceTU_fn_dnscache_get (dnscache_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibVdnsDnscache
