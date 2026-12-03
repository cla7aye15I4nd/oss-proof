import Curl.Code.lib.«cf-https-connect.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/cf-https-connect.c`: bodies proved under an inferred footprint

`cf_hc_baller_has_started`, `cf_hc_baller_is_connecting`, `cf_hc_get_httpsrr_alpn`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCfHttpsConnect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_hc_baller_has_started`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cf_hc_baller_has_started_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_has_started.params.map (·.ty)
  retTy := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_has_started.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_has_started.retTy rv⌝

theorem cf_hc_baller_has_started_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "chain" = some (8, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "cf_hc_baller_has_started" Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_has_started (cf_hc_baller_has_started_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_hc_baller_is_connecting`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cf_hc_baller_is_connecting_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_is_connecting.params.map (·.ty)
  retTy := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_is_connecting.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "CURLcode" (.int .u32)) (.int .u32 g.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_is_connecting.retTy rv⌝

theorem cf_hc_baller_is_connecting_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "chain" = some (8, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "result" = some (56, (.typedef "CURLcode" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "cf_hc_baller_is_connecting" Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_is_connecting (cf_hc_baller_is_connecting_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_hc_get_httpsrr_alpn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def cf_hc_get_httpsrr_alpn_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_get_httpsrr_alpn.params.map (·.ty)
  retTy := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_get_httpsrr_alpn.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_get_httpsrr_alpn.retTy rv⌝

theorem cf_hc_get_httpsrr_alpn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "ALPN_none" = some 0)
    (hgl0 : (prog.fnStatics "cf_hc_get_httpsrr_alpn" ++ prog.globalEnv).lookup "ALPN_none" = none) :
    PCMBodyValid prog cfg ext n "cf_hc_get_httpsrr_alpn" Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_get_httpsrr_alpn (cf_hc_get_httpsrr_alpn_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibCfHttpsConnect
