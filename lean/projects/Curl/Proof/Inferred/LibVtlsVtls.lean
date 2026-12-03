import Curl.Code.lib.vtls.«vtls.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vtls/vtls.c`: bodies proved under an inferred footprint

`Curl_ssl_cf_is_proxy`, `Curl_ssl_supports`, `alpn_get_spec`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVtlsVtls

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ssl_cf_is_proxy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_ssl_cf_is_proxy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_cf_is_proxy.params.map (·.ty)
  retTy := Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_cf_is_proxy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.structTy "Curl_cftype"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_cf_is_proxy.retTy rv⌝

theorem Curl_ssl_cf_is_proxy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "cft" = some (0, (.ptr (.const_ (.structTy "Curl_cftype")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cftype") "flags" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_cf_is_proxy" Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_cf_is_proxy (Curl_ssl_cf_is_proxy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ssl_supports`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_ssl_supports_inferred_spec (tags : TypeEnv) (b2 : BlockId) : PCMFnSpec where
  paramTys := Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_supports.params.map (·.ty)
  retTy := Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_supports.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags b2 0 g.2.2.2.2.2.1 (.ptr (.const_ (.structTy "Curl_ssl"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 16) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_supports.retTy rv⌝

theorem Curl_ssl_supports_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_ssl") "supports" = some (16, (.int .u32)))
    (hgv2 : (prog.fnStatics "Curl_ssl_supports" ++ prog.globalEnv).lookup "Curl_ssl" = some (b2, (.ptr (.const_ (.structTy "Curl_ssl"))))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_supports" Curl.LibVtls.Vtls.sourceTU_fn_Curl_ssl_supports (Curl_ssl_supports_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b3, o3, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `alpn_get_spec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def alpn_get_spec_inferred_spec (_tags : TypeEnv) (_b4 : BlockId) (_b5 : BlockId) : PCMFnSpec where
  paramTys := Curl.LibVtls.Vtls.sourceTU_fn_alpn_get_spec.params.map (·.ty)
  retTy := Curl.LibVtls.Vtls.sourceTU_fn_alpn_get_spec.retTy
  ghost := BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2.1, .int .u8 g.2.2.1, .int .u8 g.2.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Vtls.sourceTU_fn_alpn_get_spec.retTy rv⌝

theorem alpn_get_spec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {b5 : BlockId}
    (hgv4 : (prog.fnStatics "alpn_get_spec" ++ prog.globalEnv).lookup "ALPN_SPEC_H11" = some (b4, (.const_ (.structTy "alpn_spec"))))
    (hgv5 : (prog.fnStatics "alpn_get_spec" ++ prog.globalEnv).lookup "ALPN_SPEC_H10_H11" = some (b5, (.const_ (.structTy "alpn_spec")))) :
    PCMBodyValid prog cfg ext n "alpn_get_spec" Curl.LibVtls.Vtls.sourceTU_fn_alpn_get_spec (alpn_get_spec_inferred_spec prog.tags b4 b5) := by
  pcm_enter_ext
  pcm_run

end

end Curl.Proof.Inferred.LibVtlsVtls
