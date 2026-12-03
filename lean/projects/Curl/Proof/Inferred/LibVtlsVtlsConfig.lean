import Curl.Code.lib.vtls.«vtls_config.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vtls/vtls_config.c`: bodies proved under an inferred footprint

`Curl_ssl_config_init`, `Curl_ssl_conn_config_update`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVtlsVtlsConfig

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ssl_config_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_ssl_config_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_config_init.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_config_init.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 14 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 14) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_config_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 14) (.int .u8)

theorem Curl_ssl_config_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_easy_config") "verifypeer" = some (14, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_easy_config") "verifyhost" = some (14, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_easy_config") "cache_session" = some (14, (.bitField (.typedef "curl_bit" (.int .u32)) 1 3))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_config_init" Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_config_init (Curl_ssl_config_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ssl_conn_config_update`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_ssl_conn_config_update_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_conn_config_update.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_conn_config_update.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 910 < ptrDiffLimit ∧ g.2.2.2.2.1 + 598 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 878) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 910) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.2.1 (g.2.2.2.2.1 + 446) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.2.1 (g.2.2.2.2.1 + 598) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_conn_config_update.retTy rv⌝

theorem Curl_ssl_conn_config_update_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "set" = some (368, (.structTy "UserDefined")))
    (hfl2 : fieldLayout? prog.tags (.structTy "UserDefined") "proxy_ssl" = some (528, (.structTy "ssl_easy_config")))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "proxy_ssl_config" = some (448, (.structTy "ssl_filter_config")))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl_filter_config") "verifyhost" = some (150, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_easy_config") "verifyhost" = some (14, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hfl6 : fieldLayout? prog.tags (.structTy "ssl_filter_config") "verifypeer" = some (150, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl7 : fieldLayout? prog.tags (.structTy "ssl_easy_config") "verifypeer" = some (14, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl8 : fieldLayout? prog.tags (.structTy "ssl_filter_config") "verifystatus" = some (150, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hfl9 : fieldLayout? prog.tags (.structTy "ssl_easy_config") "verifystatus" = some (14, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2)))
    (hfl10 : fieldLayout? prog.tags (.structTy "connectdata") "ssl_config" = some (296, (.structTy "ssl_filter_config")))
    (hfl11 : fieldLayout? prog.tags (.structTy "UserDefined") "ssl" = some (496, (.structTy "ssl_easy_config"))) :
    PCMBodyValid prog cfg ext n "Curl_ssl_conn_config_update" Curl.LibVtls.VtlsConfig.sourceTU_fn_Curl_ssl_conn_config_update (Curl_ssl_conn_config_update_inferred_spec prog.tags) := by
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v4, v1, v3, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibVtlsVtlsConfig
