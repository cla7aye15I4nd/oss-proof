import Curl.Code.lib.vdns.«asyn-thrdd.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vdns/asyn-thrdd.c`: bodies proved under an inferred footprint

`Curl_async_global_cleanup`, `Curl_async_global_init`, `async_thrdd_match_item`, `gai_negative`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVdnsAsynThrdd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_async_global_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_async_global_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_cleanup.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_cleanup.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_cleanup.retTy rv⌝

theorem Curl_async_global_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "Curl_async_global_cleanup" Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_cleanup (Curl_async_global_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_async_global_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_async_global_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_init.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_init.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_init.retTy rv⌝

theorem Curl_async_global_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "Curl_async_global_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_async_global_init" Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_global_init (Curl_async_global_init_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `async_thrdd_match_item`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def async_thrdd_match_item_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_match_item.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_match_item.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 76) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_match_item.retTy rv⌝

theorem async_thrdd_match_item_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "async_thrdd_item") "mid" = some (76, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "async_thrdd_match_ctx") "mid" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "async_thrdd_item") "resolv_id" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "async_thrdd_match_ctx") "resolv_id" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "async_thrdd_match_item" Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_match_item (async_thrdd_match_item_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gai_negative`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def gai_negative_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_gai_negative.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_gai_negative.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_gai_negative.retTy rv⌝

theorem gai_negative_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "gai_negative" Curl.LibVdns.AsynThrdd.sourceTU_fn_gai_negative (gai_negative_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibVdnsAsynThrdd
