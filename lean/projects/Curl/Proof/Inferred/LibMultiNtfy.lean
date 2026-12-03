import Curl.Code.lib.«multi_ntfy.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/multi_ntfy.c`: bodies proved under an inferred footprint

`Curl_mntfy_disable`, `Curl_mntfy_enable`, `mnfty_chunk_reset`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibMultiNtfy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_mntfy_disable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_mntfy_disable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_disable.params.map (·.ty)
  retTy := Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_disable.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 336 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 336) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_disable.retTy rv⌝

theorem Curl_mntfy_disable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "ntfy" = some (304, (.structTy "curl_multi_ntfy")))
    (hfl1 : fieldLayout? prog.tags (.structTy "curl_multi_ntfy") "flags" = some (32, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hen0 : enumConst? prog.tags "CURLM_UNKNOWN_OPTION" = some 6)
    (hgl0 : (prog.fnStatics "Curl_mntfy_disable" ++ prog.globalEnv).lookup "CURLM_UNKNOWN_OPTION" = none)
    (hen1 : enumConst? prog.tags "CURLM_OK" = some 0)
    (hgl1 : (prog.fnStatics "Curl_mntfy_disable" ++ prog.globalEnv).lookup "CURLM_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_mntfy_disable" Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_disable (Curl_mntfy_disable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_mntfy_enable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_mntfy_enable_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_enable.params.map (·.ty)
  retTy := Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_enable.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 336 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 336) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_enable.retTy rv⌝

theorem Curl_mntfy_enable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "ntfy" = some (304, (.structTy "curl_multi_ntfy")))
    (hfl1 : fieldLayout? prog.tags (.structTy "curl_multi_ntfy") "flags" = some (32, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hen0 : enumConst? prog.tags "CURLM_UNKNOWN_OPTION" = some 6)
    (hgl0 : (prog.fnStatics "Curl_mntfy_enable" ++ prog.globalEnv).lookup "CURLM_UNKNOWN_OPTION" = none)
    (hen1 : enumConst? prog.tags "CURLM_OK" = some 0)
    (hgl1 : (prog.fnStatics "Curl_mntfy_enable" ++ prog.globalEnv).lookup "CURLM_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_mntfy_enable" Curl.Lib.MultiNtfy.sourceTU_fn_Curl_mntfy_enable (Curl_mntfy_enable_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mnfty_chunk_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def mnfty_chunk_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.MultiNtfy.sourceTU_fn_mnfty_chunk_reset.params.map (·.ty)
  retTy := Curl.Lib.MultiNtfy.sourceTU_fn_mnfty_chunk_reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.MultiNtfy.sourceTU_fn_mnfty_chunk_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "size_t" (.int .u64))

theorem mnfty_chunk_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "mntfy_chunk") "r_offset" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "mntfy_chunk") "w_offset" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "mnfty_chunk_reset" Curl.Lib.MultiNtfy.sourceTU_fn_mnfty_chunk_reset (mnfty_chunk_reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibMultiNtfy
