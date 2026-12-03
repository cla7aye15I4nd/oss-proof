import Curl.Code.lib.«dynhds.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/dynhds.c`: bodies proved under an inferred footprint

`Curl_dynhds_count`, `Curl_dynhds_set_opts`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibDynhds

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_dynhds_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_dynhds_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_count.params.map (·.ty)
  retTy := Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem Curl_dynhds_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dynhds") "hds_len" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_dynhds_count" Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_count (Curl_dynhds_count_inferred_spec prog.tags) := by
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

/-- `Curl_dynhds_set_opts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_dynhds_set_opts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_set_opts.params.map (·.ty)
  retTy := Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_set_opts.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_set_opts.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem Curl_dynhds_set_opts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dynhds") "opts" = some (28, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "Curl_dynhds_set_opts" Curl.Lib.Dynhds.sourceTU_fn_Curl_dynhds_set_opts (Curl_dynhds_set_opts_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibDynhds
