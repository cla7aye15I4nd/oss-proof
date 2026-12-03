import Curl.Code.lib.curlx.«strparse.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/curlx/strparse.c`: bodies proved under an inferred footprint

`curlx_str_assign`, `curlx_str_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCurlxStrparse

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_str_assign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_str_assign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_assign.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_assign.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_assign.retTy rv⌝

theorem curlx_str_assign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_str") "str" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_str") "len" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "curlx_str_assign" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_assign (curlx_str_assign_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_str_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_str_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_init.params.map (·.ty)
  retTy := Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.const_ (.int .i8))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_init.retTy rv⌝

theorem curlx_str_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_str") "str" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_str") "len" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "curlx_str_init" Curl.LibCurlx.Strparse.sourceTU_fn_curlx_str_init (curlx_str_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibCurlxStrparse
