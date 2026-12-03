import Curl.Code.lib.«headers.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/headers.c`: bodies proved under an inferred footprint

`copy_header_external`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibHeaders

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `copy_header_external`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def copy_header_external_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Headers.sourceTU_fn_copy_header_external.params.map (·.ty)
  retTy := Curl.Lib.Headers.sourceTU_fn_copy_header_external.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × BlockId × Nat × Frac × Val × Val × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 68 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 68) g.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.int .i8)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) (.ptr (.int .i8)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 32) (.int .u32) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 40) (.ptr .void)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Headers.sourceTU_fn_copy_header_external.retTy rv⌝

theorem copy_header_external_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_header") "name" = some (0, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_header_store") "name" = some (32, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "curl_header") "value" = some (8, (.ptr (.int .i8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_header_store") "value" = some (40, (.ptr (.int .i8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "curl_header") "amount" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "curl_header") "index" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "curl_header") "origin" = some (32, (.int .u32)))
    (hfl7 : fieldLayout? prog.tags (.structTy "Curl_header_store") "type" = some (68, (.int .u8)))
    (hfl8 : fieldLayout? prog.tags (.structTy "curl_header") "anchor" = some (40, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "copy_header_external" Curl.Lib.Headers.sourceTU_fn_copy_header_external (copy_header_external_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, b4, o4, q, v0, v2, v6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha3
  subst _ha4
  pcm_run

end

end Curl.Proof.Inferred.LibHeaders
