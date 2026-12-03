import Curl.Code.lib.«mprintf.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/mprintf.c`: bodies proved under an inferred footprint

`alloc_fits`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of
`Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibMprintf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `alloc_fits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def alloc_fits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_alloc_fits.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_alloc_fits.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.structTy "dynbuf")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 24) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_alloc_fits.retTy rv⌝

theorem alloc_fits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asprintf") "b" = some (0, (.ptr (.structTy "dynbuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dynbuf") "leng" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asprintf") "nstage" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "dynbuf") "toobig" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "alloc_fits" Curl.Lib.Mprintf.sourceTU_fn_alloc_fits (alloc_fits_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v2, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibMprintf
