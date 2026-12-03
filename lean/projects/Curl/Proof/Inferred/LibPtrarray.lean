import Curl.Code.lib.«ptrarray.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ptrarray.c`: bodies proved under an inferred footprint

`Curl_ptrarray_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibPtrarray

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_ptrarray_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_ptrarray_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ptrarray.sourceTU_fn_Curl_ptrarray_init.params.map (·.ty)
  retTy := Curl.Lib.Ptrarray.sourceTU_fn_Curl_ptrarray_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.ptr .void)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ptrarray.sourceTU_fn_Curl_ptrarray_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.ptr .void)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem Curl_ptrarray_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ptrarray") "data" = some (0, (.ptr (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ptrarray") "n" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ptrarray") "capacity" = some (12, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "Curl_ptrarray_init" Curl.Lib.Ptrarray.sourceTU_fn_Curl_ptrarray_init (Curl_ptrarray_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibPtrarray
