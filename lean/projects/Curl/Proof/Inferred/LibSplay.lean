import Curl.Code.lib.«splay.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/splay.c`: bodies proved under an inferred footprint

`Curl_timeouts_has`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibSplay

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_timeouts_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def Curl_timeouts_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_has.params.map (·.ty)
  retTy := Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_has.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2100 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2100) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2100) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem Curl_timeouts_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "timeouts" = some (272, (.structTy "expire_timers")))
    (hfl2 : fieldLayout? prog.tags (.structTy "expire_timers") "splaynode" = some (0, (.structTy "Curl_tree")))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_tree") "registered" = some (36, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0))) :
    PCMBodyValid prog cfg ext n "Curl_timeouts_has" Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_has (Curl_timeouts_has_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibSplay
