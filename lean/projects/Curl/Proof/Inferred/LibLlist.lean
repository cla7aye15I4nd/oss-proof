import Curl.Code.lib.«llist.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/llist.c`: bodies proved under an inferred footprint

`Curl_llist_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibLlist

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_llist_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_llist_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Llist.sourceTU_fn_Curl_llist_init.params.map (·.ty)
  retTy := Curl.Lib.Llist.sourceTU_fn_Curl_llist_init.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "Curl_llist_node")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "Curl_llist_node")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "Curl_llist_dtor" (.fnPtr .void [(.ptr .void), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Llist.sourceTU_fn_Curl_llist_init.retTy rv⌝

theorem Curl_llist_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_llist") "_size" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_llist") "_dtor" = some (16, (.typedef "Curl_llist_dtor" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_llist") "_head" = some (0, (.ptr (.structTy "Curl_llist_node"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_llist") "_tail" = some (8, (.ptr (.structTy "Curl_llist_node")))) :
    PCMBodyValid prog cfg ext n "Curl_llist_init" Curl.Lib.Llist.sourceTU_fn_Curl_llist_init (Curl_llist_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibLlist
