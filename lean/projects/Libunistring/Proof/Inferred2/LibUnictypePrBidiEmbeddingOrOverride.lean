import Libunistring.Code.lib.unictype.«pr_bidi_embedding_or_override.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/unictype/pr_bidi_embedding_or_override.c`: bodies that call functions

`uc_is_property_bidi_embedding_or_override`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libunistring/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred2.LibUnictypePrBidiEmbeddingOrOverride

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `uc_is_property_bidi_embedding_or_override`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `uc_bidi_category`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def uc_is_property_bidi_embedding_or_override_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.LibUnictype.PrBidiEmbeddingOrOverride.sourceTU_fn_uc_is_property_bidi_embedding_or_override.params.map (·.ty)
  retTy := Libunistring.LibUnictype.PrBidiEmbeddingOrOverride.sourceTU_fn_uc_is_property_bidi_embedding_or_override.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnictype.PrBidiEmbeddingOrOverride.sourceTU_fn_uc_is_property_bidi_embedding_or_override.retTy rv⌝

theorem uc_is_property_bidi_embedding_or_override_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "uc_is_property_bidi_embedding_or_override" ++ prog.globalEnv).lookup "uc_bidi_category" = none)
    (hce0 : enumConst? prog.tags "uc_bidi_category" = none)
    (hcp0 : prog.fnProtos "uc_bidi_category" = some ((PCMFnSpec.handed [(.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "uc_bidi_category" (PCMFnSpec.handed [(.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "UC_BIDI_LRE" = some 1)
    (hgl0 : (prog.fnStatics "uc_is_property_bidi_embedding_or_override" ++ prog.globalEnv).lookup "UC_BIDI_LRE" = none)
    (hen1 : enumConst? prog.tags "UC_BIDI_LRO" = some 2)
    (hgl1 : (prog.fnStatics "uc_is_property_bidi_embedding_or_override" ++ prog.globalEnv).lookup "UC_BIDI_LRO" = none)
    (hen2 : enumConst? prog.tags "UC_BIDI_RLE" = some 5)
    (hgl2 : (prog.fnStatics "uc_is_property_bidi_embedding_or_override" ++ prog.globalEnv).lookup "UC_BIDI_RLE" = none)
    (hen3 : enumConst? prog.tags "UC_BIDI_RLO" = some 6)
    (hgl3 : (prog.fnStatics "uc_is_property_bidi_embedding_or_override" ++ prog.globalEnv).lookup "UC_BIDI_RLO" = none) :
    PCMBodyValid prog cfg ext n "uc_is_property_bidi_embedding_or_override" Libunistring.LibUnictype.PrBidiEmbeddingOrOverride.sourceTU_fn_uc_is_property_bidi_embedding_or_override (uc_is_property_bidi_embedding_or_override_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Libunistring.Proof.Inferred2.LibUnictypePrBidiEmbeddingOrOverride
