import Libunistring.Code.lib.unigbrk.«uc-grapheme-breaks.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/unigbrk/uc-grapheme-breaks.c`: bodies proved under an inferred footprint

`uc_grapheme_breaks_mbtouc`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibUnigbrkUcGraphemeBreaks

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `uc_grapheme_breaks_mbtouc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def uc_grapheme_breaks_mbtouc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.LibUnigbrk.UcGraphemeBreaks.sourceTU_fn_uc_grapheme_breaks_mbtouc.params.map (·.ty)
  retTy := Libunistring.LibUnigbrk.UcGraphemeBreaks.sourceTU_fn_uc_grapheme_breaks_mbtouc.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Libunistring.LibUnigbrk.UcGraphemeBreaks.sourceTU_fn_uc_grapheme_breaks_mbtouc.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2)

theorem uc_grapheme_breaks_mbtouc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "uc_grapheme_breaks_mbtouc" Libunistring.LibUnigbrk.UcGraphemeBreaks.sourceTU_fn_uc_grapheme_breaks_mbtouc (uc_grapheme_breaks_mbtouc_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Libunistring.Proof.Inferred.LibUnigbrkUcGraphemeBreaks
