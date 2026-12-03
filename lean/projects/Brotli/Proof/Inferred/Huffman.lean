import Brotli.Code.c.dec.«huffman.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/dec/huffman.c`: bodies proved under an inferred footprint

`BrotliReverseBits`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.Huffman

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliReverseBits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliReverseBits_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Brotli.Huffman.sourceTU_fn_BrotliReverseBits.params.map (·.ty)
  retTy := Brotli.Huffman.sourceTU_fn_BrotliReverseBits.retTy
  ghost := BitVec 64 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u64 g.1] ∧ g.2.2.2.length = 256 ∧ (g.1.toNat < g.2.2.2.length)⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Huffman.sourceTU_fn_BrotliReverseBits.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem BrotliReverseBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "BrotliReverseBits" ++ prog.globalEnv).lookup "kReverseBits" = some (b1, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 256)))) :
    PCMBodyValid prog cfg ext n "BrotliReverseBits" Brotli.Huffman.sourceTU_fn_BrotliReverseBits (BrotliReverseBits_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Brotli.Proof.Inferred.Huffman
