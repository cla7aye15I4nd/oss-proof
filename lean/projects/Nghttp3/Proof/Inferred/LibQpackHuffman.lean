import Nghttp3.Code.lib.«nghttp3_qpack_huffman.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp3_qpack_huffman.c`: bodies proved under an inferred footprint

`__bswap_32`, `nghttp3_qpack_huffman_decode_failure_state`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred.LibQpackHuffman

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn___bswap_32.params.map (·.ty)
  retTy := Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn___bswap_32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn___bswap_32.retTy rv⌝

theorem __bswap_32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_32" Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn___bswap_32 (__bswap_32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_qpack_huffman_decode_failure_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp3_qpack_huffman_decode_failure_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn_nghttp3_qpack_huffman_decode_failure_state.params.map (·.ty)
  retTy := Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn_nghttp3_qpack_huffman_decode_failure_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn_nghttp3_qpack_huffman_decode_failure_state.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2)

theorem nghttp3_qpack_huffman_decode_failure_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_qpack_huffman_decode_context") "fstate" = some (0, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "nghttp3_qpack_huffman_decode_failure_state" Nghttp3.Lib.QpackHuffman.qpackHuffmanTU_fn_nghttp3_qpack_huffman_decode_failure_state (nghttp3_qpack_huffman_decode_failure_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp3.Proof.Inferred.LibQpackHuffman
