import Brotli.Code.c.enc.«encoder_dict.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/encoder_dict.c`: bodies proved under an inferred footprint

`BrotliTrieInit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.EncoderDict

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliTrieInit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliTrieInit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.EncoderDict.sourceTU_fn_BrotliTrieInit.params.map (·.ty)
  retTy := Brotli.EncoderDict.sourceTU_fn_BrotliTrieInit.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "BrotliTrieNode" (.structTy "BrotliTrieNode"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 26) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2 + 28) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.EncoderDict.sourceTU_fn_BrotliTrieInit.retTy rv⌝

theorem BrotliTrieInit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliTrie") "pool_capacity" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliTrie") "pool_size" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliTrie") "pool" = some (0, (.ptr (.typedef "BrotliTrieNode" (.structTy "BrotliTrieNode")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliTrie") "root" = some (24, (.typedef "BrotliTrieNode" (.structTy "BrotliTrieNode"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BrotliTrieNode") "single" = some (0, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "BrotliTrieNode") "len_" = some (2, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl6 : fieldLayout? prog.tags (.structTy "BrotliTrieNode") "idx_" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "BrotliTrieNode") "sub" = some (8, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "BrotliTrieInit" Brotli.EncoderDict.sourceTU_fn_BrotliTrieInit (BrotliTrieInit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred.EncoderDict
