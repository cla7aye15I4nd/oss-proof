import Zlib.Proof.Libz.Final
import Zlib.Proof.Deflate.Blocks.TopFinal

/-!
# Whole-library memory safety of patched zlib (`Zlib.Proof.LibzFinalTheorem`)

`Zlib.Spec.Goal.libz_safety` with no hypothesis: `libz_safety_of_blocks` (`LibzFinal.lean`) applied to the
closed specs of the four remaining block functions `deflate_fast`, `deflate_slow`, `deflate_rle`,
`deflate_huff` (`DeflateBlocksTopFinal.lean`). `deflate_stored` is plugged in inside `LibzFinal.lean`.
-/

namespace Zlib.Proof.LibzAsm

open Zlib.Proof.DeflateBlocks

/-- The four block-function specs, closed. -/
noncomputable def blockSpecsRest : BlockSpecsRest where
  fast := fun _ _ _ _ h userExt => dbTF_deflateFastSpec h userExt
  slow := fun _ _ _ _ h userExt => dbTF_deflateSlowSpec h userExt
  rle  := fun _ _ _ _ h userExt => dbTF_deflateRleSpec h userExt
  huff := fun _ _ _ _ h userExt => dbTF_deflateHuffSpec h userExt

/-- **Whole-library memory safety of patched zlib.** -/
theorem libz_safety : Zlib.Spec.Goal.libz_safety := libz_safety_of_blocks blockSpecsRest

end Zlib.Proof.LibzAsm
