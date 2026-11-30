import Zlib.Proof.DeflateBlocksTopFinal
import Zlib.Proof.DeflateBlocksSlowS2Top

/-!
# `deflate_slow` with obligation 1 discharged (`Zlib.Proof.DeflateBlocksSlowS2Fin`)

`dbTF_deflateSlowSpec` with `hFlO` discharged by `dbS2_prevFlushObl2_holds`; the remaining hypothesis is the
lazy-literal arm's `dbQ1_MaContObl`.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

noncomputable def dbS2_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hMaC : dbQ1_MaContObl prog gEnv m0 os0) :=
  dbTF_deflateSlowSpec h userExt (dbS2_prevFlushObl2_holds h) hMaC

end Zlib.Proof.DeflateBlocks
