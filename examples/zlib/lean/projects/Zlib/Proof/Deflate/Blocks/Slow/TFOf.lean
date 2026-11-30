import Zlib.Proof.Deflate.Blocks.P1Top
import Zlib.Proof.Deflate.Blocks.Slow.Q1Top

/-!
# `deflate_slow` from its two lazy-literal / prev-match flush obligations (`Zlib.Proof.DeflateBlocksSlowTFOf`)

Moved out of `DeflateBlocksTopFinal` (which now states the closed `dbTF_deflateSlowSpec`).
-/

namespace Zlib.Proof.DeflateBlocks

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

noncomputable def dbTF_deflateSlowSpecOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hFlO : dbQ1_PrevFlushObl2 prog gEnv m0 os0)
    (hMaC : dbQ1_MaContObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbP1x_dropEntry (fun _ _ _ hp => hp.1.1)
    (dbP1x_deflateSlowSpec h userExt longestMatch_byteEffect dbQ1_slowHorizon_holds
      (dbQ1_prevFlush_of h userExt _ _ _ _ (dbQ1_prevFlushObl_of h hFlO))
      (dbQ1_maArm_of h userExt _ _ _ _ (dbQ1_maFacts_holds h) hMaC) dbTF_slowLevel_holds)

end Zlib.Proof.DeflateBlocks
