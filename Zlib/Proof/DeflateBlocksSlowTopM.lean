import Zlib.Proof.DeflateBlocksM3Top
import Zlib.Proof.DeflateBlocksSlowM2Entry

/-! # `deflate_slow`: current top theorem (`Zlib.Proof.DeflateBlocksSlowTopM`)

`dbM3_deflateSlowSpec` with `hDist` (M2's unsigned distance) and `hEntry` (M2, modulo the local
horizon `dbM2_SlowHorizon`) discharged. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

noncomputable def dbFin_deflateSlowSpecM {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hHor : dbM2_SlowHorizon prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbN1_LevelPosPreOld prog gEnv m0 os0) (dbM3_BlockPost prog gEnv m0 os0) :=
  dbM3_deflateSlowSpec h userExt hLmEff (dbM2_dist_holds h) (dbM2_loopEntry_holds h hHor) hFl hMa hLv

end Zlib.Proof
