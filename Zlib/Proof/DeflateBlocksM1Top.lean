import Zlib.Proof.DeflateBlocksSlowL1

/-! # `deflate_slow` with the merged I2' (`Zlib.Proof.DeflateBlocksM1Top`)

With `DeflateBlockLoopExtra`'s I2 in the merged `− match_available` form, L1's two I2 premises hold:
`dbM1_elseI2Slack_holds` (`dbG6_ElseI2Slack`) and `dbM1_slowEntryI2_holds` (`dbA2_SlowEntryI2`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

noncomputable def dbM1_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hEntry : dbK2_LoopEntryObl prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateLevelPosPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbL1_deflateSlowSpec0 h userExt hLmEff hDist hEntry hFl hMa hLv dbM1_elseI2Slack_holds dbM1_slowEntryI2_holds

end Zlib.Proof
