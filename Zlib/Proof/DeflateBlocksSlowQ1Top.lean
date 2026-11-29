import Zlib.Proof.DeflateBlocksN1Top
import Zlib.Proof.DeflateBlocksSlowQ1

/-!
# `deflate_slow` over the frozen `DeflateSlowPre`, horizon discharged (`Zlib.Proof.DeflateBlocksSlowQ1Top`)

`dbN1_deflateSlowSpecS` with `hHor` (`dbM2_SlowHorizon`) discharged by `dbQ1_slowHorizon_holds`
(the horizon is carried in `SlowMidS`). Remaining: `hLmEff` (M18), `hFl`, `hMa`, `hLv`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

noncomputable def dbQ1_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (fun m os args => DeflateSlowPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbN1_deflateSlowSpecS h userExt hLmEff dbQ1_slowHorizon_holds hFl hMa hLv

end Zlib.Proof
