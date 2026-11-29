import Zlib.Proof.DeflateBlocksSlowPrevRest
import Zlib.Proof.DeflateBlocksSlowPrevFacts

/-!
# `deflate_slow` with the "previous match was better" arm closed up to two named premises
(`Zlib.Proof.DeflateBlocksSlowPrevTop`)

`dbG4_deflateSlowSpec3` is `dbG2_deflateSlowSpec2` with `hPrev` replaced by
`hDist : dbG4_DistClause` (M22, `uInt` pending-match distance, discharged by `dbM2_dist_holds`) and
`hPL : dbG4_PrevLoopVCS` (`prev_length -= 2`, insert loop, `match_available = 0`,
`match_length = MIN_MATCH-1`, `strstart++`, `FLUSH_BLOCK(s, 0)`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

noncomputable def dbG4_deflateSlowSpec3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hPL : dbG4_PrevLoopVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hM : dbG2_SlowElseMemOblW prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbN1_LevelPosPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG4_deflateSlowSpec2 h userExt insInv insMeas hH hfw hLmEff (dbG4_prevFacts_holds h hDist) hPL hMa hM hB hA2 hEI

end Zlib.Proof
