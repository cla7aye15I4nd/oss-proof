import Zlib.Proof.DeflateBlocksFastLmArm
import Zlib.Proof.DeflateBlocksFastLmPre
import Zlib.Proof.DeflateBlocksFastInsLoop2
import Zlib.Proof.DeflateBlocksFastTail

/-! # `deflate_fast`: current top-level theorem (`Zlib.Proof.DeflateBlocksFastTop`) -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_fast` with the concrete insert-loop annotation; remaining: M17 (`prev_length < 3`),
M18 (byte frame of `longest_match`), the mid-loop `HWOk2`, the insert-loop entry frame and glue,
the literal arm after `longest_match`, and M11 at break states. -/
noncomputable def dbTop_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hHW : dbP2_MidHW prog gEnv m0 os0)
    (hE : dbB3_EntryObl prog gEnv m0 os0) (hG : dbQ4_InsLoopGlue prog gEnv m0 os0)
    (hL : dbP1_FastLitAfterLmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbB2_deflateFastSpec_closedAll9 h userExt hHdrSmall (dbQ4_insInv prog) (dbP3_insMeas prog.tags) hPL hBF
    (dbB1_lmPre_holds h) (dbB3_fastInsLoop_of h userExt _ _ _ _ hE hG) hHW hL
    (fastTailVC_of_M11 h userExt _ _ _ _ hM11)

end Zlib.Proof
