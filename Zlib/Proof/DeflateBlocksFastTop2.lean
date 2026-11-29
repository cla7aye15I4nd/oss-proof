import Zlib.Proof.DeflateBlocksFastInsEntry
import Zlib.Proof.DeflateBlocksFastLitLm

/-! # `deflate_fast`: top-level theorem with the literal arm and insert-loop entry discharged -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

noncomputable def dbTop2_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hHW : dbP2_MidHW prog gEnv m0 os0) (hHor : dbC2_MidHorizon prog gEnv m0 os0)
    (hG : dbQ4_InsLoopGlue prog gEnv m0 os0) (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbC2_deflateFastSpec h userExt hHdrSmall hPL hBF hHW hHor hG
    (dbC1_fastLitAfterLm_holds h userExt _ _ _ _ hBF) hM11

end Zlib.Proof
