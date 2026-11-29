import Zlib.Proof.DeflateBlocksFastInsGlue
import Zlib.Proof.DeflateBlocksE1

/-! # Bridge: `dbQ4_InsLoopGlue` from D4's `dbD4_insLoopGlueB_holds` (`Zlib.Proof.DeflateBlocksFastInsGlue2`) -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbE2_histB_of_hist {tags : TypeEnv} {stBid : BlockId} {m : Mem} {c : Nat} {m' : Mem} {c' : Nat}
    (h : dbQ4_Hist tags stBid m c m' c') : dbD4_HistB tags stBid m c m' c' := by
  induction h with
  | refl m c => exact .refl m c
  | step _ hs ih => exact .step ih hs

theorem dbE2_insLoopGlue_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbQ4_InsLoopGlue prog gEnv m0 os0 := by
  intro s0 n r m4 m6 m7 m9 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv s3 hAL hMid hbfv hlz h3
    hbm67 hrd7 hex hbm9 hrd9
  obtain ⟨a1, a2, a3, a4, a5, stB, c0, j0, B, b1, b2, b3, b4, b5, b6, hhist⟩ := hex
  exact dbD4_insLoopGlueB_holds h s0 n r m4 m6 m7 m9 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv
    s3 hAL hMid hbfv hlz h3 hbm67 hrd7
    ⟨a1, a2, a3, a4, a5, stB, c0, j0, B, b1, b2, b3, b4, b5, b6, dbE2_histB_of_hist hhist⟩ hbm9 hrd9

/-- `deflate_fast` against the frozen types with the insert-loop glue discharged. -/
noncomputable def dbE2_deflateFastSpec0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbE1_deflateFastSpec h userExt hHdrSmall hPL hLmEff (dbE2_insLoopGlue_holds h) hM11

end Zlib.Proof
