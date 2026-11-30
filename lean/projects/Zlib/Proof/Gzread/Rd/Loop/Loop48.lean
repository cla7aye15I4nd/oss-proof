import Zlib.Proof.Gzread.Rd.Loop.Loop47

/-! # `gz_read`: the spec with the copy arm proved; remaining hypotheses `GzrdReadArmsD` (overflow arm, `GZIP` arm)
in both modes (`Zlib.Proof.GzreadRdLoop48`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

structure GzrdReadArmsD (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop where
  overflow : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
      ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
    (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct)
  decomp : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)

noncomputable def gzrdReadSpecD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (AS : GzrdReadArmsD false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (AT : GzrdReadArmsD true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecC h userExt F L D
    ⟨AS.overflow, gzrd_read_copyArm h rfl rfl rfl rfl rfl (fun _ _ _ _ hp => hp) (fun _ _ _ _ _ _ hp => hp),
      AS.decomp⟩
    ⟨AT.overflow, gzrd_read_copyArm h rfl rfl rfl rfl rfl (fun _ _ _ hb hp => ⟨hb rfl, hp⟩)
      (fun _ _ _ _ _ _ hp => hp), AT.decomp⟩

end Zlib.Proof.GzreadRd
