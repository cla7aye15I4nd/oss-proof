import Zlib.Proof.Gzread.Rd.Loop.Loop29

/-! # `gz_read`: the spec with the exit proved; remaining hypotheses are the four arm obligations
`GzrdReadArms` (overflow, copy, `COPY`, `GZIP`) in both modes (`Zlib.Proof.GzreadRdLoop30`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The remaining arm obligations of the `gz_read` loop in mode `strict`. -/
structure GzrdReadArms (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop where
  overflow : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
      ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
    (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct)
  copy : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => ∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0 ∧
      r.toNat ≠ 0) (gzrdCopyArm :: gzrdAcct)
  load : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 1 r) (gzrdLoadArm :: gzrdAcct)
  decomp : GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)

/-- `gz_read` against `FrozenGzReadPostCoh`, from the four arm obligations in both modes. -/
noncomputable def gzrdReadSpecA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (AS : GzrdReadArms false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (AT : GzrdReadArms true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecO h userExt F L D ⟨AS.overflow, AS.copy, AS.load, AS.decomp, gzrd_read_exit h gzrd_read_ret⟩
    ⟨AT.overflow, AT.copy, AT.load, AT.decomp, gzrd_read_exit h gzrd_read_ret⟩

end Zlib.Proof.GzreadRd
