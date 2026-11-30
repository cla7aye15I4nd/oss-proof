import Zlib.Proof.Gzread.Pub.Close.RC
import Zlib.Proof.Gzread.Pub.Ungetc.S3
import Zlib.Proof.Gzread.Pub.Gets.Gets19
import Zlib.Proof.Inflate.Main.SafeClosed

/-! # `gzungetc`, `gzclose_r`, `gzgets` with the closed inflate export bundle (`Zlib.Proof.GzreadPubClosed`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof

/-- `gzungetc` with only the initial-state assumption. -/
theorem gzrp_gzungetc_safe0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract :=
  gzrp_gzungetc_safe5 h (Zlib.Proof.InflateMain.frozenInflateExportSpecs h userWrite userExt)

/-- `gzclose_r` with only the initial-state assumption. -/
theorem gzrp_gzclose_r_safe0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract :=
  gzrp_gzclose_r_safe_full h userExt (Zlib.Proof.InflateMain.frozenInflateExportSpecs h userWrite userExt)

/-- `CR`: the frozen `gzclose_r` spec (against `FrozenGzCloseRPost`) with only the initial-state assumption. -/
noncomputable def gzrpCloseRSpec0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0) :=
  gzrpCloseRSpecF h userExt (Zlib.Proof.InflateMain.frozenInflateExportSpecs h (fun _ => False) userExt)

/-- `gzgets` with only the initial-state assumption. -/
theorem gzrp_gzgets_safe0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract :=
  gzrp_gzgets_safeF h (Zlib.Proof.InflateMain.frozenInflateExportSpecs h userWrite userExt)

end Zlib.Proof.GzreadPub
