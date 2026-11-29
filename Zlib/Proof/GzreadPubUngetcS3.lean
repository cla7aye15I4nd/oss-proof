import Zlib.Proof.GzreadPubUngetcS2
import Zlib.Proof.GzreadDcGlue

/-! # `gzungetc`: `H_gzungetc` from the inflate bundle only (`Zlib.Proof.GzreadPubUngetcS3`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.GzwriteApi

/-- **`H_gzungetc`**: `ContractSafe` of `gzungetc` with `gz_decomp` closed (`gzdDecompSpecF`) and W10 from
`ZlibInv`; parameters: the inflate bundle only. -/
theorem gzrp_gzungetc_safe5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract :=
  gzrp_gzungetc_safe4 h (fun _ _ _ _ hInv => hInv.strerrorApart) hi
    (Zlib.Proof.GzreadDc.gzdDecompSpecF h userExt hi (fun _ _ gw e hp he => GzStateInvBase.errRange hp.2.1 he))

end Zlib.Proof.GzreadPub
