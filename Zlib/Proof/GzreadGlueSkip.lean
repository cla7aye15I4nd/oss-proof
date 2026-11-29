import Zlib.Proof.GzreadFetchClose2
import Zlib.Proof.GzreadRdSkipEof5

/-! # Glue check: `gz_skip` from this `gz_fetch` spec (`Zlib.Proof.GzreadGlueSkip`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

noncomputable def gzrGlueSkipSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0))
    (HGS : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzrFetchArmVC prog gEnv m0 os0 false (gzrFetchSpecsC h userExt hi I2 D).toContracts
        (gzrFetchInvS prog gEnv m0 os0) 2 10 m os gw)
    (HGT : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzrFetchArmVC prog gEnv m0 os0 true (gzrFetchSpecsC h userExt hi I2 D).toTermSpecs.toContracts
        (gzrFetchInvT prog gEnv m0 os0) 2 10 m os gw) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0) :=
  Zlib.Proof.GzreadRd.gzrdSkipSpecFull h userExt (gzrFetchSpecCohG h userExt hi I2 D HGS HGT)

end Zlib.Proof.Gzread
