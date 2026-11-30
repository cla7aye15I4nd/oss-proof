import Zlib.Proof.Gzread.Avail.VC4

/-! # `gz_avail` frozen spec from the refill-block VC (`Zlib.Proof.GzreadAvailClosed`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

/-- `gz_avail` as the `gz_avail` field of `FrozenGzreadSpecs`, for any `gz_load` callee spec,
from the refill-block VC in both modes. -/
noncomputable def gzAvailSpecOfBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (BS : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzAvailBlockVC prog false (gzAvailSpecs L).toContracts gEnv m0 os0 m os gw.gzBid)
    (BT : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzAvailBlockVC prog true (gzAvailSpecs L).toTermSpecs.toContracts gEnv m0 os0 m os gw.gzBid) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecOfBody h userExt L (gzAvailBodyVC_of_refill h L
    (fun m os gw hp => gzAvail_refill h hp (BS m os gw hp))
    (fun m os gw hp hb => gzAvail_refill h hp (BT m os gw hp hb)))

/-- `gz_avail` with the `gz_load` spec of this development (`gzLoadSpecA`). -/
noncomputable def gzAvailSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HS : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false)
    (HT : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true)
    (BS : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzAvailBlockVC prog false (gzAvailSpecs (gzLoadSpecA h userExt HS HT)).toContracts gEnv m0 os0 m os gw.gzBid)
    (BT : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzAvailBlockVC prog true (gzAvailSpecs (gzLoadSpecA h userExt HS HT)).toTermSpecs.toContracts gEnv m0 os0 m os
        gw.gzBid) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecOfBlock h userExt (gzLoadSpecA h userExt HS HT) BS BT

end Zlib.Proof
