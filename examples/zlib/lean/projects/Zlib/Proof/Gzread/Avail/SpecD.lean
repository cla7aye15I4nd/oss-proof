import Zlib.Proof.Gzread.Avail.SpecC
import Zlib.Proof.Gzread.Avail.OkPost

/-! # `gz_avail` frozen spec over the coherent `gz_load` spec (`Zlib.Proof.GzreadAvailSpecD`)

`gz_load` is used through `FrozenGzLoadPostCoh`, whose `GzLoadPostCoh` half discharges the former
coherence gap.  `HR` (`GzAvailOkRest`) is the remaining success-path value obligation. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

noncomputable def gzAvailSpecD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HR : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOkRest prog gEnv m0 os0 m os gz) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecC h userExt (fun _ _ _ hp => gzAvail_ofail hp (fun _ _ _ _ _ _ h => h.2))
    (fun m os gz hp => gzAvail_ookPost h hp (fun _ _ _ _ _ _ h => h.2) (HR m os gz hp))

end Zlib.Proof
