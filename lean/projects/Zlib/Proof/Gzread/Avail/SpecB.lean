import Zlib.Proof.Gzread.Avail.SpecW
import Zlib.Proof.Gzread.Avail.OStep2
import Zlib.Proof.Gzread.Avail.OOk

/-! # `gz_avail` frozen spec: remaining obligations `GzAvailOFail` / `GzAvailOOkPost` (`Zlib.Proof.GzreadAvailSpecB`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

noncomputable def gzAvailSpecB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HS : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false)
    (HT : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true)
    (OF : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOFail prog gEnv m0 os0 m os gz)
    (OP : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOOkPost prog gEnv m0 os0 m os gz) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecA h userExt HS HT (fun _ _ => gzAvail_ostep) OF (fun m os gz hp => gzAvail_ook h hp (OP m os gz hp))

end Zlib.Proof
