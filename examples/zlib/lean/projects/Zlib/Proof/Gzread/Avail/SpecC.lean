import Zlib.Proof.Gzread.Avail.SpecB
import Zlib.Proof.Gzread.Avail.Basic

/-! # `gz_load` / `gz_avail` specs with the `strm.msg` aliasing obligation discharged
(`Zlib.Proof.GzreadAvailSpecC`)

`GzReadStepPreCore` now carries `GzStrmMsgSafe`, so at `gz_load` entry `StrmMsgSafe` holds
(`GzLoadPre.strmMsgSafe`) and `GzLoadErrAliasObl` is vacuous. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

theorem gzLoadErrAliasObl_vacuous {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (strict : Bool) :
    GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict := by
  intro m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hns
  exact absurd (GzLoadPre.strmMsgSafe hctx.1) hns

/-- `gz_load` against the coherent post `FrozenGzLoadPostCoh`, fully closed. -/
noncomputable def gzLoadSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpecA h userExt (gzLoadErrAliasObl_vacuous false) (gzLoadErrAliasObl_vacuous true)

/-- `gz_load` coherent spec (alias). -/
noncomputable abbrev gzLoadSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpecC h userExt

/-- `gz_load` with exactly the type of the `gz_load` field of `FrozenGzreadSpecs`, by weakening. -/
noncomputable def gzLoadSpecFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPost prog gEnv m0 os0) :=
  gzLoadSpecOfCoh (gzLoadSpecC h userExt)

/-- `gz_avail` frozen spec, closed up to the two post obligations `GzAvailOFail` / `GzAvailOOkPost`. -/
noncomputable def gzAvailSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (OF : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOFail prog gEnv m0 os0 m os gz)
    (OP : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOOkPost prog gEnv m0 os0 m os gz) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecB h userExt (gzLoadErrAliasObl_vacuous false) (gzLoadErrAliasObl_vacuous true) OF OP

end Zlib.Proof
