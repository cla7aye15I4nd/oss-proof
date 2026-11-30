import Zlib.Proof.Gzread.Load.Post16

/-! # `gz_load` frozen spec (`Zlib.Proof.GzreadLoadClosed`)

All of `GzLoadSemObligations` is discharged except the `gz_error` call on the failing-`read`
path, carried as the narrowed hypothesis `GzLoadErrCallObl` (one per mode). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

theorem gzLoadSemObligations {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (strict : Bool)
    (H : GzLoadErrCallObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict) :
    Nonempty (GzLoadSemObligations (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict) :=
  ⟨⟨gzLoad_done h strict, gzLoad_eof h strict, gzLoad_err h strict H⟩⟩

noncomputable def gzLoadSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HS : GzLoadErrCallObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false)
    (HT : GzLoadErrCallObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpecOfSem h userExt ⟨gzLoad_done h false, gzLoad_eof h false, gzLoad_err h false HS⟩
    ⟨gzLoad_done h true, gzLoad_eof h true, gzLoad_err h true HT⟩

end Zlib.Proof
