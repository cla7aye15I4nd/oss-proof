import Zlib.Proof.Gzread.Avail.Wire

/-! # `gz_avail` frozen spec from the semantic obligations (`Zlib.Proof.GzreadAvailSpecW`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

/-- `gz_avail` as the `gz_avail` field of `FrozenGzreadSpecs`, for any `gz_load` spec `L`, from the
post-copy obligations. -/
noncomputable def gzAvailSpecOfObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (OS : ∀ m os, GzAvailOStep prog gEnv m0 os0 m os)
    (OF : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOFail prog gEnv m0 os0 m os gz)
    (OK : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOOk prog gEnv m0 os0 m os gz) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecOfAfterCopy h userExt L
    (fun m os gw hp => gzAvail_afterCopy h (c := L.spec.toCallContract) rfl L.sym_eq L.retTy_eq L.paramTys_eq
      L.variadic_eq (fun mm os a hpa _ => by show L.spec.pre mm os a; rw [L.pre_eq]; exact hpa) L.post_eq hp
      (fun hf => absurd hf (by decide)) (OS m os) (OF m os gw.gzBid hp) (OK m os gw.gzBid hp))
    (fun m os gw hp hb => gzAvail_afterCopy h (c := L.spec.toTermSpec.toCallContract) rfl L.sym_eq L.retTy_eq
      L.paramTys_eq L.variadic_eq
      (fun mm os a hpa hs => ⟨hs rfl, by show L.spec.pre mm os a; rw [L.pre_eq]; exact hpa⟩) L.post_eq hp
      (fun _ => hb) (OS m os) (OF m os gw.gzBid hp) (OK m os gw.gzBid hp))

/-- `gz_avail` with this development's `gz_load` spec, up to the inherited aliasing case and the
post-copy obligations. -/
noncomputable def gzAvailSpecA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (HS : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false)
    (HT : GzLoadErrAliasObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true)
    (OS : ∀ m os, GzAvailOStep prog gEnv m0 os0 m os)
    (OF : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOFail prog gEnv m0 os0 m os gz)
    (OK : ∀ m os gz, GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → GzAvailOOk prog gEnv m0 os0 m os gz) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecOfObl h userExt (gzLoadSpecA h userExt HS HT) OS OF OK

end Zlib.Proof
