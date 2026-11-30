import Zlib.Proof.Gzread.Fetch.Arms
import Zlib.Proof.Gzread.Look.Closed
import Zlib.Proof.Gzread.Avail.SpecC

/-! # `gz_fetch`: the spec from the `COPY` / `GZIP` arm obligations (`Zlib.Proof.GzreadFetchClose`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `gz_fetch` callee environment with the closed `gz_look`, `gz_load`, `gz_room` specs and `gz_decomp` `D`. -/
noncomputable abbrev gzrFetchSpecsC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  gzrFetchSpecs h userExt (gzLookSpecCoh h userExt hi I2) D (gzLoadSpecC h userExt) (gzRoomSpec h userExt)

/-- `gz_fetch` against the coherent post, with the `COPY` / `GZIP` arm obligations (safe: `gzrFetchInvS`;
terminating: `gzrFetchInvT`). -/
noncomputable def gzrFetchSpecCohCG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0))
    (HCS : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzrFetchArmVC prog gEnv m0 os0 false (gzrFetchSpecsC h userExt hi I2 D).toContracts
        (gzrFetchInvS prog gEnv m0 os0) 1 5 m os gw)
    (HGS : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzrFetchArmVC prog gEnv m0 os0 false (gzrFetchSpecsC h userExt hi I2 D).toContracts
        (gzrFetchInvS prog gEnv m0 os0) 2 10 m os gw)
    (HCT : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzrFetchArmVC prog gEnv m0 os0 true (gzrFetchSpecsC h userExt hi I2 D).toTermSpecs.toContracts
        (gzrFetchInvT prog gEnv m0 os0) 1 5 m os gw)
    (HGT : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzrFetchArmVC prog gEnv m0 os0 true (gzrFetchSpecsC h userExt hi I2 D).toTermSpecs.toContracts
        (gzrFetchInvT prog gEnv m0 os0) 2 10 m os gw) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzrFetchSpecCohArms h userExt (gzrFetchSpecsC h userExt hi I2 D)
    (fun m os gw hp => gzr_fetchArmObl_of h (fun _ _ _ x => x) (fun _ S hS _ => hS) (fun _ _ _ hs => absurd hs (by decide))
      (fun hs => absurd hs (by decide)) ⟨_, rfl⟩
      (fun c hc => by
        cases hc
        refine ⟨(gzLookSpecCoh h userExt hi I2).sym_eq, (gzLookSpecCoh h userExt hi I2).retTy_eq,
          (gzLookSpecCoh h userExt hi I2).paramTys_eq, (gzLookSpecCoh h userExt hi I2).variadic_eq,
          fun mm oo args _ hp => ?_, fun mm oo args rv m' os' hpo => ?_⟩
        · change (gzLookSpecCoh h userExt hi I2).spec.pre mm oo args
          rw [(gzLookSpecCoh h userExt hi I2).pre_eq]; exact hp
        · change (gzLookSpecCoh h userExt hi I2).spec.post mm oo args rv m' os' at hpo
          rw [(gzLookSpecCoh h userExt hi I2).post_eq] at hpo; exact hpo)
      (HCS m os gw hp) (HGS m os gw hp))
    (fun m os gw hp hb => gzr_fetchArmObl_of h (fun _ _ _ x => x.1) (fun _ S hS hlt => ⟨hlt rfl, hS, Nat.le_refl _⟩)
      (fun _ _ hi' _ => hi'.2) (fun _ => hb) ⟨_, rfl⟩
      (fun c hc => by
        cases hc
        refine ⟨(gzLookSpecCoh h userExt hi I2).sym_eq, (gzLookSpecCoh h userExt hi I2).retTy_eq,
          (gzLookSpecCoh h userExt hi I2).paramTys_eq, (gzLookSpecCoh h userExt hi I2).variadic_eq,
          fun mm oo args hb' hp => ⟨hb' rfl, ?_⟩, fun mm oo args rv m' os' hpo => ?_⟩
        · change (gzLookSpecCoh h userExt hi I2).spec.pre mm oo args
          rw [(gzLookSpecCoh h userExt hi I2).pre_eq]; exact hp
        · change (gzLookSpecCoh h userExt hi I2).spec.post mm oo args rv m' os' at hpo
          rw [(gzLookSpecCoh h userExt hi I2).post_eq] at hpo; exact hpo)
      (HCT m os gw hp hb) (HGT m os gw hp hb))

end Zlib.Proof.Gzread
