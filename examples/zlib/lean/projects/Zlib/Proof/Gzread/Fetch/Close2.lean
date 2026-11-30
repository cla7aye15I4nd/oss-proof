import Zlib.Proof.Gzread.Fetch.Close
import Zlib.Proof.Gzread.Fetch.Copy2

/-! # `gz_fetch`: `COPY` arm discharged; the spec from the `GZIP` arm obligation (`Zlib.Proof.GzreadFetchClose2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `gz_fetch` against the coherent post; remaining: the `GZIP` arm (`HGS` safe, `HGT` terminating). -/
noncomputable def gzrFetchSpecCohG {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzrFetchSpecCohCG h userExt hi I2 D
    (fun m os gw _ => gzr_fetchArm_copy h (fun _ _ _ x => x) (fun hs => absurd hs (by decide)) ⟨_, rfl⟩
      (fun c hc => by
        cases hc
        refine ⟨(gzRoomSpec h userExt).sym_eq, (gzRoomSpec h userExt).retTy_eq, (gzRoomSpec h userExt).paramTys_eq,
          (gzRoomSpec h userExt).variadic_eq, fun mm oo args _ hp => ?_, fun mm oo args rv m' os' hpo => ?_⟩
        · change (gzRoomSpec h userExt).spec.pre mm oo args; rw [(gzRoomSpec h userExt).pre_eq]; exact hp
        · change (gzRoomSpec h userExt).spec.post mm oo args rv m' os' at hpo
          rw [(gzRoomSpec h userExt).post_eq] at hpo; exact hpo)
      ⟨_, rfl⟩
      (fun c hc => by
        cases hc
        refine ⟨(gzLoadSpecC h userExt).sym_eq, (gzLoadSpecC h userExt).retTy_eq, (gzLoadSpecC h userExt).paramTys_eq,
          (gzLoadSpecC h userExt).variadic_eq, fun mm oo args _ hp => ?_, fun mm oo args rv m' os' hpo => ?_⟩
        · change (gzLoadSpecC h userExt).spec.pre mm oo args; rw [(gzLoadSpecC h userExt).pre_eq]; exact hp
        · change (gzLoadSpecC h userExt).spec.post mm oo args rv m' os' at hpo
          rw [(gzLoadSpecC h userExt).post_eq] at hpo; exact hpo))
    HGS
    (fun m os gw _ hb => gzr_fetchArm_copy h (fun _ _ _ x => x.1) (fun _ => hb) ⟨_, rfl⟩
      (fun c hc => by
        cases hc
        refine ⟨(gzRoomSpec h userExt).sym_eq, (gzRoomSpec h userExt).retTy_eq, (gzRoomSpec h userExt).paramTys_eq,
          (gzRoomSpec h userExt).variadic_eq, fun mm oo args hb' hp => ⟨hb' rfl, ?_⟩, fun mm oo args rv m' os' hpo => ?_⟩
        · change (gzRoomSpec h userExt).spec.pre mm oo args; rw [(gzRoomSpec h userExt).pre_eq]; exact hp
        · change (gzRoomSpec h userExt).spec.post mm oo args rv m' os' at hpo
          rw [(gzRoomSpec h userExt).post_eq] at hpo; exact hpo)
      ⟨_, rfl⟩
      (fun c hc => by
        cases hc
        refine ⟨(gzLoadSpecC h userExt).sym_eq, (gzLoadSpecC h userExt).retTy_eq, (gzLoadSpecC h userExt).paramTys_eq,
          (gzLoadSpecC h userExt).variadic_eq, fun mm oo args hb' hp => ⟨hb' rfl, ?_⟩, fun mm oo args rv m' os' hpo => ?_⟩
        · change (gzLoadSpecC h userExt).spec.pre mm oo args; rw [(gzLoadSpecC h userExt).pre_eq]; exact hp
        · change (gzLoadSpecC h userExt).spec.post mm oo args rv m' os' at hpo
          rw [(gzLoadSpecC h userExt).post_eq] at hpo; exact hpo))
    HGT

end Zlib.Proof.Gzread
