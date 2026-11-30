import Zlib.Proof.Gzread.Fetch.Close2
import Zlib.Proof.Gzread.Fetch.Gzip2

/-! # `gz_fetch` closed against the coherent post, up to `GzrStrmOutFrame` and `GzrDecompStepUp`
(`Zlib.Proof.GzreadFetchClose3`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `gz_fetch`: safe and terminating against `FrozenGzFetchPostCoh`. Callee parameters: the inflate
exports `hi`, `inflateInit2_` `I2`, `gz_decomp` `D`; remaining narrowed steps `HFr`, `HU`. -/
noncomputable def gzrFetchSpecCohN {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0))
    (HFr : GzrStrmOutFrame prog gEnv m0 os0) (HU : GzrDecompStepUp prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzrFetchSpecCohG h userExt hi I2 D
    (fun m os gw _ => gzr_fetchArm_gzip h (fun _ _ _ x => x) (fun _ S hS _ => hS) (fun _ _ _ hs => absurd hs (by decide))
      (fun hs => absurd hs (by decide)) ⟨_, rfl⟩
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
        refine ⟨(D).sym_eq, (D).retTy_eq, (D).paramTys_eq,
          (D).variadic_eq, fun mm oo args _ hp => ?_, fun mm oo args rv m' os' hpo => ?_⟩
        · change (D).spec.pre mm oo args; rw [(D).pre_eq]; exact hp
        · change (D).spec.post mm oo args rv m' os' at hpo
          rw [(D).post_eq] at hpo; exact hpo)
      HFr HU)
    (fun m os gw _ hb => gzr_fetchArm_gzip h (fun _ _ _ x => x.1) (fun _ S hS hlt => ⟨hlt rfl, hS, Nat.le_refl _⟩)
      (fun _ _ hi' _ => hi'.2) (fun _ => hb) ⟨_, rfl⟩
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
        refine ⟨(D).sym_eq, (D).retTy_eq, (D).paramTys_eq,
          (D).variadic_eq, fun mm oo args hb' hp => ⟨hb' rfl, ?_⟩, fun mm oo args rv m' os' hpo => ?_⟩
        · change (D).spec.pre mm oo args; rw [(D).pre_eq]; exact hp
        · change (D).spec.post mm oo args rv m' os' at hpo
          rw [(D).post_eq] at hpo; exact hpo)
      HFr HU)

end Zlib.Proof.Gzread
