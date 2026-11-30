import Zlib.Proof.Gzread.Look.InitOk
import Zlib.Proof.Gzread.Look.Top.Top20

/-! # `gz_look`: the closed spec (callee parameters only) (`Zlib.Proof.GzreadLookClosed`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_lookInitObl10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) :
    GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid := by
  obtain ⟨gwL, hargsL, hstepL, hhowL, hhaveL⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  rw [hargsL] at hs0 ⊢
  exact gzr_lookInitObl10_of_step hstepL hhowL hhaveL hs0

/-- `gz_look` against the pre-tied post `GzrLookAt` (which implies `FrozenGzLookPostCoh` pointwise,
`gzr_lookCoh_of_at`); parameters: the inflate callee specs only. -/
noncomputable def gzLookSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzrLookSpecTop20 h userExt hi I2 (fun _ _ _ hp hs0 => gzr_lookInitObl10 hp hs0)

/-- The frozen-typed corollary. -/
noncomputable def gzLookSpecClosedF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzrLookSpecFrozenOfAt (gzLookSpecCoh h userExt hi I2)

end Zlib.Proof.Gzread
