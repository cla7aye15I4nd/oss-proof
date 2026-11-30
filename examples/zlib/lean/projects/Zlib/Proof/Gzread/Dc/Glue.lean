import Zlib.Proof.Gzread.Dc.Closed
import Zlib.Proof.Gzread.Specs0
import Zlib.Proof.Gzread.Avail.OkInv

/-! # `gz_decomp` / `gz_fetch` glue (`Zlib.Proof.GzreadDcGlue`)

`gz_decomp` and `gz_fetch` as functions of `h`, `userExt`, `hi`, the `inflate` spec `Inf` and `hErr` only
(`gz_avail` from `gzAvailSpecClosed`).

## Hand-off (round 3, newest file)

Closed: `gzdDecompSpecCoh h userExt A Inf hErr : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt)
gzreadTU_fn_gz_decomp (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)` (`GzreadDcClosed`),
`#print axioms`: `[propext, Classical.choice, Quot.sound]`; frozen corollary `gzdDecompSpecCoh_frozen`. The `junk == 1`
trailer is `gzd_restK` (`GzreadDcTrail*`, `GzreadDcClosed`). The old iteration-obligation form is `gzdDecompSpecCohI`.
Glue: `gzdDecompSpecG h userExt Inf hErr`, `gzdFetchSpecG h userExt Inf hi hErr` (type-checks against
`gzFetchSpecCoh0`, no mismatch). Only `hErr` (D3, list in `GzreadDcFin`) and `Inf` remain.

## Round 6: `hErr` discharged (`gzd_errRange`, from `GzStateInvBase.errRange`). Closed with no hypothesis
beyond `hi`: `gzdDecompSpecF0 h userExt hi`, `gzdFetchSpecF0 h userExt hi`.

## D5 (resolved by phase 2a)
`InflateMsgFresh` now states freshness without a pre-call premise, so `GzrInflatePostL = FrozenInflatePost`
(`gzd_inflatePostL_eq`, via `gzd_inflatePostL_of_frozen`). `gzdInflL` re-indexes the bundle's safe `inflate`
spec, and the callee environment `gzdSpecs` (`GzreadDcSpec`) takes `inflate` as a `FrozenCallSafeSpec`
(the strict mode uses `toTermSpec`, i.e. termination only under a read budget). Closed:
`gzdDecompSpecF h userExt hi hErr`, `gzdFetchSpecF h userExt hi hErr`.
-/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread

/-- D5 (after phase 2a): `GzrInflatePostL` follows from the frozen `FrozenInflatePost` unconditionally. -/
theorem gzd_inflatePostL_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hq : FrozenInflatePost prog gEnv m0 os0 m os args ret m' os') :
    GzrInflatePostL prog gEnv m0 os0 m os args ret m' os' := by
  refine ⟨hq, fun strmPtr rest mb hargs hm' => ?_⟩
  cases strmPtr with
  | ptr sb soff =>
    rcases hq.2 sb soff (.ptr mb 0) (by rw [hargs]; rfl) hm' with hold | ⟨b, _, e, hb, _⟩
    · exact Or.inr hold
    · cases e; exact Or.inl hb
  | _ => simp [readField?] at hm'

theorem gzd_inflatePostL_eq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    GzrInflatePostL prog gEnv m0 os0 = FrozenInflatePost prog gEnv m0 os0 := by
  funext m os args ret m' os'
  exact propext ⟨fun hL => hL.1, gzd_inflatePostL_of_frozen⟩

/-- A safe `inflate` spec against the frozen post, re-indexed to `GzrInflatePostL` (the posts are equal). -/
noncomputable def gzdInflL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (FrozenInflatePost prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0) :=
  { S with post_eq := S.post_eq.trans gzd_inflatePostL_eq.symm }

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- `gz_decomp` with `gz_avail` closed. -/
noncomputable def gzdDecompSpecG (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCoh h userExt (gzAvailSpecClosed h userExt) Inf hErr

/-- `gz_fetch` (lower agent's `gzFetchSpecCoh0`) instantiated with `gzdDecompSpecG`. -/
noncomputable def gzdFetchSpecG {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzFetchSpecCoh0 h userExt hi (gzdDecompSpecG h userExt Inf hErr)

end

/-- **`gz_decomp` closed, `inflate` from the bundle** (`FrozenInflateExportSpecs.inflate`, frozen post). -/
noncomputable def gzdDecompSpecF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecG h userExt (gzdInflL hi.inflate) hErr

/-- **`gz_fetch` closed, `inflate` from the bundle.** -/
noncomputable def gzdFetchSpecF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzdFetchSpecG h userExt (gzdInflL hi.inflate) hi hErr

/-- `hErr` from the gz invariant (`GzStateInvBase.errRange`, merged in the gz-side spec pass). -/
theorem gzd_errRange {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzdErrRange prog gEnv m0 os0 :=
  fun _ _ _ _ hp he => GzStateInvBase.errRange hp.2.1 he

/-- **`gz_decomp` closed, no hypothesis** beyond the `inflate` bundle `hi`. -/
noncomputable def gzdDecompSpecF0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecF h userExt hi gzd_errRange

/-- **`gz_fetch` closed, no hypothesis** beyond the `inflate` bundle `hi`. -/
noncomputable def gzdFetchSpecF0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzdFetchSpecF h userExt hi gzd_errRange

end Zlib.Proof.GzreadDc
