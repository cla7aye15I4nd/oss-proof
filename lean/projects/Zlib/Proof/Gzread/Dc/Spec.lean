import Zlib.Proof.Gzread.Dc.Loop

/-! # `gz_decomp`: the closed spec modulo the per-iteration VC (`Zlib.Proof.GzreadDcSpec`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The per-iteration obligation of `gz_decomp` in one mode, for every entry. -/
def GzdIterObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (strict : Bool) : Prop :=
  ∀ m os (gw gw' : GzWitness) had ob ooff, GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    os.readBudget.isSome = strict → gw'.gzBid = gw.gzBid → GzdEntry prog gEnv m0 os0 m os gw' had ob ooff →
    GzdIterVC prog strict (if strict then specs.toTermSpecs.toContracts else specs.toContracts) gEnv
      (if strict then gzdInvT prog gEnv m0 os0 else gzdInvS prog gEnv m0 os0)
      (if strict then gzdMeas prog.tags else fun _ => 0)
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os
        [.ptr gw.gzBid 0]) 1) (gzdS0 gw.gzBid had m os)

/-- The `gz_decomp` callee environment (as `gzrDecompSpecs`, with `inflate` given as a safe spec). -/
noncomputable def gzdSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_avail" => some A.spec
  | "inflate" => some Inf.spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | _ => none

/-- `gz_decomp` against the coherent post, for the callee environment `gzrDecompSpecs h userExt A Inf`,
from the two per-iteration obligations. -/
noncomputable def gzdDecompSpecCohI {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    (IS : GzdIterObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzdSpecs h userExt A Inf) false)
    (IT : GzdIterObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzdSpecs h userExt A Inf) true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohV h userExt (gzdSpecs h userExt A Inf) _ _ _ _
    (gzd_bodyVC_of_iter h (gzdSpecs h userExt A Inf)
      (fun m os gw gw' had ob ooff hp hb hg hE => IS m os gw gw' had ob ooff hp hb hg hE)
      (fun m os gw gw' had ob ooff hp hb hg hE => IT m os gw gw' had ob ooff hp hb hg hE))

/-- Frozen-typed corollary (`FrozenGzDecompPost`) via the lower agent's `frozenGzDecompPost_of_coh`. -/
theorem gzdDecompSpec_frozenPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzDecompPre prog gEnv m0 os0 m os args) (hq : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzDecompPost prog gEnv m0 os0 m os args ret m' os' :=
  frozenGzDecompPost_of_coh hp hq

end Zlib.Proof.GzreadDc
