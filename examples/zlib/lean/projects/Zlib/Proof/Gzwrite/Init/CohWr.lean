import Zlib.Proof.Gzwrite.Wr.Base
import Zlib.Proof.Gzwrite.Init.DeflOk
import Zlib.Proof.Gzwrite.Zero.Body

/-! # `gz_init` against the upper layer's coherent post (`Zlib.Proof.GzwriteInitCohWr`)

`gzInitSpecCWr` is `gzInitSpecC` re-stated against `GzwriteWr.GzInitPostC` (which additionally names
`gw'.gzBid = gw.gzBid`, a conjunct of the frozen step). -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzw_initPostCWr_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m' os') :
    GzwriteWr.GzInitPostC prog gEnv m0 os0 m os args rv m' os' :=
  ⟨hpo.1, fun gwX ha hX => let ⟨gw', F⟩ := hpo.2 gwX ha hX; ⟨gw', F.1.2.2.2.1, F⟩⟩

theorem gzw_initPostCWr_to {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : GzwriteWr.GzInitPostC prog gEnv m0 os0 m os args rv m' os') :
    FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m' os' :=
  ⟨hpo.1, fun gwX ha hX => let ⟨gw', _, F⟩ := hpo.2 gwX ha hX; ⟨gw', F⟩⟩

/-- **`gz_init`, closed, against `GzwriteWr.GzInitPostC`** (frozen `deflateInit2_` spec parameter only). -/
noncomputable def gzInitSpecCWr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (GzwriteWr.GzInitPostC prog gEnv m0 os0) :=
  (gzInitSpecC h userExt hInit2).weakenPost (fun _ _ _ _ _ _ _ hpo => gzw_initPostCWr_of ⟨hpo.1, hpo.2.1⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_initPostCWr_of (gzw_frozenInitPostC0_drop ⟨h1, h2, h3, h4, h5⟩
      (frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp (gzw_initPostCWr_to hpo)))

theorem gzw_zeroPostC_eq_wr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    GzwZeroPostC prog gEnv m0 os0 = GzwriteWr.GzZeroPostC prog gEnv m0 os0 := by
  unfold GzwZeroPostC GzwriteWr.GzZeroPostC; rfl

/-- **`gz_zero`, closed, against `GzwriteWr.GzZeroPostC`** (coherent step + `avail_in = 0` on success), from the
coherent `gz_init` spec and the coherent `gz_comp` spec. -/
noncomputable def gzZeroSpecCWr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (GzwriteWr.GzInitPostC prog gEnv m0 os0))
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwriteWr.GzZeroPostC prog gEnv m0 os0) :=
  let I' : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC0 prog gEnv m0 os0) :=
    I.weakenPost (fun _ _ _ _ _ _ _ hpo => gzw_initPostCWr_to hpo)
      (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
      (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_frozenInitPostC0_drop ⟨h1, h2, h3, h4, h5⟩
        (frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp hpo)
  let S := gzZeroSpecC h userExt I' C
  { S with post_eq := S.post_eq.trans gzw_zeroPostC_eq_wr }

end Zlib.Proof.Gzwrite
