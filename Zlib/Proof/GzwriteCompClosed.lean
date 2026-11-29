import Zlib.Proof.GzwriteCompCorrupt
import Zlib.Proof.GzwriteInitCohWr
import Zlib.Proof.GzwriteCompPostC2W

/-! # The `gz_comp`-dependent interface specs (`Zlib.Proof.GzwriteCompClosed`)

`gzCompSpecCl`, `gzZeroSpecCl`, `gzVacateSpecCl`: against the `deflate`-family specs, the two `deflate` facts, and
the one remaining `gz_comp` obligation `HF` (the pending-output block, segments a+b). -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

noncomputable def gzCompSpecCl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec11 h userExt hInit2 D R hLFO hFin HF

noncomputable def gzZeroSpecCl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwriteWr.GzZeroPostC prog gEnv m0 os0) :=
  gzZeroSpecCWr h userExt (gzInitSpecCWr h userExt hInit2) (gzCompSpecCl h userExt hInit2 D R hLFO hFin HF)

noncomputable def gzVacateSpecCl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpecC h userExt (gzCompSpecCl h userExt hInit2 D R hLFO hFin HF)

/-- `gz_comp` against the upper layer's `GzCompPostC2`: additionally the `size = 0` coherence `HI`. -/
noncomputable def gzCompSpecC2Cl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HI : GzwCompInitCohHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0) :=
  (gzCompSpecCl h userExt hInit2 D R hLFO hFin HF).weakenPost
    (fun _ _ _ _ _ _ hp hpo => ⟨hpo, HI _ _ _ _ _ _ hp hpo⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_compPostC2_drop ⟨h1, h2, h3, h4, h5⟩
      (gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp hpo)

end Zlib.Proof.Gzwrite
