import Zlib.Proof.Deflate.Main.SafeW2
import Zlib.Proof.Deflate.Main.SemTop

/-!
# `deflate()` — top-level theorems through the operational segment glue (`Zlib.Proof.DeflateMainSafeW3`)

Z10 resolved: the gzip header states, the dispatch and the trailer are taken with their annotation existential
(`DeflateMainGz.DMGzStatesE`, `DMDispatchE`, `DMTrailerE`); the chain above them is operational
(`DeflateMainSemChain`, `DeflateMainSemTop`), and the `FrozenCallSpec` comes from the body obligation
(`deflateMainSpecWS`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain Zlib.Proof.DeflateMainTrl

/-- The body obligation of `deflate` against `DeflatePreW` / `DeflatePostWFT`. -/
theorem dmBodyWFTE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B) :
    DMBodyObl prog (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0)
      (DeflatePostWFT prog gEnv m0 os0) :=
  dmBodyObl_of h userExt B
      (dm1TailS_of h userExt B (dmErr_of_zErrmsg h userExt B)
        (dm2TailS_of h userExt B (dm3TailS_of h userExt B
          (dm3Tail'S_of_rebase h userExt B
            (dm3Tail'S_of h userExt B (dmLeadThen_of h userExt B (dmLeadRet_of h userExt B (dmRetPost_of h)))
              (dmLeadElse_of h userExt B (dmLeadRank_of h userExt B (dmRankErr_of h userExt B)))
              (dm4TailS_of h userExt B (dmFinishErr_of h userExt B (dmFinErrFlushed_of h userExt B))
                (dm5TailS_of h userExt B
                  (dm6TailS_of h userExt B (dmMidOf5_of h (dmMidOf5Fl_of h))
                    (dmInitBlk_of h userExt B (dmInitRest_of h userExt B (dmPsmPre_of h)
                      (dmInitRest2_of h userExt B (dmInitRest3_of h userExt B (dmInitSem_of h
                        (dmInitSemR_of h (dmInitExits_of h (dmInitExits2_of h (dmInitExitsB_proved h)))))))))
                    (dm7TailS_of_parts h userExt B hgz hdisp
                      (dmTrailerE_of h userExt B (dmTrailer_proved h userExt B)))))))))))

/-- `deflate` against `DeflatePreW` / `DeflatePostWFT` with segment-chosen annotations. -/
noncomputable def deflateSpecWE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DeflateMainGz.DMGzStatesE h userExt B) (hdisp : DMDispatchE h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateMainSpecWS h userExt B (dm_frameW prog gEnv m0 os0) dm_mono dm_xmono (dmBodyWFTE h userExt B hgz hdisp)

end Zlib.Proof
