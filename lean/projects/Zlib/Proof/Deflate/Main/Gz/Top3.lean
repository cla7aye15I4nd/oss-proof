import Zlib.Proof.Deflate.Main.Gz.ElseF

/-!
# `deflate()` gzip header states — top level after the GZIP_STATE block (`Zlib.Proof.DeflateMainGzTop3`)

Fully proved blocks: GZIP_STATE (both `gzhead` branches) and HCRC_STATE. Open: EXTRA (1), NAME (2), COMMENT (3)
as `DMGzIfVC i` / `DMGzStStep i`.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmGzStatesC_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (if1 : DMGzIfVC h userExt B 1) (st1 : DMGzStStep prog gEnv m0 os0 1)
    (if2 : DMGzIfVC h userExt B 2) (st2 : DMGzStStep prog gEnv m0 os0 2)
    (if3 : DMGzIfVC h userExt B 3) (st3 : DMGzStStep prog gEnv m0 os0 3) :
    DMGzStatesC h userExt B :=
  dmGzStatesC_of2 h userExt B (dmGzNullElse_of h userExt B (dmGzElseFin_of h)) if1 st1 if2 st2 if3 st3

theorem dmGzStates_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (if1 : DMGzIfVC h userExt B 1) (st1 : DMGzStStep prog gEnv m0 os0 1)
    (if2 : DMGzIfVC h userExt B 2) (st2 : DMGzStStep prog gEnv m0 os0 2)
    (if3 : DMGzIfVC h userExt B 3) (st3 : DMGzStStep prog gEnv m0 os0 3) :
    DMGzStates h userExt B :=
  dmGzStates_of_C h userExt B (dmGzStatesC_of3 h userExt B if1 st1 if2 st2 if3 st3) hz

end Zlib.Proof.DeflateMainGz
