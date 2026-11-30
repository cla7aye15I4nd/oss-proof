import Zlib.Proof.Deflate.Main.Gz.LoopX

/-!
# `deflate()` gzip header states — existential-annotation top theorem (`Zlib.Proof.DeflateMainGzTopE`)

`dmGzStatesE_proved2 : DMGzStatesE` (the shared `DMGzStates` with `∃ ann, eraseList ann = eraseList dmGzStmts ∧ …`).
Proved: GZIP, HCRC, the EXTRA/NAME/COMMENT status steps and `NULL` arms, the three copy-loop scaffolds
(annotation, invariant, measure, loop entry/exit), the loop tails of NAME and COMMENT (`HCRC_UPDATE`,
`gzindex = 0`). Open (named): Z7 `DMGzSymZero`; Z9 `DMGzIdx0 1`, `DMGzIdx0 2`; the EXTRA loop body and tail
(`DMGzXBody`, `DMGzXFin`); the NAME/COMMENT full-buffer branch (`DMGzFullStep 2/3`) and byte copy
(`DMGzRdPut 2/3`).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmGzStatesE_proved2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (hz1 : DMGzIdx0 prog gEnv m0 os0 1) (hz2 : DMGzIdx0 prog gEnv m0 os0 2)
    (xb : DMGzXBody h userExt B) (xf : DMGzXFin h userExt B)
    (f2 : DMGzFullStep h userExt B 2) (r2 : DMGzRdPut h userExt B 2)
    (f3 : DMGzFullStep h userExt B 3) (r3 : DMGzRdPut h userExt B 3) :
    DMGzStatesE h userExt B :=
  dmGzStatesE_proved h userExt B hz hz1 hz2 (dmGzIfThenE1_of h userExt B xb xf)
    (dmGzBodyStep_of h userExt B 2 f2 r2) (dmGzLoopFin2_of h userExt B)
    (dmGzBodyStep_of h userExt B 3 f3 r3) (dmGzLoopFin3_of h userExt B)

end Zlib.Proof.DeflateMainGz
