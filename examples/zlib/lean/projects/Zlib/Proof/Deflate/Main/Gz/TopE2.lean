import Zlib.Proof.Deflate.Main.Gz.LoopL

/-!
# `deflate()` gzip header states — existential-annotation top theorem, round 3 (`Zlib.Proof.DeflateMainGzTopE2`)

Hand-off. `dmGzStatesE_proved3 : DMGzStatesE` (shared `DMGzStates` with the annotation existential,
`dmGzStatesE_of_shared` gives the converse direction from the frozen form). Proved: GZIP, HCRC, all three
status steps and `NULL` arms; for EXTRA/NAME/COMMENT the loop annotation (`dmgCfg`: copy loop `L`,
`HCRC_UPDATE` trivial), invariant, measure, decls, loop entry/exit; NAME/COMMENT loop tails
(`dmGzLoopFin2_of`, `dmGzLoopFin3_of`) and byte copy (`dmGzRdPut_of`). Open, named:
* `DMGzSymZero` (Z7): `sym_next = 0` at `DMGzPre`.
* `DMGzIdx0 1`, `DMGzIdx0 2` (Z9): `gzindex = 0` at EXTRA (NAME) entry when `extra` (`name`) is `NULL`.
* `DMGzFullStep 2/3`: NAME/COMMENT full-buffer branch (`HCRC_UPDATE`, `flush_pending`, return).
* `DMGzXBody`, `DMGzXFin`: EXTRA loop body (memcpy chunk, flush, return) and tail (memcpy, `HCRC_UPDATE`).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmGzStatesE_proved3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (hz1 : DMGzIdx0 prog gEnv m0 os0 1) (hz2 : DMGzIdx0 prog gEnv m0 os0 2)
    (xb : DMGzXBody h userExt B) (xf : DMGzXFin h userExt B)
    (f2 : DMGzFullStep h userExt B 2) (f3 : DMGzFullStep h userExt B 3) :
    DMGzStatesE h userExt B :=
  dmGzStatesE_proved2 h userExt B hz hz1 hz2 xb xf f2 (dmGzRdPut_of h userExt B 2 (by decide) (by decide))
    f3 (dmGzRdPut_of h userExt B 3 (by decide) (by decide))

end Zlib.Proof.DeflateMainGz
