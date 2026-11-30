import Zlib.Proof.Deflate.Main.Gz.NullF
import Zlib.Proof.Deflate.Main.Gz.Top

/-!
# `deflate()` gzip header states — round-2 top level (`Zlib.Proof.DeflateMainGzTop2`)

Proved blocks: GZIP_STATE with `gzhead == NULL` (`dmGzCrc_of`, `dmGzMagic_of`, `dmGzNullBytes_of`,
`dmGzNullFin_of`) and HCRC_STATE (`dmGzIfVC4_of`, `dmGzHThen_of`, `dmGzHcrcFin_of`).

* `dmGzStatesC_of2`: `DMGzStatesC` from the remaining hypotheses: `DMGzNullElse` (GZIP_STATE with a header),
  `DMGzIfVC i` / `DMGzStStep i` for EXTRA (1), NAME (2), COMMENT (3).
* `dmGzStates_of2`: the shared `DMGzStates`, additionally from `DMGzSymZero` (finding Z7: `DMGzPre` does not
  carry `sym_next = 0`).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dmGzStatesC_of2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hne : DMGzNullElse h userExt B)
    (if1 : DMGzIfVC h userExt B 1) (st1 : DMGzStStep prog gEnv m0 os0 1)
    (if2 : DMGzIfVC h userExt B 2) (st2 : DMGzStStep prog gEnv m0 os0 2)
    (if3 : DMGzIfVC h userExt B 3) (st3 : DMGzStStep prog gEnv m0 os0 3) :
    DMGzStatesC h userExt B :=
  dmGzStatesC_of_parts h userExt B (dmGzCrc_of h userExt B) (dmGzNullBytes_of h userExt B) (dmGzNullFin_of h)
    hne if1 st1 if2 st2 if3 st3 (dmGzIfVC4_of h userExt B (dmGzHThen_of h userExt B)) (dmGzHcrcFin_of h)

/-- Named hypothesis (finding Z7): at the gzip-state entry no symbols are buffered. -/
def DMGzSymZero (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m3 mm os sb soff flush dw lf, DMGzPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0

theorem dmGzStates_of_C {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hc : DMGzStatesC h userExt B)
    (hz : DMGzSymZero prog gEnv m0 os0) : DMGzStates h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp
  exact hc m mc m3 os sb soff flush st lf dw
    ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ mm
    ⟨hp, fun _ _ _ => hz _ _ _ _ _ _ _ _ hp⟩

theorem dmGzStates_of2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMGzSymZero prog gEnv m0 os0)
    (hne : DMGzNullElse h userExt B)
    (if1 : DMGzIfVC h userExt B 1) (st1 : DMGzStStep prog gEnv m0 os0 1)
    (if2 : DMGzIfVC h userExt B 2) (st2 : DMGzStStep prog gEnv m0 os0 2)
    (if3 : DMGzIfVC h userExt B 3) (st3 : DMGzStStep prog gEnv m0 os0 3) :
    DMGzStates h userExt B :=
  dmGzStates_of_C h userExt B (dmGzStatesC_of2 h userExt B hne if1 st1 if2 st2 if3 st3) hz

end Zlib.Proof.DeflateMainGz
