import Zlib.Proof.DeflateMainPending
import Zlib.Proof.DeflateMainLift

/-!
# `deflate()` — re-basing the continuation onto the post-`last_flush` memory (`Zlib.Proof.DeflateMainRebase`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm3Tail'_of_rebase {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3Tail3 h userExt B) : DM3Tail' h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  subst hdw
  refine vcStmtListGen_mono ?_
    (ht m mc m3 os sb soff flush dw.stBid lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw rfl hinv hinv3)
  refine ⟨fun s hs => ?_, fun _ hs => hs, fun _ hs => hs, fun v m' os' hs => ?_, fun _ _ hs => hs⟩
  · exact frozenDeflatePost_lift_lf h hpre hmu hmut hinv hinv3 hrd hs
  · exact frozenDeflatePost_lift_lf h hpre hmu hmut hinv hinv3 hrd hs

end Zlib.Proof
