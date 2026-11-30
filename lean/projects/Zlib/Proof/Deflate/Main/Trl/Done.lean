import Zlib.Proof.Deflate.Main.Trl.Gz8

/-!
# `deflate()` trailer — `DMTrailer` proved (`Zlib.Proof.DeflateMainTrlDone`)

No remaining hypotheses: Z1–Z3 are clauses of the shared `DMTrlPre` (`dmt_preExtra`), the gzip trailer bytes
are `dmtTrlGz8_of`, the pure tail is `dmTrlFin_of`.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dmTrailer_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMTrailer h userExt B :=
  dmTrailer_of3 h userExt B (dmt_preExtra prog gEnv m0 os0) (dmtTrlGz8_of h userExt B) (dmTrlFin_of h)

end Zlib.Proof.DeflateMainTrl
