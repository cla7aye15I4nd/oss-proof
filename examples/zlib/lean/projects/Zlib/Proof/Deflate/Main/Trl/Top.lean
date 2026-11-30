import Zlib.Proof.Deflate.Main.Trl.Rest

/-!
# `deflate()` trailer — top-level (`Zlib.Proof.DeflateMainTrlTop`)

`dmTrailer_of3`: the shared `DMTrailer` from
* `DMTrlPreExtra` (findings Z1–Z3: clauses the dispatch must add to `DMTrlPre`),
* `DMTrlGz8` (VC of the 8 gzip-trailer `put_byte`s),
* `DMTrlFin` (pure: `flush_pending` precondition after the trailer bytes and the final post).
The two early returns, the `wrap == 2` test, the zlib `putShortMSB` pair, the `flush_pending` call, the
`wrap = -wrap` write and the final `return` are proved.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dmTrailer_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hz : DMTrlPreExtra prog gEnv m0 os0)
    (h8 : DMTrlGz8 h userExt B) (hfin : DMTrlFin prog gEnv m0 os0) : DMTrailer h userExt B :=
  dmTrailer_of h userExt B hz (dmTrlWrite_of h userExt B h8 (dmTrlRest_of h userExt B hfin))

theorem dmTrailerC_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (h8 : DMTrlGz8 h userExt B) (hfin : DMTrlFin prog gEnv m0 os0) : DMTrailerC h userExt B :=
  dmTrailerC_of h userExt B (dmTrlWrite_of h userExt B h8 (dmTrlRest_of h userExt B hfin))

end Zlib.Proof.DeflateMainTrl
