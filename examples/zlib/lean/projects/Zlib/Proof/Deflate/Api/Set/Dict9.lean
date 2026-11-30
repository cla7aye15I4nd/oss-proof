import Zlib.Proof.Deflate.Api.Set.Dict8

/-!
# `deflateSetDictionary`: wrapper through the first `fill_window` (`Zlib.Proof.DeflateApiSetDict9`)

Guard, `adler32`/`wrap = 0`, the oversize branch with `CLEAR_HASH`, the save/redirect of
`next_in`/`avail_in` and the `fill_window(s)` call (against `fillWindowSpecStrong`) are proved.
Remaining named hypotheses:
* `SDWinInv`: `FillWindowPre` holds at the call;
* `SDRest4Seg`: the `while (s->lookahead >= MIN_MATCH)` insert loop, the second `fill_window`, and the tail
  (restore `next_in`/`avail_in`, `strstart`/`block_start`/`insert`/`lookahead` updates, `return Z_OK`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

variable {L1 L2 : LoopAnn}

theorem deflateSetDictionary_safe_of_rest4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hwin : SDWinInv h userExt) (hr4 : SDRest4Seg h userExt L1 L2) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_rest3' h (sdRest3Seg_of h userExt hwin hr4)

end Zlib.Proof.DeflateApi
