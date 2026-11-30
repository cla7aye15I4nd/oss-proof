import Zlib.Proof.Deflate.Reset.Flush
import Zlib.Proof.Deflate.Reset.Basic
import Zlib.Proof.Trees.Core
import Zlib.Proof.Deflate.StateInit

/-!
# `deflate()` — locally corrected post (`Zlib.Proof.DeflateMainPostC`)

Correction 12: the frozen `DeflatePost` "no output progress ⇒ all input consumed" clause is guarded by
`flush ≠ Z_FINISH ∨ status ≠ FINISH_STATE`; it is false for `status == FINISH_STATE`, `avail_in != 0`,
`flush != Z_FINISH` (the `FINISH_STATE` check returns `Z_BUF_ERROR` without consuming input).
`DeflatePostC` / `FrozenDeflatePostC` are verbatim copies with the guard `status ≠ FINISH_STATE` alone;
`FrozenDeflatePost.toC` shows the corrected post is implied by the frozen one.

Correction 15: the frozen "`r = Z_OK` ⇒ progress" clause is false for `Z_NO_FLUSH` with `avail_in = 0`
(e.g. `last_flush = -1`, `lookahead > 0`: `deflate_slow` returns `need_more` without output, `deflate`
returns `Z_OK`); `DeflatePostC` guards it with `0 < availIn ∨ flush ≠ Z_NO_FLUSH`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec



theorem FrozenDeflatePost.toC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hpo : FrozenDeflatePost prog gEnv m0 os0 m os args ret m' os') :
    FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' := hpo.1.1

end Zlib.Proof
