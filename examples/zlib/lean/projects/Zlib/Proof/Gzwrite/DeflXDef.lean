import Zlib.Proof.Deflate.Main.Spec

/-! # The `deflate` post `gz_comp` consumes (`Zlib.Proof.GzwriteDeflXDef`)

`GzwDeflPostX`: `DeflatePostW` plus the frozen `DeflateLastFlushOut` (termination measure) and the entry-check
clause `GzwDeflFinPre` (loop exit).  Obtained from `DeflatePostW` and the named facts `GzwLFOHyp` / `GzwFinHyp`, or
from the frozen `FrozenDeflatePost` (`= DeflatePostWF`) and `GzwFinHyp` only (`GzwriteDeflXConv`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-- The `deflate` entry check `status == FINISH_STATE && flush != Z_FINISH → Z_STREAM_ERROR`, as a post clause:
a call with `flush ≠ Z_FINISH` that does not return `Z_STREAM_ERROR` was not entered in `FINISH_STATE`.  (The
frozen `DeflateNotFinishState` states the post-state; `gz_comp`'s loop exit needs the entry state, for the
`deflate` post's drain clause.) -/
def GzwDeflFinPre (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) (ret : Val) : Prop :=
  ∀ sb soff (flush r : BitVec 32) dw, args = [.ptr sb soff, .int .i32 flush] → ret = .int .i32 r →
    r ≠ BitVec.ofInt 32 (-2) → flush.toInt ≠ 4 → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666

def GzwDeflPostX (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePostW prog gEnv m0 os0 m os args ret m' os' ∧
  DeflateMain.DeflateLastFlushOut prog gEnv m args ret m' ∧ GzwDeflFinPre prog gEnv m args ret

end Zlib.Proof
