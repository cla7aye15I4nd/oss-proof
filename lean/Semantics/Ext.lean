import Semantics.Mem

/-!
# Abstract External-Call Interface (`Semantics.Ext`)

Minimal TCB boundary separating pure C11 operational semantics (`Semantics.Step`)
from platform-specific C library / POSIX models (`Libc/`). Contains ZERO libc
function specifications and ZERO OS/ABI magic constants.
-/

namespace Semantics

/-- Semantic configuration policy (explicit, auditable, no hidden global hacks). -/
structure SemPolicy where
  /-- ISO C2y (WG14 N3322): allow `NULL + 0`, `NULL - NULL == 0`, and zero-length `memcpy`/`memset`/etc. -/
  allowC2yZeroLen : Bool := true
  /-- Require both operands of pointer `==`/`!=` to be live or null. -/
  strictPtrEqLiveness : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Minimal abstract OS state threaded through external calls. -/
structure OSState where
  errnoBlk : BlockId
  openFds : List Int32 := [0, 1, 2]
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of an external function call. -/
inductive ExtOutcome where
  | ok (ret : Val) (m' : Mem) (os' : OSState)
  | ub

/-- Abstract external call handler relation (instantiated by `Libc.ExtStep` or a custom spec). -/
abbrev ExtHandler := SemPolicy → String → List Val → Mem → OSState → ExtOutcome → Prop

end Semantics
