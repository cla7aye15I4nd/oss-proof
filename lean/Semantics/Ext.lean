import Semantics.Mem

/-!
# Abstract External-Call Interface (`Semantics.Ext`)

Minimal TCB boundary separating pure C11 operational semantics (`Semantics.Step`)
from platform-specific C library / POSIX models (`Libc/`), plus the `Oracle` that resolves
the nondeterminism of a step. Contains ZERO libc function specifications and ZERO OS/ABI
magic constants.
-/

namespace Semantics

/-- Minimal abstract OS state threaded through external calls. -/
structure OSState where
  errnoBlk : BlockId
  openFds : List Int32 := [0, 1, 2]
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of an external function call. -/
inductive ExtOutcome where
  | ok (ret : Val) (m' : Mem) (os' : OSState)
  | ub
  | exit (code : Int) -- the call ends the program with this status (`exit`, `abort`)

/-- Resolution of the nondeterminism of one step: everything C leaves to the implementation or the
environment. `Safe` quantifies over every oracle; an executor fixes one per step. -/
structure Oracle where
  /-- Base address proposed for the `i`-th block the step allocates. -/
  base : Nat → UInt64 := fun _ => 0
  /-- The environment makes the call fail (out of memory, I/O error). -/
  fail : Bool := false
  /-- Integer chosen by the environment (descriptor, byte count, sign of a comparison). -/
  num : Int := 0
  /-- Bytes produced by the environment (`read`, formatted output). -/
  bytes : List UInt8 := []
  /-- Function symbol chosen by the environment (previous signal handler). -/
  sym : Core.SymRef := ⟨none, ""⟩

/-- Executable external-call handler (instantiated by `Libc.call` or a custom model). -/
abbrev ExtFn := Oracle → String → List Val → Mem → OSState → ExtOutcome

end Semantics
