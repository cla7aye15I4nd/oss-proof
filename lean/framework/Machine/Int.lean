/-!
# Fixed-Width Integers (`Machine.Int`)

The integer kinds of the LP64 machine: width, signedness, range. Used by memory encoding,
by values, and by every language on this machine.
-/

namespace Machine

/-- Fixed-width integer kinds on LP64. -/
inductive IntKind where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64
  deriving DecidableEq, Repr, Inhabited

namespace IntKind

def bits : IntKind → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

def bytes (k : IntKind) : Nat := k.bits / 8

def signed : IntKind → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

def align (k : IntKind) : Nat := k.bytes

def minVal (k : IntKind) : Int :=
  if k.signed then -(2 ^ (k.bits - 1) : Int) else 0

def maxVal (k : IntKind) : Int :=
  if k.signed then (2 ^ (k.bits - 1) : Int) - 1 else (2 ^ k.bits : Int) - 1

def inRange (k : IntKind) (v : Int) : Bool :=
  k.minVal ≤ v && v ≤ k.maxVal

end IntKind

end Machine
