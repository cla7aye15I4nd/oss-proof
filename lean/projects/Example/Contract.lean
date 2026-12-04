import C99.Spec

/-!
# Contract Vocabulary for the Example Project (`Example.Contract`)

The shared vocabulary `C99.Spec` (`Readable`, `Writable`, `FramePreserved`, ...) covers
safety. This file adds the one functional predicate the example's contracts use.
-/

namespace Example.Spec

open C99 Machine

/-- The `n` bytes at `p` in `m` all hold the byte `v`. -/
def Filled (m : Mem) (p : Val) (n : UInt64) (v : UInt8) : Prop :=
  ∃ b off blk origin, p = .ptr b off origin ∧ m.blocks b = some blk ∧
    ∀ i < n.toNat, blk.bytes (off.toInt.toNat + i) = .byte v

end Example.Spec
