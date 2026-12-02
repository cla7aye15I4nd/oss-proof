import Machine.Int

/-! x86-64 System V layout and integer representations of C bit-fields. -/

namespace C99

def alignUp (off align : Nat) : Nat :=
  if align ≤ 1 then off else ((off + align - 1) / align) * align

/-- The bit at which a struct member starts, given the bit `bo` after the members before it
(x86-64 SysV). An ordinary member (`none`) starts at the next byte aligned for it. A bit-field of
width `w` continues at `bo` unless it would then cross a boundary of its declared type (size `fsz`,
alignment `fa`); width 0 only aligns. -/
def memberBit (bo fsz fa : Nat) : Option Nat → Nat
  | some (w + 1) => if bo % (8 * fa) + (w + 1) ≤ 8 * fsz then bo else 8 * alignUp ((bo + 7) / 8) fa
  | _ => 8 * alignUp ((bo + 7) / 8) fa

/-- Read the low-width field starting at `shift` in little-endian storage. -/
def fieldBits (raw width shift : Nat) := (raw >>> shift) % 2 ^ width

/-- Replace precisely the selected bits of initialized storage. -/
def replaceFieldBits (raw width shift value : Nat) :=
  raw - (fieldBits raw width shift <<< shift) + ((value % 2 ^ width) <<< shift)

end C99
