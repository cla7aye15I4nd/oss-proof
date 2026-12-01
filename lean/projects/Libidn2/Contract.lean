import C99.Spec

namespace Libidn2.Spec

open Machine

/-- `idn2_free` accepts a null pointer or the start of a live heap allocation. -/
def Freeable (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap

/-- Calling `idn2_free(ptr)` leaves memory unchanged on null, and deallocates the heap
block while leaving all other blocks unchanged on a heap pointer. -/
def Released (m m' : Mem) (p : Val) : Prop :=
  (p = .null → ∀ b, m'.blocks b = m.blocks b) ∧
  ∀ b, p = .ptr b 0 → m'.blocks b = none ∧ ∀ k, k ≠ b → m'.blocks k = m.blocks k

end Libidn2.Spec
