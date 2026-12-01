import C99.Spec

namespace Brotli.Spec
open Machine

/-- A default allocator result transfers one fresh heap allocation to the caller. -/
def Allocation (m m' : Mem) (size : UInt64) (ret : Val) : Prop :=
  (ret = .null ∧ ∀ b, m'.blocks b = m.blocks b) ∨
  ∃ b blk, ret = .ptr b 0 ∧ m.blocks b = none ∧ m'.blocks b = some blk ∧
    blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = size.toNat ∧
    blk.align = 16 ∧ (∀ k, k ≠ b → m'.blocks k = m.blocks k)

/-- The default free callback accepts null or the start of a live heap allocation. -/
def Freeable (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap

def Released (m m' : Mem) (p : Val) : Prop :=
  (p = .null → ∀ b, m'.blocks b = m.blocks b) ∧
  ∀ b, p = .ptr b 0 → m'.blocks b = none ∧ ∀ k, k ≠ b → m'.blocks k = m.blocks k

end Brotli.Spec
