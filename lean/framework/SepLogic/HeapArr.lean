import SepLogic.Arr
import SepLogic.Bytes
import SepLogic.LibcSpecs

/-!
# Heap Blocks as Arrays (`SepLogic.HeapArr`)

The allocator hands out and takes back whole blocks whose contents are not tracked
(`heapBlock`). A block that `malloc` returned becomes an owned array of one-byte integers
with no element initialised (`heapBlock_arr_bytes`); an owned heap array is given back to
`free` as the block it is (`arr_heapBlock`).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- An owned heap array is, for the allocator, a heap block: it can be freed. -/
theorem arr_heapBlock {tags : TypeEnv} {b : BlockId} {el : CTy} {len : Nat}
    {vals : Nat → Option Val} {h : PMem} (hs : arr tags .heap b el len vals h) :
    ∃ sz, heapBlock b sz h := by
  obtain ⟨blk, rfl, _, hperm, hkind, _⟩ := hs
  exact ⟨blk.size, blk, rfl, hkind, hperm, rfl⟩

/-- A heap block of `sz` bytes is an owned array of `len ≤ sz` one-byte integers, none of
them initialised. -/
theorem heapBlock_arr_bytes {tags : TypeEnv} {b : BlockId} {el : CTy} {k : IntKind} {sz len : Nat}
    {h : PMem} (hby : ByteTy el k) (hlen : len ≤ sz) (hs : heapBlock b sz h) :
    arr tags .heap b el len (fun _ => none) h := by
  obtain ⟨blk, rfl, hkind, hperm, hsize⟩ := hs
  have hal : alignofTy tags el = 1 := by
    rw [alignofTy_scalar tags hby.1]
    exact hby.2
  refine ⟨blk, rfl, ?_, hperm, hkind, ?_, ?_⟩
  · rw [ByteTy.sizeof tags hby, hsize]; omega
  · rw [hal]; exact Nat.mod_one _
  · intro i x _ hx
    cases hx

end C99.Logic
