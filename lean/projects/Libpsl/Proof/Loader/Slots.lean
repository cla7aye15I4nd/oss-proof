import C99.Spec
import C99.Proof.Mem
import Libpsl.Contract
import Libpsl.Proof.Loader.SlotWrite

/-!
# Slot Invariant for `suffix_merge_duplicates`

The C loop compacts `v->entry` in place. Slots before `v->cur` are live entries, slots
at or after the cursor are still pending entries, and the interval between the retained
prefix and cursor can contain pointers that the loop has already freed. This module records
that invariant and proves the two cursor transitions used by the source loop.
-/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Spec

/-- Freeing one heap allocation leaves every other allocation unchanged. -/
theorem blocks_eq_of_free_ne {m m' : Mem} {freed b : BlockId}
    (hfree : m.free freed = some m') (hne : b ≠ freed) :
    m'.blocks b = m.blocks b := by
  unfold Mem.free at hfree
  cases hblk : m.blocks freed with
  | none => simp [hblk] at hfree
  | some blk =>
    by_cases hheap : blk.kind == .heap
    · simp [hblk, hheap] at hfree
      cases hfree
      by_cases heq : b = freed
      · exact (hne heq).elim
      · simp [heq]
    · simp [hblk, hheap] at hfree

/-- A scalar read depends only on the block it reads. -/
theorem readVal_blocks_eq {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} (hblock : m'.blocks b = m.blocks b) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty := by
  unfold Sem.readVal
  simp [Mem.readBytes, hblock]

/-- Reads from an allocation other than the one released by `free` are preserved. -/
theorem readVal_free_preserved {tags : TypeEnv} {m m' : Mem} {freed b : BlockId}
    {off : Int64} {ty : CTy} (hfree : m.free freed = some m') (hne : b ≠ freed) :
    Sem.readVal tags m' b off ty = Sem.readVal tags m b off ty :=
  readVal_blocks_eq (blocks_eq_of_free_ne hfree hne)

/-- A vector slot read is preserved when the freed object is disjoint from its array. -/
theorem vectorSlot_free_preserved {tags : TypeEnv} {m m' : Mem} {freed b : BlockId}
    {off : Int64} {i : Nat} (hfree : m.free freed = some m') (hne : b ≠ freed) :
    Libpsl.Contract.vectorSlot? tags m' (.ptr b off) i =
      Libpsl.Contract.vectorSlot? tags m (.ptr b off) i := by
  unfold Libpsl.Contract.vectorSlot?
  exact readVal_free_preserved hfree hne

theorem field_blocks_eq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {name : String} (block : m'.blocks b = m.blocks b) :
    Libpsl.Contract.field? tags m' (.ptr b off) ty name =
    Libpsl.Contract.field? tags m (.ptr b off) ty name := by
  unfold Libpsl.Contract.field?
  simp [readVal_blocks_eq block]

theorem natField_blocks_eq {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {name : String} (block : m'.blocks b = m.blocks b) :
    Libpsl.Contract.natField? tags m' (.ptr b off) ty name =
    Libpsl.Contract.natField? tags m (.ptr b off) ty name := by
  unfold Libpsl.Contract.natField?
  rw [field_blocks_eq block]

/-- A field read from an unrelated object survives releasing another block. -/
theorem field_free_preserved {tags : TypeEnv} {m m' : Mem} {freed b : BlockId}
    {off : Int64} {ty : CTy} {name : String}
    (hfree : m.free freed = some m') (hne : b ≠ freed) :
    Libpsl.Contract.field? tags m' (.ptr b off) ty name =
      Libpsl.Contract.field? tags m (.ptr b off) ty name := by
  exact field_blocks_eq (blocks_eq_of_free_ne hfree hne)

/-- An unsigned integer field read is also stable across a disjoint free. -/
theorem natField_free_preserved {tags : TypeEnv} {m m' : Mem} {freed b : BlockId}
    {off : Int64} {ty : CTy} {name : String}
    (hfree : m.free freed = some m') (hne : b ≠ freed) :
    Libpsl.Contract.natField? tags m' (.ptr b off) ty name =
      Libpsl.Contract.natField? tags m (.ptr b off) ty name := by
  exact natField_blocks_eq (blocks_eq_of_free_ne hfree hne)

/-- The live fields used by `suffix_compare` and the flag merge, tied to a real heap
allocation. The loader sets the label pointer to the start of its inline buffer. -/
structure MergeEntry where
  object : BlockId
  length : Nat
  nlabels : Nat
  flags : BitVec 8
  label : Val

def MergeEntry.Live (tags : TypeEnv) (m : Mem) (r : MergeEntry) : Prop :=
  Libpsl.Contract.heapObjectBounds tags m (.ptr r.object 0) Libpsl.Contract.entryTy ∧
  r.label.address? = some (r.object, 0) ∧
  Libpsl.Contract.field? tags m (.ptr r.object 0) Libpsl.Contract.entryTy "label" = some r.label ∧
  Libpsl.Contract.natField? tags m (.ptr r.object 0) Libpsl.Contract.entryTy "length" = some r.length ∧
  Libpsl.Contract.natField? tags m (.ptr r.object 0) Libpsl.Contract.entryTy "nlabels" = some r.nlabels ∧
  Libpsl.Contract.field? tags m (.ptr r.object 0) Libpsl.Contract.entryTy "flags" = some (.int .u8 r.flags) ∧
  Readable m r.label (r.length + 1)

/-- All reads of a loaded entry, including its inline label, depend on its allocation. -/
theorem MergeEntry.live_of_blocks_eq {tags : TypeEnv} {m m' : Mem}
    {r : MergeEntry} (hlive : r.Live tags m) (block : m'.blocks r.object = m.blocks r.object) : r.Live tags m' := by
  rcases hlive with ⟨hobj, hlabel, hlabelField, hlength, hnlabels, hflags, hread⟩
  unfold MergeEntry.Live
  refine ⟨?_, hlabel, field_blocks_eq block ▸ hlabelField,
    natField_blocks_eq block ▸ hlength,
    natField_blocks_eq block ▸ hnlabels,
    field_blocks_eq block ▸ hflags, ?_⟩
  · rcases hobj with ⟨b, blk, hp, hb, hkind, hbound, halign⟩
    injection hp with hbid hoff
    subst b
    exact ⟨r.object, blk, rfl, block.trans hb,
      hkind, hbound, halign⟩
  · rcases hread with ⟨b, off, blk, origin, hp, hb, hbound, hcover, hbytes⟩
    rw [hp] at hlabel
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlabel : (b, off) = (r.object, 0)).symm
    exact ⟨r.object, 0, blk, origin, hp, block.trans hb, hbound, hcover, hbytes⟩

theorem MergeEntry.live_free_preserved {tags : TypeEnv} {m m' : Mem} {freed : BlockId}
    {r : MergeEntry} (hlive : r.Live tags m) (hfree : m.free freed = some m')
    (hne : r.object ≠ freed) : r.Live tags m' :=
  MergeEntry.live_of_blocks_eq hlive (blocks_eq_of_free_ne hfree hne)

/-- Stable vector header and array allocation during the merge loop. `cur` keeps its
original value until the loop exits, while slots between `kept.length` and `it` may
refer to entries already released by `free`. -/
structure MergeHeader (tags : TypeEnv) (m : Mem) where
  vector : BlockId
  storage : BlockId
  capacity : Nat
  count : Nat
  object : ∃ blk, m.blocks vector = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
    Mem.inBounds blk 0 (sizeofTy tags Libpsl.Contract.vectorTy) = true ∧
    Mem.isAligned blk 0 (alignofTy tags Libpsl.Contract.vectorTy) = true
  entryField : Libpsl.Contract.field? tags m (.ptr vector 0) Libpsl.Contract.vectorTy "entry" = some (.ptr storage 0)
  maxField : Libpsl.Contract.natField? tags m (.ptr vector 0) Libpsl.Contract.vectorTy "max" = some capacity
  curField : Libpsl.Contract.natField? tags m (.ptr vector 0) Libpsl.Contract.vectorTy "cur" = some count
  array : ∃ blk, m.blocks storage = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
    Mem.inBounds blk 0 (capacity * sizeofTy tags Libpsl.Contract.entryPtrTy) = true

/-- Reuse the same vector and slot array when an operation changes only another allocation. -/
def MergeHeader.of_blocks_eq {tags : TypeEnv} {m m' : Mem} (h : MergeHeader tags m)
    (hv : m'.blocks h.vector = m.blocks h.vector)
    (ha : m'.blocks h.storage = m.blocks h.storage) : MergeHeader tags m' where
  vector := h.vector
  storage := h.storage
  count := h.count
  capacity := h.capacity
  object := by simpa only [hv] using h.object
  array := by simpa only [ha] using h.array
  entryField := field_blocks_eq hv ▸ h.entryField
  maxField := natField_blocks_eq hv ▸ h.maxField
  curField := natField_blocks_eq hv ▸ h.curField

/-- The stable vector header can be transported across a free of a disjoint rule object. -/
theorem MergeHeader.free {tags : TypeEnv} {m m' : Mem} {freed : BlockId}
    (h : MergeHeader tags m) (hfree : m.free freed = some m')
    (hvec : h.vector ≠ freed) (harray : h.storage ≠ freed) :
    ∃ h' : MergeHeader tags m', h'.vector = h.vector ∧ h'.storage = h.storage ∧
      h'.capacity = h.capacity ∧ h'.count = h.count :=
  ⟨h.of_blocks_eq (blocks_eq_of_free_ne hfree hvec) (blocks_eq_of_free_ne hfree harray),
    rfl, rfl, rfl, rfl⟩

/-- The cursor invariant connected to the vector's actual pointer array and live rule
allocations. It intentionally says nothing about the stale slots in the freed gap. -/
structure MergeCursorState (tags : TypeEnv) (m : Mem) (h : MergeHeader tags m)
    (kept pending : List MergeEntry) (it : Nat) : Prop where
  separated : kept.length ≤ it
  span : it + pending.length = h.count
  keptSlot : ∀ i (hi : i < kept.length),
    Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) i = some (.ptr kept[i].object 0)
  pendingSlot : ∀ j (hj : j < pending.length),
    Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) (it + j) = some (.ptr pending[j].object 0)
  keptLive : ∀ r, r ∈ kept → r.Live tags m
  pendingLive : ∀ r, r ∈ pending → r.Live tags m
  distinctLive : ((kept ++ pending).map MergeEntry.object).Nodup

/-- The duplicate arm's `free(v->entry[it])` advances only the cursor. This transports the
memory-backed invariant when the vector and array are disjoint from the released object and
the remaining entry allocations stay live. -/
theorem MergeCursorState.discardFreeFrame {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {kept tail : List MergeEntry} {r : MergeEntry} {it : Nat}
    (s : MergeCursorState tags m h kept (r :: tail) it)
    (hfree : m.free r.object = some m')
    (hvec : h.vector ≠ r.object) (harray : h.storage ≠ r.object)
    (liveAfter : ∀ e, e ∈ kept ++ tail → e.Live tags m')
    (distinctAfter : ((kept ++ tail).map MergeEntry.object).Nodup) :
    ∃ h' : MergeHeader tags m', h'.vector = h.vector ∧ h'.storage = h.storage ∧
      h'.capacity = h.capacity ∧ h'.count = h.count ∧ MergeCursorState tags m' h' kept tail (it + 1) := by
  obtain ⟨h', h'vec, h'array, h'cap, h'count⟩ := h.free hfree hvec harray
  have hstorageNe : h.storage ≠ r.object := harray
  refine ⟨h', h'vec, h'array, h'cap, h'count, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, distinctAfter⟩
  · have hs := s.separated
    omega
  · have := s.span
    simp only [List.length_cons] at this
    omega
  · intro i hi
    rw [h'array]
    rw [vectorSlot_free_preserved hfree hstorageNe]
    exact s.keptSlot i hi
  · intro j hj
    rw [h'array]
    rw [vectorSlot_free_preserved hfree hstorageNe]
    rw [show it + 1 + j = it + (j + 1) by omega]
    exact s.pendingSlot (j + 1) (by simp only [List.length_cons] at *; omega)
  · intro e he
    apply liveAfter
    simp only [List.mem_append]
    exact Or.inl he
  · intro e he
    apply liveAfter
    simp only [List.mem_append]
    exact Or.inr he

theorem MergeCursorState.discardFree {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {kept tail : List MergeEntry} {r : MergeEntry} {it : Nat}
    (s : MergeCursorState tags m h kept (r :: tail) it)
    (hfree : m.free r.object = some m') (hvec : h.vector ≠ r.object) (harray : h.storage ≠ r.object)
    (liveAfter : ∀ e, e ∈ kept ++ tail → e.Live tags m')
    (distinctAfter : ((kept ++ tail).map MergeEntry.object).Nodup) :
    ∃ h' : MergeHeader tags m', MergeCursorState tags m' h' kept tail (it + 1) := by
  obtain ⟨h', _, _, _, _, cursor⟩ := s.discardFreeFrame hfree hvec harray liveAfter distinctAfter
  exact ⟨h', cursor⟩

/-- The nonduplicate arm's compaction write installs the current rule at the end of the
retained prefix. `slotHere` and the two preservation premises are discharged from the
source `writeVal` step using `vectorSlot_write_here`/`vectorSlot_write_other`. -/
theorem MergeCursorState.keepWrite {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {h' : MergeHeader tags m'}
    {kept tail : List MergeEntry} {r : MergeEntry} {it : Nat}
    (s : MergeCursorState tags m h kept (r :: tail) it)
    (hstorage : h'.storage = h.storage) (hcount : h'.count = h.count)
    (countBound : h.count * 8 < ptrDiffLimit)
    (hwrite : Sem.writeVal m h.storage (vectorSlotOffset tags kept.length)
      Libpsl.Contract.entryPtrTy (.ptr r.object 0) = some m')
    (liveAfter : ∀ e, e ∈ kept ++ [r] ++ tail → e.Live tags m')
    (distinctAfter : ((kept ++ [r] ++ tail).map MergeEntry.object).Nodup) :
    MergeCursorState tags m' h' (kept ++ [r]) tail (it + 1) := by
  have hsep := s.separated
  have hspan := s.span
  simp only [List.length_cons] at hspan
  rcases h.array with ⟨arrayBlock, harrayBlock, _, _, _⟩
  have slotHere : Libpsl.Contract.vectorSlot? tags m' (.ptr h'.storage 0) kept.length =
      some (.ptr r.object 0) := by
    rw [hstorage]
    exact vectorSlot_write_here harrayBlock hwrite
  have keptSlots : ∀ i (hi : i < kept.length),
      Libpsl.Contract.vectorSlot? tags m' (.ptr h'.storage 0) i =
        some (.ptr kept[i].object 0) := by
    intro i hi
    rw [hstorage]
    have hne : i ≠ kept.length := by omega
    have hbound : (max kept.length i + 1) * 8 < ptrDiffLimit := by omega
    exact vectorSlot_write_other_index harrayBlock hwrite hne hbound ▸ s.keptSlot i hi
  have pendingSlots : ∀ j (hj : j < tail.length),
      Libpsl.Contract.vectorSlot? tags m' (.ptr h'.storage 0) (it + 1 + j) =
        some (.ptr tail[j].object 0) := by
    intro j hj
    rw [hstorage]
    have hne : it + 1 + j ≠ kept.length := by omega
    have hbound : (max kept.length (it + 1 + j) + 1) * 8 < ptrDiffLimit := by omega
    have hpres := vectorSlot_write_other_index harrayBlock hwrite hne hbound
    rw [hpres]
    rw [show it + 1 + j = it + (j + 1) by omega]
    have hj' : j + 1 < (r :: tail).length := by
      simpa only [List.length_cons, Nat.succ_eq_add_one] using Nat.succ_lt_succ hj
    exact s.pendingSlot (j + 1) hj'
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
    ?_, ?_, ?_, ?_, ?_, distinctAfter⟩
  · rw [hcount]
    omega
  · intro i hi
    by_cases old : i < kept.length
    · rw [List.getElem_append_left old]
      exact keptSlots i old
    · have atEnd : i = kept.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simpa using slotHere
  · intro j hj
    exact pendingSlots j hj
  · intro e he
    apply liveAfter
    exact List.mem_append.mpr (Or.inl he)
  · intro e he
    apply liveAfter
    exact List.mem_append.mpr (Or.inr he)

/-- At loop entry the retained prefix has one element, the current cursor is one,
and the remaining vector slots still hold the original pending rules. -/
theorem MergeCursorState.initial {tags : TypeEnv} {m : Mem} {h : MergeHeader tags m}
    {first : MergeEntry} {tail entries : List MergeEntry}
    (entriesEq : entries = first :: tail) (count : h.count = entries.length)
    (allSlots : ∀ i (hi : i < entries.length),
      Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) i = some (.ptr entries[i].object 0))
    (allLive : ∀ r, r ∈ entries → r.Live tags m)
    (distinct : ((first :: tail).map MergeEntry.object).Nodup) :
    MergeCursorState tags m h [first] tail 1 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [count, entriesEq]
    simp only [List.length_cons]
    omega
  · intro i hi
    have i0 : i = 0 := by
      have hi' : i < 1 := by simpa only [List.length_singleton] using hi
      omega
    subst i
    have hidx : 0 < entries.length := by rw [entriesEq]; simp
    simpa [entriesEq] using allSlots 0 hidx
  · intro j hj
    have hj' : 1 + j < entries.length := by rw [entriesEq]; simp only [List.length_cons] at *; omega
    rw [allSlots (1 + j) hj']
    have hptr : some (Val.ptr entries[1 + j].object 0) = some (Val.ptr tail[j].object 0) := by
      simp [entriesEq, show 1 + j = j + 1 by omega]
    exact hptr
  · intro r hr
    have hmem : first ∈ entries := by rw [entriesEq]; simp
    have heq : r = first := List.mem_singleton.mp hr
    subst r
    exact allLive first hmem
  · intro r hr
    have hmem : r ∈ entries := by rw [entriesEq]; exact List.mem_cons.mpr (.inr hr)
    exact allLive r hmem
  · simpa [List.map, List.append_assoc] using distinct

/-- The live prefix and unprocessed suffix of the vector at one merge-loop iteration. -/
structure MergeSlots (kept pending : List BlockId) (it : Nat) (slots : Nat → Option Val) : Prop where
  separated : kept.length ≤ it
  keptSlot : ∀ i (hi : i < kept.length), slots i = some (.ptr kept[i] 0)
  pendingSlot : ∀ j (hj : j < pending.length), slots (it + j) = some (.ptr pending[j] 0)

theorem MergeCursorState.asSlots {tags : TypeEnv} {m : Mem} {h : MergeHeader tags m}
    {kept pending : List MergeEntry} {it : Nat}
    (s : MergeCursorState tags m h kept pending it) :
    MergeSlots (kept.map MergeEntry.object) (pending.map MergeEntry.object) it
      (fun i => Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) i) := by
  refine ⟨by simpa only [List.length_map] using s.separated, ?_, ?_⟩
  · intro i hi
    have hi' : i < kept.length := by simpa using hi
    simpa only [List.getElem_map] using s.keptSlot i hi'
  · intro j hj
    have hj' : j < pending.length := by simpa using hj
    simpa only [List.getElem_map] using s.pendingSlot j hj'

/-- A comparator-equal entry is released, so the cursor advances while the live prefix stays put. -/
theorem MergeSlots.discard {kept tail : List BlockId} {b : BlockId} {it slots}
    (h : MergeSlots kept (b :: tail) it slots) : MergeSlots kept tail (it + 1) slots := by
  refine ⟨by have := h.separated; omega, h.keptSlot, ?_⟩
  intro j hj
  rw [show it + 1 + j = it + (j + 1) by omega]
  exact h.pendingSlot (j + 1) (by simpa using hj)

/-- A nonduplicate entry is retained at the end of the live prefix. -/
theorem MergeSlots.keep {kept tail : List BlockId} {b : BlockId} {it slots}
    (h : MergeSlots kept (b :: tail) it slots) :
    MergeSlots (kept ++ [b]) tail (it + 1)
      (fun i => if i = kept.length then some (.ptr b 0) else slots i) := by
  refine ⟨by simpa using h.separated, ?_, ?_⟩
  · intro i hi
    by_cases old : i < kept.length
    · have ne : i ≠ kept.length := by omega
      simp only [ne, ↓reduceIte]
      rw [List.getElem_append_left old]
      exact h.keptSlot i old
    · have atEnd : i = kept.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simp
  · intro j hj
    have ne : kept.length ≠ it + 1 + j := by
      have := h.separated
      omega
    have ne' : it + 1 + j ≠ kept.length := Ne.symm ne
    simp only [ne', ↓reduceIte]
    rw [show it + 1 + j = it + (j + 1) by omega]
    exact h.pendingSlot (j + 1) (by simpa using hj)

end Libpsl.Proof.Loader
