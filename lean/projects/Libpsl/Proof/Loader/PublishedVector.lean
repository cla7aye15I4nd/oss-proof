import Libpsl.Proof.Loader.CountStore
import Libpsl.Proof.Loader.ActualKeepStore

namespace Libpsl.Proof.Loader

open C99 C99.Sem C99.Proof Machine Libpsl.Contract

private theorem MergeEntry.readable {tags : TypeEnv} {m : Mem} {e : MergeEntry}
    (isLive : e.Live tags m) : entryReadable tags m (.ptr e.object 0) := by
  obtain ⟨obj, _, label, len, labels, flags, bytes⟩ := isLive
  cases hn : field? tags m (.ptr e.object 0) entryTy "nlabels" with
  | none => simp [natField?, hn] at labels
  | some v => exact ⟨obj, _, _, v, _, label, len, bytes, hn, flags⟩

private abbrev cmpTy := CTy.fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void)]

private theorem headerLayouts (tags : TypeEnv) :
    fieldLayout? tags vectorTy "cmp" = some (0, cmpTy) ∧
    fieldLayout? tags vectorTy "max" = some (16, .int .i32) := by
  simp [fieldLayout?, vectorTy, cmpTy, CTy.unqual, findStructField, sizeofTy, alignofTy,
    CTy.bitWidth?, memberBit, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

/-- After publishing the new count, every public vector slot again refers to one distinct live
rule. The untouched comparator and array alignment are inherited from the loader. -/
theorem MergePrefix.publishedReadable {tags : TypeEnv} {m after : Mem} {h : MergeHeader tags m}
    {original : List MergeEntry} (a : MergePrefix tags m h original) (done' : a.todo = [])
    (capacity : h.count ≤ h.capacity) (separate : h.vector ≠ h.storage)
    (cmp : field? tags m (.ptr h.vector 0) vectorTy "cmp" = some (.fnPtr "suffix_compare_array"))
    (aligned : ∀ blk, m.blocks h.storage = some blk → Mem.isAligned blk 0 (alignofTy tags entryPtrTy) = true)
    (rules : ∀ e ∈ a.past ++ [a.last], e.object ≠ h.vector ∧ e.object ≠ h.storage)
    {v : Val} (stored : writeVal m h.vector 20 (.int .i32) v = some after)
    (count : natField? tags after (.ptr h.vector 0) vectorTy "cur" = some (a.past ++ [a.last]).length) :
    vectorReadable tags after (.ptr h.vector 0) := by
  let kept := a.past ++ [a.last]
  have cur := a.cursor
  rw [done'] at cur
  have ncap : kept.length ≤ h.capacity := by
    have span := cur.span
    have sep := cur.separated
    simp only [List.length_nil, Nat.add_zero] at span
    exact Nat.le_trans sep (by omega)
  obtain ⟨blk, vb, vk, _, bound, align⟩ := h.object
  obtain ⟨bs, write⟩ := writeVal_writeBytes stored
  have header := writeBytes_blocks_eq vb write
  have object : heapObjectBounds tags after (.ptr h.vector 0) vectorTy :=
    ⟨_, _, rfl, header, vk, bound, align⟩
  have stable (name : String) (off : Nat) (ty : CTy)
      (layout : fieldLayout? tags vectorTy name = some (off, ty))
      (size : off + max 1 (sizeofTy tags ty) ≤ 20) :
      field? tags after (.ptr h.vector 0) vectorTy name = field? tags m (.ptr h.vector 0) vectorTy name := by
    have fits : off < 2^63 := by omega
    have eq := readVal_writeVal_disjoint tags (off' := Int64.ofInt (off : Int)) (ty' := ty) stored
      (Or.inr (by rw [int64_ofInt_toInt (by omega) (by omega)]; change (off : Int) + _ ≤ 20; omega))
    simpa [field?, layout] using eq
  have outside := writeVal_blocks_ne stored separate.symm
  obtain ⟨array, ab, ak, _, extent⟩ := h.array
  have cmpField := (stable "cmp" 0 cmpTy (headerLayouts tags).1
    (by simp [cmpTy, sizeofTy])).trans cmp
  have maxField : natField? tags after (.ptr h.vector 0) vectorTy "max" = some h.capacity := by
    unfold natField?
    rw [stable "max" 16 (.int .i32) (headerLayouts tags).2 (by rw [sizeofTy_int]; decide)]
    exact h.maxField
  have entries := (stable "entry" 8 (.ptr entryPtrTy) (vectorEntryFieldLayout tags)
    (by rw [sizeofTy_ptr]; decide)).trans h.entryField
  refine ⟨object, h.capacity, kept.length, .ptr h.storage 0, h.vector, h.storage, rfl, rfl,
    separate, cmpField, maxField, count, ncap, entries, ⟨array, outside.trans ab, ak, extent, aligned _ ab⟩, ?_⟩
  have slot (i : Nat) (hi : i < kept.length) :
      vectorSlot? tags after (.ptr h.storage 0) i = some (.ptr kept[i].object 0) := by
    have eq : vectorSlot? tags after (.ptr h.storage 0) i = vectorSlot? tags m (.ptr h.storage 0) i := by
      unfold vectorSlot?; exact readVal_blocks_eq outside
    exact eq.trans (cur.keptSlot i hi)
  intro i hi
  have member := List.getElem_mem (l := kept) (n := i) hi
  have away := rules _ member
  have live := MergeEntry.live_of_blocks_eq (cur.keptLive _ member) (writeVal_blocks_ne stored away.1)
  refine ⟨.ptr kept[i].object 0, slot i hi, MergeEntry.readable live, ?_, ?_, ?_⟩
  · simpa [blockAtZero?] using away.1
  · simpa [blockAtZero?] using away.2
  intro j ji prev got same
  have hj := Nat.lt_trans ji hi
  have ptrEq := Option.some.inj ((slot j hj).symm.trans (got.trans (congrArg some same)))
  have objEq : kept[j].object = kept[i].object := by injection ptrEq
  have nd : (kept.map MergeEntry.object).Nodup := by simpa [kept] using cur.distinctLive
  have indexEq := nd.eq_of_getElem_eq (i := j) (j := i) (by simpa using hj) (by simpa using hi)
    (by simpa using objEq)
  omega

end Libpsl.Proof.Loader
