import Libpsl.Proof.Loader.Slots

/-!
# Compaction Prefix

This ghost state describes the portion of the vector that the C loop has considered. It
keeps a source-order witness to the original suffix entries, a concrete cursor, and the
memory-backed vector invariant from `Slots`.
-/

namespace Libpsl.Proof.Loader

open C99 Machine

/-- `past` contains entries preceding the current retained entry, `last` is the current
retained entry, and `todo` is the unprocessed suffix. `cursor` connects those lists to
the actual pointer array and live entry allocations. -/
structure MergePrefix (tags : TypeEnv) (m : Mem) (h : MergeHeader tags m)
    (original : List MergeEntry) where
  past : List MergeEntry
  last : MergeEntry
  todo : List MergeEntry
  n : Nat
  it : Nat
  n_eq : n = past.length
  cursor : MergeCursorState tags m h (past ++ [last]) todo it
  sourceCursor : it + todo.length = original.length
  sourceOrder : ((past ++ [last] ++ todo).map MergeEntry.object).Sublist
    (original.map MergeEntry.object)

/-- The current retained index is always strictly before the source cursor. -/
theorem MergePrefix.n_lt_it {tags : TypeEnv} {m : Mem} {h : MergeHeader tags m}
    {original : List MergeEntry} (a : MergePrefix tags m h original) : a.n < a.it := by
  have hs := a.cursor.separated
  simp only [List.length_append, List.length_singleton] at hs
  rw [a.n_eq]
  omega

/-- The source cursor never advances past the original vector length. -/
theorem MergePrefix.it_le_original {tags : TypeEnv} {m : Mem} {h : MergeHeader tags m}
    {original : List MergeEntry} (a : MergePrefix tags m h original) :
    a.it ≤ original.length := by
  have hs := a.sourceCursor
  omega

/-- Establish the loop prefix at the source's initialization `n=0, it=1`. -/
def MergePrefix.initial {tags : TypeEnv} {m : Mem} {h : MergeHeader tags m}
    {first : MergeEntry} {tail original : List MergeEntry}
    (originalEq : original = first :: tail)
    (cursor : MergeCursorState tags m h [first] tail 1) :
    MergePrefix tags m h original := by
  refine ⟨[], first, tail, 0, 1, rfl, cursor, ?_, ?_⟩
  · rw [originalEq]
    simp only [List.length_cons]
    omega
  · simp [originalEq]

/-- Preserve the prefix witness when a distinct entry is compacted into the retained array. -/
def MergePrefix.retain {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {h' : MergeHeader tags m'} {original : List MergeEntry}
    (a : MergePrefix tags m h original) {r : MergeEntry} {tail : List MergeEntry}
    (todoEq : a.todo = r :: tail)
    (cursor' : MergeCursorState tags m' h' (a.past ++ [a.last] ++ [r]) tail (a.it + 1)) :
    MergePrefix tags m' h' original := by
  refine ⟨a.past ++ [a.last], r, tail, a.past.length + 1, a.it + 1, ?_, cursor', ?_, ?_⟩
  · simp
  · have hcursor := a.sourceCursor
    rw [todoEq] at hcursor
    simp only [List.length_cons] at hcursor
    omega
  · have oldOrder := a.sourceOrder
    rw [todoEq] at oldOrder
    simpa only [List.map_append, List.map_cons, List.map_singleton, List.append_assoc,
      List.cons_append, List.nil_append] using oldOrder

/-- Compose the concrete source-slot write with the retained-prefix transition. This is the
back edge for the nonduplicate arm once its source assignment, liveness, and header frame are
discharged. -/
def MergePrefix.keepWriteBackEdge {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {h' : MergeHeader tags m'} {original : List MergeEntry}
    (a : MergePrefix tags m h original) {r : MergeEntry} {tail : List MergeEntry}
    (todoEq : a.todo = r :: tail)
    (hstorage : h'.storage = h.storage) (hcount : h'.count = h.count)
    (countBound : h.count * 8 < ptrDiffLimit)
    (hwrite : Sem.writeVal m h.storage (vectorSlotOffset tags (a.n + 1))
      Libpsl.Contract.entryPtrTy (.ptr r.object 0) = some m')
    (liveAfter : ∀ e, e ∈ (a.past ++ [a.last]) ++ [r] ++ tail → e.Live tags m')
    (distinctAfter : (((a.past ++ [a.last]) ++ [r] ++ tail).map MergeEntry.object).Nodup) :
    MergePrefix tags m' h' original := by
  let kept := a.past ++ [a.last]
  have hcursor : MergeCursorState tags m h kept (r :: tail) a.it := by
    simpa [kept, todoEq] using a.cursor
  have hkeptLen : kept.length = a.n + 1 := by
    simp [kept, a.n_eq]
  have hwrite' : Sem.writeVal m h.storage (vectorSlotOffset tags kept.length)
      Libpsl.Contract.entryPtrTy (.ptr r.object 0) = some m' := by
    simpa [hkeptLen] using hwrite
  have hcursor' :
      MergeCursorState tags m' h' (kept ++ [r]) tail (a.it + 1) :=
    MergeCursorState.keepWrite hcursor hstorage hcount countBound hwrite' liveAfter distinctAfter
  exact a.retain todoEq hcursor'

/-- A duplicate entry is removed from the source-order witness while the last retained
entry may receive merged flags. -/
def MergePrefix.remove {tags : TypeEnv} {m m' : Mem}
    {h : MergeHeader tags m} {h' : MergeHeader tags m'} {original : List MergeEntry}
    (a : MergePrefix tags m h original) {r : MergeEntry} {tail : List MergeEntry}
    (todoEq : a.todo = r :: tail) (flags : BitVec 8)
    (cursor' : MergeCursorState tags m' h'
      (a.past ++ [{a.last with flags := flags}]) tail (a.it + 1)) :
    MergePrefix tags m' h' original := by
  refine ⟨a.past, {a.last with flags := flags}, tail, a.n, a.it + 1, a.n_eq,
    cursor', ?_, ?_⟩
  · have hcursor := a.sourceCursor
    rw [todoEq] at hcursor
    simp only [List.length_cons] at hcursor
    omega
  ·
    have oldOrder := a.sourceOrder
    rw [todoEq] at oldOrder
    apply List.Sublist.trans _ oldOrder
    simp only [List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    apply List.Sublist.append_left
    exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))

end Libpsl.Proof.Loader
