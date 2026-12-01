import SepLogic.Tactic

/-!
# Reordering the Symbolic Heap (`SepLogic.Perm`)

The order of the atoms of a symbolic heap does not matter (`St.perm`), and the executor
looks an atom up among the first sixteen. A function with more parameters and locals than
that keeps the atoms it is using in front: `c_perm [i₀, i₁, …]` puts the heap into the
order "atom `i₀`, atom `i₁`, …" (positions in the current heap). The list must be a
permutation of the positions, which is decided by computation; nothing is unfolded, so the
cost is linear in the number of atoms.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

theorem sep_congr_right {P Q Q' : HProp} (hq : ∀ h, Q h ↔ Q' h) {x : PMem} :
    sep P Q x ↔ sep P Q' x := by
  constructor
  · rintro ⟨h1, h2, hd, rfl, hP, hQ⟩
    exact ⟨h1, h2, hd, rfl, hP, (hq h2).mp hQ⟩
  · rintro ⟨h1, h2, hd, rfl, hP, hQ⟩
    exact ⟨h1, h2, hd, rfl, hP, (hq h2).mpr hQ⟩

/-- A permutation of the atoms describes the same heaplets. -/
theorem sepList_perm {l l' : List HProp} (hp : l.Perm l') : ∀ h, sepList l h ↔ sepList l' h := by
  induction hp with
  | nil => intro h; exact Iff.rfl
  | cons a _ ih => intro h; exact sep_congr_right ih
  | swap a b l => intro h; exact sep_left_comm
  | trans _ _ ih1 ih2 => intro h; exact (ih1 h).trans (ih2 h)

theorem St.perm {m : Mem} {atoms atoms' : List HProp} {F : PMem} (hS : St m atoms F)
    (hp : atoms.Perm atoms') : St m atoms' F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, (sepList_perm hp h).mp hl, hH⟩

/-- The atoms at the listed positions, in that order. -/
def pickIdx (atoms : List HProp) : List Nat → List HProp
  | [] => []
  | i :: is =>
    match nth? atoms i with
    | some A => A :: pickIdx atoms is
    | none => pickIdx atoms is

theorem pickIdx_eq_filterMap (atoms : List HProp) :
    ∀ idx : List Nat, pickIdx atoms idx = idx.filterMap (nth? atoms)
  | [] => rfl
  | i :: is => by
    simp only [pickIdx, List.filterMap_cons]
    cases nth? atoms i <;> simp [pickIdx_eq_filterMap atoms is]

theorem filterMap_nth_range : ∀ (l : List HProp), (List.range l.length).filterMap (nth? l) = l
  | [] => rfl
  | a :: as => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [nth?, List.filterMap_map]
    exact congrArg (a :: ·) (filterMap_nth_range as)

/-- Listing every position once gives a permutation of the atoms. -/
theorem perm_pickIdx (atoms : List HProp) (idx : List Nat) (hn : atoms.length = idx.length)
    (h : idx.Perm (List.range idx.length)) : atoms.Perm (pickIdx atoms idx) := by
  rw [pickIdx_eq_filterMap]
  rw [← hn] at h
  have := h.filterMap (nth? atoms)
  rw [filterMap_nth_range] at this
  exact this.symm

set_option hygiene false in
/-- `c_perm [i₀, i₁, …]`: reorder the symbolic heap; the new heap is atom `i₀`, atom `i₁`,
… of the current one. Every position must be listed exactly once. -/
macro "c_perm" idx:term:max : tactic =>
  `(tactic| (replace hS := St.perm hS (perm_pickIdx _ $idx rfl (by decide))
             c_norm_atoms))

end C99.Logic
