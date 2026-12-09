import Core.IR

/-!
# Order & TreeMap Lemmas for Core Keys (`Logic.Interface.CoreLemmas`)

Pure mathematical lemmas establishing `Std.TransCmp` and `Std.LawfulEqCmp` for `Core.SymRef`
and showing that tail-recursive `insertIfNew` folds (`buildFnIndex`, `TypeEnv.ofList`,
`localEnvOfList`, `localTyEnvOfList`) preserve exact first-match lookup semantics.
-/

namespace Core

instance : Std.TransCmp (compare : SymRef → SymRef → Ordering) where
  eq_swap {a b} := by
    change SymRef.cmp a b = (SymRef.cmp b a).swap
    unfold SymRef.cmp
    rw [Ordering.swap_then, ← Std.OrientedCmp.eq_swap (cmp := compare) (a := a.name) (b := b.name)]
    cases a.tu? <;> cases b.tu? <;> simp [← Std.OrientedCmp.eq_swap]
  isLE_trans {a b c} h1 h2 := by
    change (SymRef.cmp a c).isLE
    change (SymRef.cmp a b).isLE at h1
    change (SymRef.cmp b c).isLE at h2
    unfold SymRef.cmp at h1 h2 ⊢
    cases hab : compare a.name b.name <;> cases hbc : compare b.name c.name
    · rw [Std.TransCmp.lt_trans hab hbc]; rfl
    · rw [Std.TransCmp.lt_of_lt_of_eq hab hbc]; rfl
    · simp [hbc] at h2
    · rw [Std.TransCmp.lt_of_eq_of_lt hab hbc]; rfl
    · rw [Std.TransCmp.eq_trans hab hbc]
      simp only [hab, hbc] at h1 h2 ⊢
      cases ha : a.tu? <;> cases hb : b.tu? <;> cases hc : c.tu? <;> simp_all
      exact Std.TransCmp.isLE_trans h1 h2
    · simp [hbc] at h2
    · simp [hab] at h1
    · simp [hab] at h1
    · simp [hab] at h1

instance : Std.LawfulEqCmp (compare : SymRef → SymRef → Ordering) where
  eq_of_compare {a b} h := by
    cases a with | mk ta na =>
    cases b with | mk tb nb =>
    change SymRef.cmp ⟨ta, na⟩ ⟨tb, nb⟩ = .eq at h
    unfold SymRef.cmp at h
    dsimp only at h
    cases hab : compare na nb
    · simp [hab] at h
    · have hn : na = nb := Std.LawfulEqCmp.eq_of_compare hab
      subst hn
      simp only [hab] at h
      change (match ta, tb with
        | none, none => Ordering.eq | none, some _ => .lt | some _, none => .gt | some x, some y => compare x y) = .eq at h
      cases ta <;> cases tb
      · rfl
      · cases h
      · cases h
      · dsimp only at h
        exact congrArg (SymRef.mk · na) (congrArg some (Std.LawfulEqCmp.eq_of_compare h))
    · simp [hab] at h

theorem foldl_insertIfNew_getElem? {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq α]
    (m : Std.TreeMap α β cmp) (ps : List (α × β)) (k : α) :
    (ps.foldl (fun acc p => acc.insertIfNew p.1 p.2) m)[k]? = m[k]?.or (ps.lookup k) := by
  induction ps generalizing m with
  | nil =>
    simp only [List.foldl_nil, List.lookup_nil]
    cases m[k]? <;> rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.foldl_cons, ih, Std.TreeMap.getElem?_insertIfNew, List.lookup_cons]
    cases hm : m[k]? with
    | some v =>
      have hne : ¬ (a = k ∧ ¬ a ∈ m) := by
        rintro ⟨rfl, hnot⟩
        exact hnot (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [hm]))
      simp [hne, Option.or]
    | none =>
      by_cases hak : a = k
      · subst hak
        have hnot : ¬ a ∈ m := fun hmem => by
          have := Std.TreeMap.mem_iff_isSome_getElem?.mp hmem
          simp [hm] at this
        simp [hnot, Option.or]
      · have hbeq : (k == a) = false := beq_false_of_ne (Ne.symm hak)
        simp [hak, hbeq, Option.or]

theorem foldl_insertIfNew_fn_getElem? {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [DecidableEq α]
    (key : β → α) (m : Std.TreeMap α β cmp) (xs : List β) (k : α) :
    (xs.foldl (fun acc x => acc.insertIfNew (key x) x) m)[k]? =
      m[k]?.or (xs.find? (fun x => key x == k)) := by
  induction xs generalizing m with
  | nil =>
    simp only [List.foldl_nil, List.find?_nil]
    cases m[k]? <;> rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Std.TreeMap.getElem?_insertIfNew, List.find?_cons]
    cases hm : m[k]? with
    | some v =>
      have hne : ¬ (key x = k ∧ ¬ key x ∈ m) := by
        rintro ⟨hak, hnot⟩
        rw [hak] at hnot
        exact hnot (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [hm]))
      simp [hne, Option.or]
    | none =>
      by_cases hak : key x = k
      · have hnotk : ¬ k ∈ m := fun hmem => by
          have := Std.TreeMap.mem_iff_isSome_getElem?.mp hmem
          simp [hm] at this
        simp [hak, hnotk, Option.or]
      · have hbeq : (key x == k) = false := beq_false_of_ne hak
        simp [hak, hbeq, Option.or]

theorem buildFnIndex_getElem? (fns : List FnDef) (sym : SymRef) :
    (buildFnIndex fns)[sym]? = fns.find? (·.sym == sym) := by
  have h := foldl_insertIfNew_fn_getElem? (·.sym) ({} : Std.TreeMap SymRef FnDef) fns sym
  have hbeq : ∀ a b : SymRef, (@BEq.beq SymRef instBEqOfDecidableEq a b) = (a == b) := by
    intro ⟨t1, n1⟩ ⟨t2, n2⟩
    show decide (SymRef.mk t1 n1 = SymRef.mk t2 n2) = (t1 == t2 && n1 == n2)
    by_cases ht : t1 = t2 <;> by_cases hn : n1 = n2 <;> simp [ht, hn]
  simpa [buildFnIndex, Option.or, hbeq] using h

end Core
