import C99.Proof.WP

/-!
# Ownership Heaplets (`C99.Logic.Heap`)

Partial memories (`PMem`), separating conjunction, and the symbolic-state invariant
`St m atoms F`: the real memory `m` contains an owned heaplet described by the list of
atoms `atoms` plus a disjoint, arbitrary frame `F`. Framing is baked into `St`, so no
proof about a function ever mentions the memory it does not own.

Ownership is per block in this first version; the design moves it to byte ranges
(`docs/DESIGN.md` §4.2) without changing the rules' shape.
-/

namespace C99.Logic

open C99

/-- A partial memory: the blocks a piece of code owns. -/
abbrev PMem := BlockId → Option Block

namespace PMem

def empty : PMem := fun _ => none

def single (b : BlockId) (blk : Block) : PMem := fun x => if x = b then some blk else none

def Disj (h1 h2 : PMem) : Prop := ∀ b, h1 b = none ∨ h2 b = none

def union (h1 h2 : PMem) : PMem := fun b =>
  match h1 b with
  | some x => some x
  | none => h2 b

theorem Disj.symm {h1 h2 : PMem} (h : Disj h1 h2) : Disj h2 h1 := fun b => (h b).symm

theorem disj_empty_right (h : PMem) : Disj h empty := fun _ => .inr rfl

theorem disj_empty_left (h : PMem) : Disj empty h := fun _ => .inl rfl

@[simp] theorem union_empty_left (h : PMem) : union empty h = h := rfl

@[simp] theorem union_empty_right (h : PMem) : union h empty = h := by
  funext b
  simp only [union, empty]
  cases h b <;> rfl

theorem union_comm {h1 h2 : PMem} (hd : Disj h1 h2) : union h1 h2 = union h2 h1 := by
  funext b
  have hb := hd b
  simp only [union]
  cases e1 : h1 b <;> cases e2 : h2 b <;> simp_all

theorem union_assoc (a b c : PMem) : union (union a b) c = union a (union b c) := by
  funext x
  simp only [union]
  cases a x <;> rfl

theorem union_none {a b : PMem} {x : BlockId} : union a b x = none ↔ a x = none ∧ b x = none := by
  simp only [union]
  cases a x <;> simp

theorem union_some {a b : PMem} {x : BlockId} {blk : Block} :
    union a b x = some blk ↔ a x = some blk ∨ (a x = none ∧ b x = some blk) := by
  simp only [union]
  cases a x <;> simp

theorem disj_union_left {a b c : PMem} : Disj (union a b) c ↔ Disj a c ∧ Disj b c := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rcases h x with hx | hx
      · exact .inl (union_none.mp hx).1
      · exact .inr hx
    · rcases h x with hx | hx
      · exact .inl (union_none.mp hx).2
      · exact .inr hx
  · rintro ⟨h1, h2⟩ x
    rcases h1 x with ha | hc
    · rcases h2 x with hb | hc
      · exact .inl (union_none.mpr ⟨ha, hb⟩)
      · exact .inr hc
    · exact .inr hc

theorem disj_union_right {a b c : PMem} : Disj a (union b c) ↔ Disj a b ∧ Disj a c := by
  constructor
  · intro h
    have := disj_union_left.mp h.symm
    exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨h1, h2⟩
    exact (disj_union_left.mpr ⟨h1.symm, h2.symm⟩).symm

theorem union_left_comm {a b c : PMem} (hab : Disj a b) :
    union a (union b c) = union b (union a c) := by
  funext x
  have hx := hab x
  simp only [union]
  cases e1 : a x <;> cases e2 : b x <;> simp_all

@[simp] theorem single_self (b : BlockId) (blk : Block) : single b blk b = some blk := by
  simp [single]

theorem single_ne {b x : BlockId} (blk : Block) (h : x ≠ b) : single b blk x = none := by
  simp [single, h]

theorem disj_single_iff {b : BlockId} {blk : Block} {h : PMem} :
    Disj (single b blk) h ↔ h b = none := by
  constructor
  · intro hd
    rcases hd b with hx | hx
    · rw [single_self] at hx; cases hx
    · exact hx
  · intro hb x
    by_cases hx : x = b
    · subst hx; exact .inr hb
    · exact .inl (single_ne blk hx)

/-- `G` is contained in `F`. Used for the *persistent* part of the frame: blocks every
function may rely on (read-only global data) because nobody owns them. -/
def Sub (G F : PMem) : Prop := ∀ b blk, G b = some blk → F b = some blk

theorem Sub.refl (G : PMem) : Sub G G := fun _ _ h => h

theorem sub_empty (F : PMem) : Sub empty F := fun _ _ h => by cases h

theorem Sub.union_right {G h2 F : PMem} (hG : Sub G F) (hd : Disj h2 F) : Sub G (union h2 F) := by
  intro b blk hb
  have hF := hG b blk hb
  have h2b : h2 b = none := by
    rcases hd b with hx | hx
    · exact hx
    · rw [hF] at hx; cases hx
  exact union_some.mpr (.inr ⟨h2b, hF⟩)

end PMem

/-- Heap assertions. -/
abbrev HProp := PMem → Prop

def emp : HProp := fun h => h = PMem.empty

def sep (P Q : HProp) : HProp := fun h =>
  ∃ h1 h2, PMem.Disj h1 h2 ∧ h = PMem.union h1 h2 ∧ P h1 ∧ Q h2

/-- A pure fact that owns nothing. -/
def hpure (p : Prop) : HProp := fun h => p ∧ h = PMem.empty

/-- Exactly block `b`, satisfying `P`. -/
def blockIs (b : BlockId) (P : Block → Prop) : HProp := fun h =>
  ∃ blk, h = PMem.single b blk ∧ P blk

/-- Iterated separating conjunction of a list of atoms. -/
def sepList : List HProp → HProp
  | [] => emp
  | A :: As => sep A (sepList As)

theorem sep_left_comm_imp {P Q R : HProp} {h : PMem} (hs : sep P (sep Q R) h) :
    sep Q (sep P R) h := by
  obtain ⟨h1, h23, hd, rfl, hp, h2, h3, hd23, rfl, hq, hr⟩ := hs
  have hd' := PMem.disj_union_right.mp hd
  refine ⟨h2, PMem.union h1 h3, ?_, PMem.union_left_comm hd'.1, hq, h1, h3, hd'.2, rfl, hp, hr⟩
  exact PMem.disj_union_right.mpr ⟨hd'.1.symm, hd23⟩

theorem sep_left_comm {P Q R : HProp} {h : PMem} : sep P (sep Q R) h ↔ sep Q (sep P R) h :=
  ⟨sep_left_comm_imp, sep_left_comm_imp⟩

theorem sep_emp_right {P : HProp} {h : PMem} : sep P emp h ↔ P h := by
  constructor
  · rintro ⟨h1, h2, _, rfl, hp, rfl⟩
    simpa using hp
  · intro hp
    exact ⟨h, PMem.empty, PMem.disj_empty_right h, by simp, hp, rfl⟩

theorem sep_mono_left {P P' Q : HProp} {h : PMem} (hpp : ∀ h, P h → P' h) (hs : sep P Q h) :
    sep P' Q h := by
  obtain ⟨h1, h2, hd, rfl, hp, hq⟩ := hs
  exact ⟨h1, h2, hd, rfl, hpp _ hp, hq⟩

/-! ## Positional access to atom lists -/

def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, i + 1 => nth? as i

def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: as, 0 => as
  | a :: as, i + 1 => a :: removeAt as i

def replaceAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: as, 0, x => x :: as
  | a :: as, i + 1, x => a :: replaceAt as i x

theorem sepList_nth {atoms : List HProp} {i : Nat} {A : HProp} (hi : nth? atoms i = some A)
    {h : PMem} : sepList atoms h ↔ sep A (sepList (removeAt atoms i)) h := by
  induction atoms generalizing i h with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => cases hi; exact Iff.rfl
    | succ i =>
      have hi' : nth? as i = some A := hi
      constructor
      · rintro ⟨h1, h2, hd, rfl, ha, hrest⟩
        exact sep_left_comm_imp ⟨h1, h2, hd, rfl, ha, (ih hi').mp hrest⟩
      · intro hs
        obtain ⟨h1, h2, hd, rfl, ha, hrest⟩ := sep_left_comm_imp hs
        exact ⟨h1, h2, hd, rfl, ha, (ih hi').mpr hrest⟩

theorem sepList_replace {atoms : List HProp} {i : Nat} {A A' : HProp}
    (hi : nth? atoms i = some A) {h : PMem} :
    sepList (replaceAt atoms i A') h ↔ sep A' (sepList (removeAt atoms i)) h := by
  induction atoms generalizing i h with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => exact Iff.rfl
    | succ i =>
      have hi' : nth? as i = some A := hi
      constructor
      · rintro ⟨h1, h2, hd, rfl, ha, hrest⟩
        exact sep_left_comm_imp ⟨h1, h2, hd, rfl, ha, (ih hi').mp hrest⟩
      · intro hs
        obtain ⟨h1, h2, hd, rfl, ha, hrest⟩ := sep_left_comm_imp hs
        exact ⟨h1, h2, hd, rfl, ha, (ih hi').mpr hrest⟩

theorem sepList_append {as bs : List HProp} {h : PMem} :
    sepList (as ++ bs) h ↔ sep (sepList as) (sepList bs) h := by
  induction as generalizing h with
  | nil =>
    constructor
    · intro hb
      exact ⟨PMem.empty, h, PMem.disj_empty_left h, rfl, rfl, hb⟩
    · rintro ⟨h1, h2, _, rfl, rfl, hb⟩
      simpa using hb
  | cons a as ih =>
    constructor
    · rintro ⟨h1, h2, hd, rfl, ha, hrest⟩
      obtain ⟨h3, h4, hd34, rfl, has, hbs⟩ := ih.mp hrest
      have hd' := PMem.disj_union_right.mp hd
      refine ⟨PMem.union h1 h3, h4, PMem.disj_union_left.mpr ⟨hd'.2, hd34⟩,
        (PMem.union_assoc _ _ _).symm, ⟨h1, h3, hd'.1, rfl, ha, has⟩, hbs⟩
    · rintro ⟨h13, h4, hd, rfl, ⟨h1, h3, hd13, rfl, ha, has⟩, hbs⟩
      have hd' := PMem.disj_union_left.mp hd
      refine ⟨h1, PMem.union h3 h4, PMem.disj_union_right.mpr ⟨hd13, hd'.1⟩,
        PMem.union_assoc _ _ _, ha, ih.mpr ⟨h3, h4, hd'.2, rfl, has, hbs⟩⟩

/-! ## The symbolic-state invariant -/

/-- Memory `m` contains the owned heaplet `h` and the frame `F`, which are disjoint. -/
def Holds (m : Mem) (h F : PMem) : Prop :=
  PMem.Disj h F ∧ ∀ b blk, (h b = some blk ∨ F b = some blk) → m.blocks b = some blk

/-- `St m atoms F`: `m` contains what the atoms describe, plus the frame `F`. -/
def St (m : Mem) (atoms : List HProp) (F : PMem) : Prop :=
  ∃ h, sepList atoms h ∧ Holds m h F

theorem Holds.block {m : Mem} {h F : PMem} {b : BlockId} {blk : Block}
    (hH : Holds m h F) (hb : h b = some blk) : m.blocks b = some blk :=
  hH.2 b blk (.inl hb)

theorem Holds.mono {m m' : Mem} {h F : PMem} (hH : Holds m h F)
    (hsub : ∀ b blk, m.blocks b = some blk → m'.blocks b = some blk) : Holds m' h F :=
  ⟨hH.1, fun b blk hb => hsub b blk (hH.2 b blk hb)⟩

/-- Replace the contents of one owned block; everything else is untouched. -/
theorem Holds.update_single {m m' : Mem} {b : BlockId} {blk blk' : Block} {h2 F : PMem}
    (hH : Holds m (PMem.union (PMem.single b blk) h2) F)
    (hd : PMem.Disj (PMem.single b blk) h2)
    (hother : ∀ x, x ≠ b → m'.blocks x = m.blocks x)
    (hb' : m'.blocks b = some blk') :
    Holds m' (PMem.union (PMem.single b blk') h2) F ∧ PMem.Disj (PMem.single b blk') h2 := by
  have hh2 : h2 b = none := PMem.disj_single_iff.mp hd
  have hFb : F b = none := by
    rcases hH.1 b with hx | hx
    · rw [PMem.union_some.mpr (.inl (PMem.single_self b blk))] at hx; cases hx
    · exact hx
  refine ⟨⟨?_, ?_⟩, PMem.disj_single_iff.mpr hh2⟩
  · intro x
    by_cases hx : x = b
    · subst hx; exact .inr hFb
    · rcases hH.1 x with hu | hf
      · left
        have := PMem.union_none.mp hu
        exact PMem.union_none.mpr ⟨PMem.single_ne blk' hx, this.2⟩
      · exact .inr hf
  · intro x xblk hx
    by_cases hxb : x = b
    · subst hxb
      rcases hx with hx | hx
      · rw [PMem.union_some.mpr (.inl (PMem.single_self x blk'))] at hx
        cases hx; exact hb'
      · rw [hFb] at hx; cases hx
    · rw [hother x hxb]
      rcases hx with hx | hx
      · apply hH.2 x xblk; left
        rcases PMem.union_some.mp hx with h1 | ⟨_, h2x⟩
        · rw [PMem.single_ne blk' hxb] at h1; cases h1
        · exact PMem.union_some.mpr (.inr ⟨PMem.single_ne blk hxb, h2x⟩)
      · exact hH.2 x xblk (.inr hx)

/-- Give up one owned block (freed, popped, or simply forgotten). -/
theorem Holds.drop_single {m m' : Mem} {b : BlockId} {blk : Block} {h2 F : PMem}
    (hH : Holds m (PMem.union (PMem.single b blk) h2) F)
    (hd : PMem.Disj (PMem.single b blk) h2)
    (hother : ∀ x, x ≠ b → m'.blocks x = m.blocks x) :
    Holds m' h2 F := by
  have hh2 : h2 b = none := PMem.disj_single_iff.mp hd
  have hFb : F b = none := by
    rcases hH.1 b with hx | hx
    · rw [PMem.union_some.mpr (.inl (PMem.single_self b blk))] at hx; cases hx
    · exact hx
  refine ⟨(PMem.disj_union_left.mp hH.1).2, ?_⟩
  intro x xblk hx
  have hxb : x ≠ b := by
    rintro rfl
    rcases hx with hx | hx
    · rw [hh2] at hx; cases hx
    · rw [hFb] at hx; cases hx
  rw [hother x hxb]
  rcases hx with hx | hx
  · exact hH.2 x xblk (.inl (PMem.union_some.mpr (.inr ⟨PMem.single_ne blk hxb, hx⟩)))
  · exact hH.2 x xblk (.inr hx)

/-- Take ownership of a block that did not exist before. -/
theorem Holds.add_fresh {m m' : Mem} {bid : BlockId} {blk : Block} {h F : PMem}
    (hH : Holds m h F)
    (hfresh : m.blocks bid = none)
    (hother : ∀ x, x ≠ bid → m'.blocks x = m.blocks x)
    (hb' : m'.blocks bid = some blk) :
    Holds m' (PMem.union (PMem.single bid blk) h) F ∧ PMem.Disj (PMem.single bid blk) h := by
  have hhb : h bid = none := by
    cases e : h bid with
    | none => rfl
    | some x => rw [hH.2 bid x (.inl e)] at hfresh; cases hfresh
  have hFb : F bid = none := by
    cases e : F bid with
    | none => rfl
    | some x => rw [hH.2 bid x (.inr e)] at hfresh; cases hfresh
  refine ⟨⟨?_, ?_⟩, PMem.disj_single_iff.mpr hhb⟩
  · exact PMem.disj_union_left.mpr ⟨PMem.disj_single_iff.mpr hFb, hH.1⟩
  · intro x xblk hx
    by_cases hxb : x = bid
    · subst hxb
      rcases hx with hx | hx
      · rw [PMem.union_some.mpr (.inl (PMem.single_self x blk))] at hx
        cases hx; exact hb'
      · rw [hFb] at hx; cases hx
    · rw [hother x hxb]
      rcases hx with hx | hx
      · rcases PMem.union_some.mp hx with h1 | ⟨_, h2x⟩
        · rw [PMem.single_ne blk hxb] at h1; cases h1
        · exact hH.2 x xblk (.inl h2x)
      · exact hH.2 x xblk (.inr hx)

/-- Move part of the owned heaplet into the frame (before a call). -/
theorem Holds.assoc_in {m : Mem} {h1 h2 F : PMem}
    (hH : Holds m (PMem.union h1 h2) F) (hd : PMem.Disj h1 h2) :
    Holds m h1 (PMem.union h2 F) := by
  have hdF := PMem.disj_union_left.mp hH.1
  refine ⟨PMem.disj_union_right.mpr ⟨hd, hdF.1⟩, ?_⟩
  intro b blk hb
  rcases hb with hb | hb
  · exact hH.2 b blk (.inl (PMem.union_some.mpr (.inl hb)))
  · rcases PMem.union_some.mp hb with h2b | ⟨_, hFb⟩
    · have h1b : h1 b = none := by
        rcases hd b with hx | hx
        · exact hx
        · rw [h2b] at hx; cases hx
      exact hH.2 b blk (.inl (PMem.union_some.mpr (.inr ⟨h1b, h2b⟩)))
    · exact hH.2 b blk (.inr hFb)

/-- Take it back out of the frame (after the call). -/
theorem Holds.assoc_out {m : Mem} {h1 h2 F : PMem}
    (hH : Holds m h1 (PMem.union h2 F)) (hdF : PMem.Disj h2 F) :
    Holds m (PMem.union h1 h2) F ∧ PMem.Disj h1 h2 := by
  have hd := PMem.disj_union_right.mp hH.1
  refine ⟨⟨PMem.disj_union_left.mpr ⟨hd.2, hdF⟩, ?_⟩, hd.1⟩
  intro b blk hb
  rcases hb with hb | hb
  · rcases PMem.union_some.mp hb with h1b | ⟨_, h2b⟩
    · exact hH.2 b blk (.inl h1b)
    · exact hH.2 b blk (.inr (PMem.union_some.mpr (.inl h2b)))
  · have h2b : h2 b = none := by
      rcases hdF b with hx | hx
      · exact hx
      · rw [hb] at hx; cases hx
    exact hH.2 b blk (.inr (PMem.union_some.mpr (.inr ⟨h2b, hb⟩)))

/-- A block of the frame is present in memory, unchanged, for as long as the frame is. -/
theorem St.frame_block {m : Mem} {atoms : List HProp} {F : PMem} {b : BlockId} {blk : Block}
    (hS : St m atoms F) (hF : F b = some blk) : m.blocks b = some blk := by
  obtain ⟨h, _, hH⟩ := hS
  exact hH.2 b blk (.inr hF)

theorem St.mono {m m' : Mem} {atoms : List HProp} {F : PMem} (hS : St m atoms F)
    (hsub : ∀ b blk, m.blocks b = some blk → m'.blocks b = some blk) : St m' atoms F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, hl, hH.mono hsub⟩

/-- Focus on the atom at position `i`. -/
theorem St.focus {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    (hS : St m atoms F) (hi : nth? atoms i = some A) :
    ∃ h1 h2, A h1 ∧ sepList (removeAt atoms i) h2 ∧ PMem.Disj h1 h2 ∧
      Holds m (PMem.union h1 h2) F := by
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨h1, h2, hd, rfl, hA, hrest⟩ := (sepList_nth hi).mp hl
  exact ⟨h1, h2, hA, hrest, hd, hH⟩

theorem St.of_replace {m' : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A A' : HProp}
    {h1 h2 : PMem} (hi : nth? atoms i = some A) (hA' : A' h1)
    (hrest : sepList (removeAt atoms i) h2) (hd : PMem.Disj h1 h2)
    (hH : Holds m' (PMem.union h1 h2) F) : St m' (replaceAt atoms i A') F :=
  ⟨_, (sepList_replace hi).mpr ⟨h1, h2, hd, rfl, hA', hrest⟩, hH⟩

theorem St.of_cons {m' : Mem} {atoms : List HProp} {F : PMem} {A : HProp} {h1 h : PMem}
    (hA : A h1) (hl : sepList atoms h) (hd : PMem.Disj h1 h)
    (hH : Holds m' (PMem.union h1 h) F) : St m' (A :: atoms) F :=
  ⟨_, ⟨h1, h, hd, rfl, hA, hl⟩, hH⟩

end C99.Logic
