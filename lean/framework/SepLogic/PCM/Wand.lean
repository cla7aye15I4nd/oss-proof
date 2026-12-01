import SepLogic.PCM.Core

/-!
# Separation Logic Assertion Language & Magic Wand (`SepLogic.PCM.Wand`)

BI (Bunched Implications) separation logic over the byte-granular fractional PCM
`SepLogic.PCM.Heaplet`:

- Assertions `PProp := Heaplet → Prop` with `pemp`, `ppure` (`⌜P⌝`), `psep` (`∗`),
  `pexists`, `pforall`, separating implication `pwand` (`-∗`), and `psepList`.
- Full BI laws (commutativity, associativity, unit, monotonicity, wand intro/elim,
  modus ponens, transitivity, currying, frame rule).
- `Duplicable` typeclass for persistent assertions (such as `BlockInfo`).
- `PCMSt m P F` symbolic-state judgment with consequence, framing, and generic
  magic-wand mutable sub-object borrow (`PCMSt.borrow_mutate`).
- O(1) AC flattening/extraction combinators backing the MetaM AC frame solver.
- Lossless embedding `embedHProp` from legacy whole-block `C99.Logic.HProp`.
-/

namespace SepLogic.PCM

open Machine C99

/-! ## Assertion Language -/

/-- Separation logic assertion over byte-granular fractional heaplets. -/
abbrev PProp := Heaplet → Prop

/-- Empty-heaplet assertion (`emp`). -/
def pemp : PProp := fun h => h = Heaplet.empty

/-- Pure proposition holding on the empty heaplet (`⌜p⌝`). -/
def ppure (p : Prop) : PProp := fun h => p ∧ h = Heaplet.empty

/-- Separating conjunction (`P ∗ Q`). -/
def psep (P Q : PProp) : PProp := fun h =>
  ∃ h1 h2, Heaplet.Compat h1 h2 ∧ h = Heaplet.op h1 h2 ∧ P h1 ∧ Q h2

/-- Existential quantification over assertions. -/
def pexists {α : Sort u} (P : α → PProp) : PProp := fun h => ∃ x, P x h

/-- Universal quantification over assertions. -/
def pforall {α : Sort u} (P : α → PProp) : PProp := fun h => ∀ x, P x h

/-- Separating implication / magic wand (`P -∗ Q`). -/
def pwand (P Q : PProp) : PProp := fun h =>
  ∀ h', Heaplet.Compat h h' → P h' → Q (Heaplet.op h h')

/-- Iterated separating conjunction over a list of assertions. -/
def psepList : List PProp → PProp
  | [] => pemp
  | A :: As => psep A (psepList As)

/-- Spatial entailment (`P ⊢ Q`). -/
def Entails (P Q : PProp) : Prop := ∀ h, P h → Q h

/-- Spatial bi-entailment / logical equivalence (`P ⊣⊢ Q`). -/
def Equiv (P Q : PProp) : Prop := ∀ h, P h ↔ Q h

scoped infixr:70 " ∗ " => psep
scoped infixr:60 " -∗ " => pwand
scoped notation "⌜" p "⌝" => ppure p
scoped infix:50 " ⊢ " => Entails
scoped infix:50 " ⊣⊢ " => Equiv

/-! ## Entailment & Equivalence Combinators -/

theorem Entails.refl (P : PProp) : P ⊢ P := fun _ h => h

theorem Entails.trans {P Q R : PProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  fun h hp => h2 h (h1 h hp)

theorem Equiv.refl (P : PProp) : P ⊣⊢ P := fun _ => Iff.rfl

theorem Equiv.symm {P Q : PProp} (h : P ⊣⊢ Q) : Q ⊣⊢ P := fun x => (h x).symm

theorem Equiv.trans {P Q R : PProp} (h1 : P ⊣⊢ Q) (h2 : Q ⊣⊢ R) : P ⊣⊢ R :=
  fun x => (h1 x).trans (h2 x)

theorem Equiv.mp {P Q : PProp} (h : P ⊣⊢ Q) : P ⊢ Q := fun x hx => (h x).mp hx

theorem Equiv.mpr {P Q : PProp} (h : P ⊣⊢ Q) : Q ⊢ P := fun x hx => (h x).mpr hx

theorem Equiv.of_entails {P Q : PProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P ⊣⊢ Q :=
  fun x => ⟨h1 x, h2 x⟩

theorem Equiv.eq {P Q : PProp} (h : P ⊣⊢ Q) : P = Q :=
  funext fun x => propext (h x)

instance : Trans Entails Entails Entails where
  trans := Entails.trans

instance : Trans Equiv Equiv Equiv where
  trans := Equiv.trans

instance : Trans Equiv Entails Entails where
  trans h1 h2 := h1.mp.trans h2

instance : Trans Entails Equiv Entails where
  trans h1 h2 := h1.trans h2.mp

/-! ## Separating Conjunction BI Laws -/

theorem psep_comm (P Q : PProp) : P ∗ Q ⊣⊢ Q ∗ P := by
  intro h
  constructor
  · rintro ⟨h1, h2, hc, rfl, hp, hq⟩
    exact ⟨h2, h1, hc.symm, Heaplet.op_comm hc, hq, hp⟩
  · rintro ⟨h1, h2, hc, rfl, hq, hp⟩
    exact ⟨h2, h1, hc.symm, Heaplet.op_comm hc, hp, hq⟩

theorem psep_assoc (P Q R : PProp) : (P ∗ Q) ∗ R ⊣⊢ P ∗ (Q ∗ R) := by
  intro h
  constructor
  · rintro ⟨h12, h3, hc123, rfl, ⟨h1, h2, hc12, rfl, hp, hq⟩, hr⟩
    obtain ⟨hc23, hc1_23⟩ := Heaplet.compat_op_left hc12 hc123
    exact ⟨h1, Heaplet.op h2 h3, hc1_23, Heaplet.op_assoc h1 h2 h3, hp,
      ⟨h2, h3, hc23, rfl, hq, hr⟩⟩
  · rintro ⟨h1, h23, hc1_23, rfl, hp, ⟨h2, h3, hc23, rfl, hq, hr⟩⟩
    obtain ⟨hc12, hc123⟩ := Heaplet.compat_op_right hc23 hc1_23
    exact ⟨Heaplet.op h1 h2, h3, hc123, (Heaplet.op_assoc h1 h2 h3).symm,
      ⟨h1, h2, hc12, rfl, hp, hq⟩, hr⟩

theorem psep_left_comm (P Q R : PProp) : P ∗ (Q ∗ R) ⊣⊢ Q ∗ (P ∗ R) :=
  (psep_assoc P Q R).symm.trans <|
    (Equiv.of_entails
      (fun _ ⟨h1, h2, hc, heq, hpq, hr⟩ => ⟨h1, h2, hc, heq, (psep_comm P Q).mp _ hpq, hr⟩)
      (fun _ ⟨h1, h2, hc, heq, hqp, hr⟩ => ⟨h1, h2, hc, heq, (psep_comm Q P).mp _ hqp, hr⟩)).trans
      (psep_assoc Q P R)

theorem psep_emp_left (P : PProp) : pemp ∗ P ⊣⊢ P := by
  intro h
  constructor
  · rintro ⟨h1, h2, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heaplet.empty, h, Heaplet.compat_empty_left h, (Heaplet.op_empty_left h).symm, rfl, hp⟩

theorem psep_emp_right (P : PProp) : P ∗ pemp ⊣⊢ P :=
  (psep_comm P pemp).trans (psep_emp_left P)

theorem psep_mono {P P' Q Q' : PProp} (hP : P ⊢ P') (hQ : Q ⊢ Q') : P ∗ Q ⊢ P' ∗ Q' := by
  rintro h ⟨h1, h2, hc, rfl, hp, hq⟩
  exact ⟨h1, h2, hc, rfl, hP h1 hp, hQ h2 hq⟩

theorem psep_mono_left {P P' Q : PProp} (hP : P ⊢ P') : P ∗ Q ⊢ P' ∗ Q :=
  psep_mono hP (Entails.refl Q)

theorem psep_mono_right {P Q Q' : PProp} (hQ : Q ⊢ Q') : P ∗ Q ⊢ P ∗ Q' :=
  psep_mono (Entails.refl P) hQ

theorem psep_congr {P P' Q Q' : PProp} (hP : P ⊣⊢ P') (hQ : Q ⊣⊢ Q') : P ∗ Q ⊣⊢ P' ∗ Q' :=
  Equiv.of_entails (psep_mono hP.mp hQ.mp) (psep_mono hP.mpr hQ.mpr)

/-- Separation logic frame rule (entailment level). -/
theorem frame_rule {P Q R : PProp} (h : P ⊢ Q) : P ∗ R ⊢ Q ∗ R :=
  psep_mono_left h

/-! ## Pure & Quantifier Rules -/

theorem ppure_intro {p : Prop} (hp : p) : pemp ⊢ ⌜p⌝ :=
  fun _ he => ⟨hp, he⟩

theorem ppure_elim {p : Prop} {Q : PProp} (h : p → (pemp ⊢ Q)) : ⌜p⌝ ⊢ Q :=
  fun _ ⟨hp, he⟩ => h hp _ he

theorem ppure_sep_left {p : Prop} {P Q : PProp} (h : p → (P ⊢ Q)) : ⌜p⌝ ∗ P ⊢ Q := by
  rintro _ ⟨h1, h2, _, rfl, ⟨hp, rfl⟩, hP⟩
  rw [Heaplet.op_empty_left]
  exact h hp h2 hP

theorem ppure_sep_right {p : Prop} {P Q : PProp} (h : p → (P ⊢ Q)) : P ∗ ⌜p⌝ ⊢ Q :=
  (psep_comm P ⌜p⌝).mp.trans (ppure_sep_left h)

theorem psep_pure_intro_left {p : Prop} {P Q : PProp} (hp : p) (h : P ⊢ Q) : P ⊢ ⌜p⌝ ∗ Q :=
  (psep_emp_left P).mpr.trans (psep_mono (ppure_intro hp) h)

theorem psep_pure_intro_right {p : Prop} {P Q : PProp} (hp : p) (h : P ⊢ Q) : P ⊢ Q ∗ ⌜p⌝ :=
  (psep_emp_right P).mpr.trans (psep_mono h (ppure_intro hp))

theorem ppure_and (p q : Prop) : ⌜p ∧ q⌝ ⊣⊢ ⌜p⌝ ∗ ⌜q⌝ := by
  intro h
  constructor
  · rintro ⟨⟨hp, hq⟩, rfl⟩
    exact ⟨Heaplet.empty, Heaplet.empty, Heaplet.compat_empty_left _, rfl, ⟨hp, rfl⟩, ⟨hq, rfl⟩⟩
  · rintro ⟨h1, h2, _, rfl, ⟨hp, rfl⟩, ⟨hq, rfl⟩⟩
    exact ⟨⟨hp, hq⟩, rfl⟩

theorem ppure_true : ⌜True⌝ ⊣⊢ pemp :=
  Equiv.of_entails (fun _ h => h.2) (fun _ h => ⟨trivial, h⟩)

theorem pexists_intro {α : Sort u} {P : PProp} {Q : α → PProp} (x : α) (h : P ⊢ Q x) :
    P ⊢ pexists Q :=
  fun h0 hp => ⟨x, h h0 hp⟩

theorem pexists_elim {α : Sort u} {P : α → PProp} {Q : PProp} (h : ∀ x, P x ⊢ Q) :
    pexists P ⊢ Q :=
  fun h0 ⟨x, hx⟩ => h x h0 hx

theorem psep_exists_left {α : Sort u} (P : α → PProp) (Q : PProp) :
    pexists P ∗ Q ⊣⊢ pexists fun x => P x ∗ Q := by
  intro h
  constructor
  · rintro ⟨h1, h2, hc, rfl, ⟨x, hP⟩, hQ⟩
    exact ⟨x, h1, h2, hc, rfl, hP, hQ⟩
  · rintro ⟨x, h1, h2, hc, rfl, hP, hQ⟩
    exact ⟨h1, h2, hc, rfl, ⟨x, hP⟩, hQ⟩

theorem psep_exists_right {α : Sort u} (P : PProp) (Q : α → PProp) :
    P ∗ pexists Q ⊣⊢ pexists fun x => P ∗ Q x := by
  intro h
  constructor
  · rintro ⟨h1, h2, hc, rfl, hP, ⟨x, hQ⟩⟩
    exact ⟨x, h1, h2, hc, rfl, hP, hQ⟩
  · rintro ⟨x, h1, h2, hc, rfl, hP, hQ⟩
    exact ⟨h1, h2, hc, rfl, hP, ⟨x, hQ⟩⟩

theorem pforall_intro {α : Sort u} {P : PProp} {Q : α → PProp} (h : ∀ x, P ⊢ Q x) :
    P ⊢ pforall Q :=
  fun h0 hp x => h x h0 hp

theorem pforall_elim {α : Sort u} {P : α → PProp} (x : α) : pforall P ⊢ P x :=
  fun _ hp => hp x

/-! ## Magic Wand (`-∗`) Laws -/

theorem pwand_intro {P Q R : PProp} (h : P ∗ Q ⊢ R) : P ⊢ Q -∗ R :=
  fun h1 hp h2 hc hq => h (Heaplet.op h1 h2) ⟨h1, h2, hc, rfl, hp, hq⟩

theorem pwand_elim {P Q R : PProp} (h : P ⊢ Q -∗ R) : P ∗ Q ⊢ R := by
  rintro _ ⟨h1, h2, hc, rfl, hp, hq⟩
  exact h h1 hp h2 hc hq

theorem pwand_iff {P Q R : PProp} : (P ⊢ Q -∗ R) ↔ (P ∗ Q ⊢ R) :=
  ⟨pwand_elim, pwand_intro⟩

theorem pwand_mp (Q R : PProp) : (Q -∗ R) ∗ Q ⊢ R :=
  pwand_elim (Entails.refl (Q -∗ R))

theorem pwand_mp_left (Q R : PProp) : Q ∗ (Q -∗ R) ⊢ R :=
  (psep_comm Q (Q -∗ R)).mp.trans (pwand_mp Q R)

theorem pwand_refl (P : PProp) : pemp ⊢ P -∗ P :=
  pwand_intro (psep_emp_left P).mp

theorem pwand_trans (P Q R : PProp) : (P -∗ Q) ∗ (Q -∗ R) ⊢ P -∗ R := by
  apply pwand_intro
  calc ((P -∗ Q) ∗ (Q -∗ R)) ∗ P
      ⊢ ((Q -∗ R) ∗ (P -∗ Q)) ∗ P := psep_mono_left (psep_comm (P -∗ Q) (Q -∗ R)).mp
    _ ⊢ (Q -∗ R) ∗ ((P -∗ Q) ∗ P) := (psep_assoc (Q -∗ R) (P -∗ Q) P).mp
    _ ⊢ (Q -∗ R) ∗ Q := psep_mono_right (pwand_mp P Q)
    _ ⊢ R := pwand_mp Q R

theorem pwand_curry (P Q R : PProp) : (P ∗ Q -∗ R) ⊣⊢ (P -∗ Q -∗ R) := by
  apply Equiv.of_entails
  · apply pwand_intro
    apply pwand_intro
    exact (psep_assoc _ P Q).mp.trans (pwand_mp (P ∗ Q) R)
  · apply pwand_intro
    exact (psep_assoc _ P Q).mpr.trans <|
      (psep_mono_left (pwand_mp P (Q -∗ R))).trans (pwand_mp Q R)

theorem pwand_mono {P P' Q Q' : PProp} (hP : P' ⊢ P) (hQ : Q ⊢ Q') :
    (P -∗ Q) ⊢ (P' -∗ Q') :=
  pwand_intro ((psep_mono_right hP).trans ((pwand_mp P Q).trans hQ))

theorem pwand_frame_left (R P Q : PProp) : (P -∗ Q) ⊢ (R ∗ P) -∗ (R ∗ Q) := by
  apply pwand_intro
  exact (psep_left_comm (P -∗ Q) R P).mp.trans (psep_mono_right (pwand_mp P Q))

theorem pwand_frame_right (R P Q : PProp) : (P -∗ Q) ⊢ (P ∗ R) -∗ (Q ∗ R) := by
  apply pwand_intro
  exact (psep_assoc (P -∗ Q) P R).mpr.trans (psep_mono_left (pwand_mp P Q))

theorem pwand_emp_left (P : PProp) : (pemp -∗ P) ⊣⊢ P := by
  apply Equiv.of_entails
  · exact (psep_emp_right (pemp -∗ P)).mpr.trans (pwand_mp pemp P)
  · exact pwand_intro (psep_emp_right P).mp

theorem pwand_forall_comm {α : Sort u} (P : PProp) (Q : α → PProp) :
    (P -∗ pforall Q) ⊣⊢ pforall fun x => P -∗ Q x := by
  apply Equiv.of_entails
  · exact pforall_intro fun x => pwand_mono (Entails.refl P) (pforall_elim x)
  · exact pwand_intro (pforall_intro fun x =>
      (psep_mono_left (pforall_elim x)).trans (pwand_mp P (Q x)))

theorem pwand_forall_frame_left {α : Sort u} (R : PProp) (P Q : α → PProp) :
    (pforall fun x => P x -∗ Q x) ⊢ pforall fun x => (R ∗ P x) -∗ (R ∗ Q x) :=
  pforall_intro fun x => (pforall_elim x).trans (pwand_frame_left R (P x) (Q x))

theorem pwand_forall_frame_right {α : Sort u} (R : PProp) (P Q : α → PProp) :
    (pforall fun x => P x -∗ Q x) ⊢ pforall fun x => (P x ∗ R) -∗ (Q x ∗ R) :=
  pforall_intro fun x => (pforall_elim x).trans (pwand_frame_right R (P x) (Q x))

/-! ## Duplicable (Persistent) Assertions -/

/-- Typeclass witnessing that an assertion can be freely duplicated (`P ⊢ P ∗ P`).
Used by the AC frame solver to retain metadata atoms like `BlockInfo` across framing. -/
class Duplicable (P : PProp) : Prop where
  dup : P ⊢ P ∗ P

theorem duplicable_dup (P : PProp) [inst : Duplicable P] : P ⊢ P ∗ P := inst.dup

instance : Duplicable pemp where
  dup := (psep_emp_left pemp).mpr

instance (p : Prop) : Duplicable ⌜p⌝ where
  dup := fun _ ⟨hp, he⟩ =>
    ⟨Heaplet.empty, Heaplet.empty, Heaplet.compat_empty_left _, he, ⟨hp, rfl⟩, ⟨hp, rfl⟩⟩

instance (P Q : PProp) [Duplicable P] [Duplicable Q] : Duplicable (P ∗ Q) where
  dup := by
    have hP := duplicable_dup P
    have hQ := duplicable_dup Q
    refine (psep_mono hP hQ).trans ?_
    calc (P ∗ P) ∗ (Q ∗ Q)
        ⊢ P ∗ (P ∗ (Q ∗ Q)) := (psep_assoc P P (Q ∗ Q)).mp
      _ ⊢ P ∗ (Q ∗ (P ∗ Q)) := psep_mono_right (psep_left_comm P Q Q).mp
      _ ⊢ (P ∗ Q) ∗ (P ∗ Q) := (psep_assoc P Q (P ∗ Q)).mpr

instance {α : Sort u} (P : α → PProp) [∀ x, Duplicable (P x)] : Duplicable (pexists P) where
  dup := pexists_elim fun x =>
    (duplicable_dup (P x)).trans (psep_mono (pexists_intro x (Entails.refl _)) (pexists_intro x (Entails.refl _)))

/-! ## Iterated Separating Conjunction (`psepList`) & AC Solver Building Blocks -/

@[simp] theorem psepList_nil : psepList [] = pemp := rfl

@[simp] theorem psepList_cons (A : PProp) (As : List PProp) :
    psepList (A :: As) = A ∗ psepList As := rfl

theorem psepList_singleton (A : PProp) : psepList [A] ⊣⊢ A :=
  psep_emp_right A

theorem psepList_append (xs ys : List PProp) :
    psepList (xs ++ ys) ⊣⊢ psepList xs ∗ psepList ys := by
  induction xs with
  | nil => exact (psep_emp_left (psepList ys)).symm
  | cons a as ih =>
    calc psepList (a :: (as ++ ys))
        ⊣⊢ a ∗ (psepList as ∗ psepList ys) := psep_congr (Equiv.refl a) ih
      _ ⊣⊢ (a ∗ psepList as) ∗ psepList ys := (psep_assoc a (psepList as) (psepList ys)).symm

theorem psepList_perm {xs ys : List PProp} (hp : xs.Perm ys) : psepList xs ⊣⊢ psepList ys := by
  induction hp with
  | nil => exact Equiv.refl pemp
  | cons a _ ih => exact psep_congr (Equiv.refl a) ih
  | swap a b l => exact psep_left_comm b a (psepList l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- O(1) flattening step for `A ∗ B` onto an accumulator list `acc`. -/
theorem flatten_sep_step {A B : PProp} {acc acc1 acc2 : List PProp}
    (hB : B ∗ psepList acc ⊣⊢ psepList acc1)
    (hA : A ∗ psepList acc1 ⊣⊢ psepList acc2) :
    (A ∗ B) ∗ psepList acc ⊣⊢ psepList acc2 :=
  (psep_assoc A B (psepList acc)).trans <|
    (psep_congr (Equiv.refl A) hB).trans hA

/-- O(1) flattening step for `pemp` onto an accumulator list `acc`. -/
theorem flatten_emp_step (acc : List PProp) :
    pemp ∗ psepList acc ⊣⊢ psepList acc :=
  psep_emp_left (psepList acc)

/-- O(1) flattening step for a `psepList` onto an accumulator list `acc`. -/
theorem flatten_list_step {xs acc out : List PProp}
    (h : psepList xs ∗ psepList acc ⊣⊢ psepList out) :
    psepList xs ∗ psepList acc ⊣⊢ psepList out := h

/-- Close top-level flattening `P ⊣⊢ psepList atoms` from accumulator proof. -/
theorem flatten_finish {P : PProp} {atoms : List PProp}
    (h : P ∗ psepList [] ⊣⊢ psepList atoms) : P ⊣⊢ psepList atoms :=
  (psep_emp_right P).symm.trans h

/-- O(1) cons step for extracting atom `X` from `psepList (hd :: rest)`. -/
theorem extract_cons_step {hd X : PProp} {rest rest' : List PProp}
    (h : psepList rest ⊣⊢ X ∗ psepList rest') :
    psepList (hd :: rest) ⊣⊢ X ∗ psepList (hd :: rest') :=
  (psep_congr (Equiv.refl hd) h).trans (psep_left_comm hd X (psepList rest'))

/-- Cancel identical head atoms across two `psepList`s. -/
theorem cancel_head_step {X : PProp} {ls rs : List PProp}
    (h : psepList ls ⊢ psepList rs) :
    X ∗ psepList ls ⊢ X ∗ psepList rs :=
  psep_mono_right h

/-- Duplicate a `Duplicable` head atom while cancelling one copy against RHS. -/
theorem cancel_dup_head_step {X : PProp} [Duplicable X] {ls rs : List PProp}
    (h : psepList (X :: ls) ⊢ psepList rs) :
    X ∗ psepList ls ⊢ X ∗ psepList rs :=
  (psep_mono_left (duplicable_dup X)).trans <|
    (psep_assoc X X (psepList ls)).mp.trans (psep_mono_right h)

/-- Split an atom `A` into `B ∗ C` at the head of a `psepList` using an entailment `A ⊢ B ∗ C`. -/
theorem split_head_step {A B C : PProp} {ls rs : List PProp}
    (hsplit : A ⊢ B ∗ C)
    (hrest : psepList (C :: ls) ⊢ psepList rs) :
    A ∗ psepList ls ⊢ B ∗ psepList rs :=
  (psep_mono_left hsplit).trans <|
    (psep_assoc B C (psepList ls)).mp.trans (psep_mono_right hrest)

/-- Focus any element at index `i` of a `psepList` with a magic-wand restoration token. -/
theorem psepList_focus_wand {xs : List PProp} {i : Nat} (hi : i < xs.length) :
    psepList xs ⊢ xs[i] ∗ pforall fun A' => A' -∗ psepList (xs.set i A') := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, psepList_cons]
      refine psep_mono_right (pforall_intro fun A' => pwand_intro ?_)
      exact (psep_comm (psepList rest) A').mp
    | succ k =>
      simp only [List.getElem_cons_succ, List.set_cons_succ, psepList_cons]
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hsub := ih hk
      refine (psep_mono_right hsub).trans ?_
      refine (psep_left_comm a rest[k] _).mp.trans ?_
      refine psep_mono_right ?_
      refine (psep_comm a _).mp.trans ?_
      refine pforall_intro fun A' => pwand_intro ?_
      have hmp := pwand_mp A' (psepList (rest.set k A'))
      calc ((pforall fun A'' => A'' -∗ psepList (rest.set k A'')) ∗ a) ∗ A'
          ⊢ (a ∗ pforall fun A'' => A'' -∗ psepList (rest.set k A'')) ∗ A' :=
              psep_mono_left (psep_comm _ a).mp
        _ ⊢ a ∗ ((pforall fun A'' => A'' -∗ psepList (rest.set k A'')) ∗ A') :=
              (psep_assoc a _ A').mp
        _ ⊢ a ∗ ((A' -∗ psepList (rest.set k A')) ∗ A') :=
              psep_mono_right (psep_mono_left (pforall_elim A'))
        _ ⊢ a ∗ psepList (rest.set k A') := psep_mono_right hmp

/-! ## Symbolic-State Judgment (`PCMSt`) & Magic-Wand Borrow Execution -/

/-- `PCMSt m P F`: concrete memory `m` contains a heaplet satisfying `P`, composed
compatibly with an arbitrary frame `F`. -/
def PCMSt (m : Mem) (P : PProp) (F : Heaplet) : Prop :=
  ∃ h, P h ∧ Heaplet.Holds m h F

theorem PCMSt.conseq {m : Mem} {P Q : PProp} {F : Heaplet}
    (hs : PCMSt m P F) (he : P ⊢ Q) : PCMSt m Q F :=
  let ⟨h, hP, hH⟩ := hs
  ⟨h, he h hP, hH⟩

theorem PCMSt.frame_in {m : Mem} {P R : PProp} {F : Heaplet}
    (hs : PCMSt m (P ∗ R) F) :
    ∃ hR, R hR ∧ Heaplet.Compat hR F ∧ PCMSt m P (Heaplet.op hR F) := by
  obtain ⟨_, ⟨hP, hR, hcPR, rfl, hp, hr⟩, hH⟩ := hs
  have hcRF := (Heaplet.compat_op_left hcPR hH.1).1
  exact ⟨hR, hr, hcRF, ⟨hP, hp, hH.assoc_in hcPR⟩⟩

theorem PCMSt.frame_out {m : Mem} {P R : PProp} {hR F : Heaplet}
    (hr : R hR) (hcRF : Heaplet.Compat hR F)
    (hs : PCMSt m P (Heaplet.op hR F)) :
    PCMSt m (P ∗ R) F := by
  obtain ⟨hP, hp, hH⟩ := hs
  obtain ⟨hH', hcPR⟩ := hH.assoc_out hcRF
  exact ⟨Heaplet.op hP hR, ⟨hP, hR, hcPR, rfl, hp, hr⟩, hH'⟩

/-- Frame-preserving concrete step: any operation that transforms `P` under an arbitrary
frame `F'` automatically lifts to `P ∗ R` with `R` framed untouched. -/
theorem PCMSt.frame_step {m m' : Mem} {P P' R : PProp} {F : Heaplet}
    (hs : PCMSt m (P ∗ R) F)
    (hstep : ∀ F', PCMSt m P F' → PCMSt m' P' F') :
    PCMSt m' (P' ∗ R) F := by
  obtain ⟨hR, hr, hcRF, hsP⟩ := hs.frame_in
  exact PCMSt.frame_out hr hcRF (hstep (Heaplet.op hR F) hsP)

/-- Generic magic-wand mutable sub-object borrow rule:
given `Whole ⊢ Part ∗ (∀ x, Part' x -∗ Whole' x)` and a frame-polymorphic helper
transforming `Part` into `∃ x, Part' x` (e.g., mutating a struct field or array element),
automatically frames the wand and reassembles `Whole' x`! -/
theorem PCMSt.borrow_mutate {α : Sort u} {m m' : Mem}
    {Whole Part : PProp} {Part' Whole' : α → PProp} {F : Heaplet}
    (hs : PCMSt m Whole F)
    (hfocus : Whole ⊢ Part ∗ pforall fun x => Part' x -∗ Whole' x)
    (hmut : ∀ F', PCMSt m Part F' → ∃ x, PCMSt m' (Part' x) F') :
    ∃ x, PCMSt m' (Whole' x) F := by
  have hs1 : PCMSt m (Part ∗ pforall fun x => Part' x -∗ Whole' x) F := hs.conseq hfocus
  obtain ⟨hW, hWand, hcWF, hsPart⟩ := hs1.frame_in
  obtain ⟨x, hsPart'⟩ := hmut (Heaplet.op hW F) hsPart
  have hsRe : PCMSt m' (Part' x ∗ pforall fun y => Part' y -∗ Whole' y) F :=
    PCMSt.frame_out hWand hcWF hsPart'
  exact ⟨x, hsRe.conseq ((psep_mono_right (pforall_elim x)).trans (pwand_mp_left (Part' x) (Whole' x)))⟩

/-! ## Embedding Legacy `C99.Logic.HProp` into `PProp` -/

/-- Losslessly embed a legacy whole-block `C99.Logic.HProp` into the byte-granular PCM. -/
def embedHProp (P : C99.Logic.HProp) : PProp :=
  fun h => ∃ pm, h = Heaplet.ofPMem pm ∧ P pm

theorem embedHProp_emp : embedHProp C99.Logic.emp ⊣⊢ pemp := by
  intro h
  constructor
  · rintro ⟨pm, rfl, rfl⟩; exact Heaplet.ofPMem_empty
  · rintro rfl; exact ⟨C99.Logic.PMem.empty, Heaplet.ofPMem_empty.symm, rfl⟩

theorem embedHProp_sep (P Q : C99.Logic.HProp) :
    embedHProp (C99.Logic.sep P Q) ⊣⊢ embedHProp P ∗ embedHProp Q := by
  intro h
  constructor
  · rintro ⟨_, rfl, p1, p2, hd, rfl, hp, hq⟩
    exact ⟨Heaplet.ofPMem p1, Heaplet.ofPMem p2, (Heaplet.ofPMem_compat_iff p1 p2).mpr hd,
      Heaplet.ofPMem_union hd, ⟨p1, rfl, hp⟩, ⟨p2, rfl, hq⟩⟩
  · rintro ⟨h1, h2, hc, rfl, ⟨p1, rfl, hp⟩, ⟨p2, rfl, hq⟩⟩
    have hd := (Heaplet.ofPMem_compat_iff p1 p2).mp hc
    exact ⟨C99.Logic.PMem.union p1 p2, (Heaplet.ofPMem_union hd).symm,
      p1, p2, hd, rfl, hp, hq⟩

theorem embedHProp_sepList (As : List C99.Logic.HProp) :
    embedHProp (C99.Logic.sepList As) ⊣⊢ psepList (As.map embedHProp) := by
  induction As with
  | nil => exact embedHProp_emp
  | cons a as ih =>
    exact (embedHProp_sep a (C99.Logic.sepList as)).trans (psep_congr (Equiv.refl _) ih)

theorem embedHProp_st {m : Mem} {As : List C99.Logic.HProp} {F : C99.Logic.PMem}
    (hS : C99.Logic.St m As F) :
    PCMSt m (psepList (As.map embedHProp)) (Heaplet.ofPMem F) := by
  obtain ⟨pm, hl, hH⟩ := hS
  exact ⟨Heaplet.ofPMem pm, (embedHProp_sepList As).mp _ ⟨pm, rfl, hl⟩, Heaplet.ofPMem_holds hH⟩

end SepLogic.PCM
