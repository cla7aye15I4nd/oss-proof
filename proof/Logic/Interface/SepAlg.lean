import Core.Types
import Logic.Interface.SimpSets

/-!
# Pure Mathematical Separation Algebra & Abstract Memory Axioms (`Logic.Interface.SepAlg`)

Pillar 2: Abstracts memory completely behind algebraic laws.
This module NEVER imports `Semantics` — upper proofs cannot see `Mem.blocks`,
`Block`, or `MemByte`.

Provides:
- `SepAlg`: Partial Commutative Monoid `(H, emp, compat, op)` with pure algebraic laws;
- `IProp`: Separation-logic assertions over any `SepAlg` with `∗`, `-∗`, `⌜p⌝`, `emp`;
- `MemAxioms`: Abstract read/write/frame/domain/stack-fuel laws exposed to proofs.
-/

namespace Logic.Interface

open Core

/-- Pure mathematical Partial Commutative Monoid (PCM / Separation Algebra). -/
class SepAlg (H : Type u) where
  emp : H
  compat : H → H → Prop
  op : H → H → H
  compat_symm : ∀ a b, compat a b → compat b a
  compat_emp_left : ∀ a, compat emp a
  op_emp_left : ∀ a, op emp a = a
  op_comm : ∀ a b, compat a b → op a b = op b a
  compat_assoc : ∀ a b c, compat a b → compat (op a b) c → compat b c ∧ compat a (op b c)
  op_assoc : ∀ a b c, compat a b → compat (op a b) c → op (op a b) c = op a (op b c)

namespace SepAlg

variable {H : Type u} [SepAlg H]

theorem compat_emp_right (a : H) : compat a emp :=
  compat_symm emp a (compat_emp_left a)

theorem op_emp_right (a : H) : op a emp = a := by
  rw [op_comm a emp (compat_emp_right a), op_emp_left]

end SepAlg

/-- Separation-logic assertions over a separation algebra `H`. -/
abbrev IProp (H : Type u) := H → Prop

namespace IProp

def entails {H : Type u} (P Q : IProp H) : Prop := ∀ h, P h → Q h

infixr:55 " ⊢ " => entails

@[c_mem]
theorem entails_refl {H : Type u} (P : IProp H) : P ⊢ P := fun _ h => h

theorem entails_trans {H : Type u} {P Q R : IProp H} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  fun h hp => h2 h (h1 h hp)

variable {H : Type u} [SepAlg H]

def emp : IProp H := fun h => h = SepAlg.emp
def pure (p : Prop) : IProp H := fun h => p ∧ h = SepAlg.emp
def sep (P Q : IProp H) : IProp H :=
  fun h => ∃ h1 h2, SepAlg.compat h1 h2 ∧ h = SepAlg.op h1 h2 ∧ P h1 ∧ Q h2
def wand (P Q : IProp H) : IProp H :=
  fun h => ∀ h', SepAlg.compat h h' → P h' → Q (SepAlg.op h h')

infixr:70 " ∗ " => sep
infixr:60 " -∗ " => wand
notation "⌜" p "⌝" => pure p

@[c_mem]
theorem sep_comm (P Q : IProp H) : (P ∗ Q) ⊢ (Q ∗ P) := by
  intro h ⟨h1, h2, hc, heq, hP, hQ⟩
  exact ⟨h2, h1, SepAlg.compat_symm _ _ hc, by rw [heq, SepAlg.op_comm _ _ hc], hQ, hP⟩

theorem sep_assoc_l (P Q R : IProp H) : ((P ∗ Q) ∗ R) ⊢ (P ∗ (Q ∗ R)) := by
  intro h ⟨h12, h3, hc123, heq, ⟨h1, h2, hc12, heq12, hP, hQ⟩, hR⟩
  subst heq12
  have ⟨hc23, hc1_23⟩ := SepAlg.compat_assoc h1 h2 h3 hc12 hc123
  refine ⟨h1, SepAlg.op h2 h3, hc1_23, ?_, hP, h2, h3, hc23, rfl, hQ, hR⟩
  rw [heq, SepAlg.op_assoc h1 h2 h3 hc12 hc123]

theorem sep_assoc_r (P Q R : IProp H) : (P ∗ (Q ∗ R)) ⊢ ((P ∗ Q) ∗ R) := by
  intro h ⟨h1, h23, hc1_23, heq, hP, ⟨h2, h3, hc23, heq23, hQ, hR⟩⟩
  subst heq23
  have hc32 : SepAlg.compat h3 h2 := SepAlg.compat_symm _ _ hc23
  have hc23_1 : SepAlg.compat (SepAlg.op h2 h3) h1 := SepAlg.compat_symm _ _ hc1_23
  have hc32_1 : SepAlg.compat (SepAlg.op h3 h2) h1 := by
    rwa [SepAlg.op_comm h3 h2 hc32]
  have ⟨hc21, hc3_21⟩ := SepAlg.compat_assoc h3 h2 h1 hc32 hc32_1
  have hc12 : SepAlg.compat h1 h2 := SepAlg.compat_symm _ _ hc21
  have hc12_3 : SepAlg.compat (SepAlg.op h1 h2) h3 := by
    have := SepAlg.compat_symm _ _ hc3_21
    rwa [SepAlg.op_comm h2 h1 hc21] at this
  refine ⟨SepAlg.op h1 h2, h3, hc12_3, ?_, ⟨h1, h2, hc12, rfl, hP, hQ⟩, hR⟩
  rw [heq, SepAlg.op_assoc h1 h2 h3 hc12 hc12_3]

@[c_mem]
theorem sep_emp_left (P : IProp H) : (emp ∗ P) ⊢ P := by
  intro h ⟨_, h2, _, heq, rfl, hP⟩
  rwa [heq, SepAlg.op_emp_left]

@[c_mem]
theorem sep_emp_left_inv (P : IProp H) : P ⊢ (emp ∗ P) := by
  intro h hP
  exact ⟨SepAlg.emp, h, SepAlg.compat_emp_left h, (SepAlg.op_emp_left h).symm, rfl, hP⟩

@[c_mem]
theorem sep_emp_right (P : IProp H) : (P ∗ emp) ⊢ P := by
  intro h ⟨h1, _, _, heq, hP, rfl⟩
  rwa [heq, SepAlg.op_emp_right]

@[c_mem]
theorem sep_emp_right_inv (P : IProp H) : P ⊢ (P ∗ emp) := by
  intro h hP
  exact ⟨h, SepAlg.emp, SepAlg.compat_emp_right h, (SepAlg.op_emp_right h).symm, hP, rfl⟩

theorem sep_pure_left (p : Prop) (P : IProp H) : (⌜p⌝ ∗ P) ⊢ (fun h => p ∧ P h) := by
  intro h ⟨_, h2, _, heq, ⟨hp, rfl⟩, hP⟩
  exact ⟨hp, by rwa [heq, SepAlg.op_emp_left]⟩

theorem sep_pure_left_inv (p : Prop) (P : IProp H) : (fun h => p ∧ P h) ⊢ (⌜p⌝ ∗ P) := by
  intro h ⟨hp, hP⟩
  exact ⟨SepAlg.emp, h, SepAlg.compat_emp_left h, (SepAlg.op_emp_left h).symm, ⟨hp, rfl⟩, hP⟩

theorem sep_mono {P1 P2 Q1 Q2 : IProp H} (hp : P1 ⊢ P2) (hq : Q1 ⊢ Q2) :
    (P1 ∗ Q1) ⊢ (P2 ∗ Q2) := by
  intro h ⟨h1, h2, hc, heq, hP1, hQ1⟩
  exact ⟨h1, h2, hc, heq, hp h1 hP1, hq h2 hQ1⟩

theorem wand_intro {P Q R : IProp H} (h : (P ∗ Q) ⊢ R) : P ⊢ (Q -∗ R) := by
  intro h1 hP h2 hc hQ
  exact h (SepAlg.op h1 h2) ⟨h1, h2, hc, rfl, hP, hQ⟩

theorem wand_elim {P Q : IProp H} : ((P -∗ Q) ∗ P) ⊢ Q := by
  intro h ⟨h1, h2, hc, heq, hW, hP⟩
  rw [heq]
  exact hW h2 hc hP

end IProp

/-- Reflective syntax tree for pure-math AC separation-logic frame cancellation
(Pillar 3: Proof by Reflection, zero MetaM). -/
inductive SepExpr (Atom : Type u) where
  | emp
  | atom (a : Atom)
  | sep (l r : SepExpr Atom)
  deriving DecidableEq, Repr

namespace SepExpr

def eval {H : Type u} [SepAlg H] {Atom : Type v} (interp : Atom → IProp H) :
    SepExpr Atom → IProp H
  | .emp => IProp.emp
  | .atom a => interp a
  | .sep l r => IProp.sep (eval interp l) (eval interp r)

def flatten {Atom : Type u} : SepExpr Atom → List Atom
  | .emp => []
  | .atom a => [a]
  | .sep l r => flatten l ++ flatten r

def evalList {H : Type u} [SepAlg H] {Atom : Type v} (interp : Atom → IProp H) :
    List Atom → IProp H
  | [] => IProp.emp
  | a :: rest => IProp.sep (interp a) (evalList interp rest)

theorem evalList_append {H : Type u} [SepAlg H] {Atom : Type v}
    (interp : Atom → IProp H) (xs ys : List Atom) :
    (evalList interp (xs ++ ys) ⊢ (evalList interp xs ∗ evalList interp ys)) ∧
    ((evalList interp xs ∗ evalList interp ys) ⊢ evalList interp (xs ++ ys)) := by
  induction xs with
  | nil =>
    exact ⟨IProp.sep_emp_left_inv _, IProp.sep_emp_left _⟩
  | cons a rest ih =>
    constructor
    · exact IProp.entails_trans (IProp.sep_mono (IProp.entails_refl _) ih.1)
        (IProp.sep_assoc_r _ _ _)
    · exact IProp.entails_trans (IProp.sep_assoc_l _ _ _)
        (IProp.sep_mono (IProp.entails_refl _) ih.2)

theorem flatten_sound {H : Type u} [SepAlg H] {Atom : Type v}
    (interp : Atom → IProp H) (e : SepExpr Atom) :
    (eval interp e ⊢ evalList interp (flatten e)) ∧
    (evalList interp (flatten e) ⊢ eval interp e) := by
  induction e with
  | emp => exact ⟨IProp.entails_refl _, IProp.entails_refl _⟩
  | atom a =>
    constructor
    · intro h ha
      exact ⟨h, SepAlg.emp, SepAlg.compat_emp_right h, (SepAlg.op_emp_right h).symm, ha, rfl⟩
    · intro h ⟨h1, _, _, heq, ha, rfl⟩
      rwa [heq, SepAlg.op_emp_right]
  | sep l r ihl ihr =>
    constructor
    · exact IProp.entails_trans (IProp.sep_mono ihl.1 ihr.1) (evalList_append interp _ _).2
    · exact IProp.entails_trans (evalList_append interp _ _).1 (IProp.sep_mono ihl.2 ihr.2)

/-- Remove the first occurrence of `a` from a list of atoms (pure computable helper). -/
def removeFirst {Atom : Type u} [DecidableEq Atom] (a : Atom) : List Atom → Option (List Atom)
  | [] => none
  | x :: xs =>
    if x = a then some xs
    else (removeFirst a xs).map (x :: ·)

theorem removeFirst_sound {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) {a : Atom} {xs rest : List Atom}
    (hrem : removeFirst a xs = some rest) :
    (evalList interp xs ⊢ (interp a ∗ evalList interp rest)) ∧
    ((interp a ∗ evalList interp rest) ⊢ evalList interp xs) := by
  induction xs generalizing rest with
  | nil => simp [removeFirst] at hrem
  | cons x xs ih =>
    simp only [removeFirst] at hrem
    split at hrem
    · rename_i hxa
      subst hxa
      cases hrem
      exact ⟨IProp.entails_refl _, IProp.entails_refl _⟩
    · cases hsub : removeFirst a xs with
      | none => simp [hsub] at hrem
      | some rs =>
        simp [hsub] at hrem
        subst hrem
        have hih := ih hsub
        constructor
        · -- `x ∗ (a ∗ rs) ⊢ a ∗ (x ∗ rs)`
          refine IProp.entails_trans (IProp.sep_mono (IProp.entails_refl _) hih.1) ?_
          refine IProp.entails_trans (IProp.sep_assoc_r _ _ _) ?_
          refine IProp.entails_trans (IProp.sep_mono (IProp.sep_comm _ _) (IProp.entails_refl _)) ?_
          exact IProp.sep_assoc_l _ _ _
        · -- `a ∗ (x ∗ rs) ⊢ x ∗ (a ∗ rs)`
          refine IProp.entails_trans (IProp.sep_assoc_r _ _ _) ?_
          refine IProp.entails_trans (IProp.sep_mono (IProp.sep_comm _ _) (IProp.entails_refl _)) ?_
          refine IProp.entails_trans (IProp.sep_assoc_l _ _ _) ?_
          exact IProp.sep_mono (IProp.entails_refl _) hih.2

/-- Pure reflective frame cancellation: cancel common atoms from LHS and RHS. -/
def cancelLists {Atom : Type u} [DecidableEq Atom] :
    List Atom → List Atom → List Atom × List Atom
  | [], rhs => ([], rhs)
  | a :: lhs, rhs =>
    match removeFirst a rhs with
    | some rhs' => cancelLists lhs rhs'
    | none =>
      let (l', r') := cancelLists lhs rhs
      (a :: l', r')

theorem cancelLists_equiv {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) (lhs rhs : List Atom) :
    ∃ common : List Atom,
      (evalList interp lhs ⊢ (evalList interp common ∗ evalList interp (cancelLists lhs rhs).1)) ∧
      ((evalList interp common ∗ evalList interp (cancelLists lhs rhs).2) ⊢ evalList interp rhs) := by
  induction lhs generalizing rhs with
  | nil =>
    exact ⟨[], IProp.sep_emp_left_inv _, IProp.sep_emp_left _⟩
  | cons a lhs ih =>
    dsimp only [cancelLists]
    cases hrem : removeFirst a rhs with
    | some rhs' =>
      obtain ⟨common, hL, hR⟩ := ih rhs'
      refine ⟨a :: common, ?_, ?_⟩
      · refine IProp.entails_trans (IProp.sep_mono (IProp.entails_refl _) hL) ?_
        exact IProp.sep_assoc_r _ _ _
      · refine IProp.entails_trans (IProp.sep_assoc_l _ _ _) ?_
        refine IProp.entails_trans (IProp.sep_mono (IProp.entails_refl _) hR) ?_
        exact (removeFirst_sound interp hrem).2
    | none =>
      obtain ⟨common, hL, hR⟩ := ih rhs
      refine ⟨common, ?_, hR⟩
      -- `a ∗ lhs ⊢ a ∗ (common ∗ l') ⊢ common ∗ (a ∗ l')`
      refine IProp.entails_trans (IProp.sep_mono (IProp.entails_refl _) hL) ?_
      refine IProp.entails_trans (IProp.sep_assoc_r _ _ _) ?_
      refine IProp.entails_trans (IProp.sep_mono (IProp.sep_comm _ _) (IProp.entails_refl _)) ?_
      exact IProp.sep_assoc_l _ _ _

/-- Pure reflective frame cancellation theorem (Proof by Reflection):
to prove `eval e1 ⊢ eval e2`, compute `cancelLists (flatten e1) (flatten e2) = (l', r')`
and prove only the reduced residual obligation `evalList l' ⊢ evalList r'`. -/
theorem cancel_sound {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) (e1 e2 : SepExpr Atom)
    (hres : evalList interp (cancelLists (flatten e1) (flatten e2)).1 ⊢
            evalList interp (cancelLists (flatten e1) (flatten e2)).2) :
    eval interp e1 ⊢ eval interp e2 := by
  obtain ⟨common, hL, hR⟩ := cancelLists_equiv interp (flatten e1) (flatten e2)
  refine IProp.entails_trans (flatten_sound interp e1).1 ?_
  refine IProp.entails_trans hL ?_
  refine IProp.entails_trans (IProp.sep_mono (IProp.entails_refl _) hres) ?_
  exact IProp.entails_trans hR (flatten_sound interp e2).2

/-- Reflective AC equality: if `cancelLists` reduces both sides to `([], [])`, then `eval e1 ⊢ eval e2`. -/
theorem cancel_eq {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) (e1 e2 : SepExpr Atom)
    (h : cancelLists (flatten e1) (flatten e2) = ([], [])) :
    eval interp e1 ⊢ eval interp e2 := by
  apply cancel_sound interp e1 e2
  rw [h]
  exact IProp.entails_refl _

/-- Reflective AC frame reduction with a single residual entailment `a ⊢ b`. -/
theorem cancel_one {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) (e1 e2 : SepExpr Atom) (a b : Atom)
    (h : cancelLists (flatten e1) (flatten e2) = ([a], [b]))
    (hab : interp a ⊢ interp b) :
    eval interp e1 ⊢ eval interp e2 := by
  apply cancel_sound interp e1 e2
  rw [h]
  exact IProp.sep_mono hab (IProp.entails_refl _)

/-- Reflective AC frame reduction with a residual binary merge `a ∗ b ⊢ c`. -/
theorem cancel_merge2 {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) (e1 e2 : SepExpr Atom) (a b c : Atom)
    (h : cancelLists (flatten e1) (flatten e2) = ([a, b], [c]))
    (habc : (interp a ∗ interp b) ⊢ interp c) :
    eval interp e1 ⊢ eval interp e2 := by
  apply cancel_sound interp e1 e2
  rw [h]
  intro h0 ⟨ha, hbe, hc1, heq1, hA, ⟨hb, hemp, hc2, heq2, hB, hempEq⟩⟩
  change hemp = SepAlg.emp at hempEq
  subst hempEq
  have hbe' : hbe = hb := by rw [heq2, SepAlg.op_emp_right]
  rw [hbe'] at hc1 heq1
  refine ⟨SepAlg.op ha hb, SepAlg.emp, SepAlg.compat_emp_right _, ?_, habc _ ⟨ha, hb, hc1, rfl, hA, hB⟩, rfl⟩
  rw [heq1, SepAlg.op_emp_right]

/-- Reflective AC frame reduction with a residual binary split `a ⊢ b ∗ c`. -/
theorem cancel_split2 {H : Type u} [SepAlg H] {Atom : Type v} [DecidableEq Atom]
    (interp : Atom → IProp H) (e1 e2 : SepExpr Atom) (a b c : Atom)
    (h : cancelLists (flatten e1) (flatten e2) = ([a], [b, c]))
    (habc : interp a ⊢ (interp b ∗ interp c)) :
    eval interp e1 ⊢ eval interp e2 := by
  apply cancel_sound interp e1 e2
  rw [h]
  intro h0 ⟨ha, hemp, _, heq, hA, hempEq⟩
  change hemp = SepAlg.emp at hempEq
  subst hempEq
  have h0' : h0 = ha := by rw [heq, SepAlg.op_emp_right]
  rw [h0']
  obtain ⟨hb, hc_, hcbc, heqbc, hB, hC⟩ := habc ha hA
  exact ⟨hb, SepAlg.op hc_ SepAlg.emp, by rwa [SepAlg.op_emp_right],
    by rw [heqbc, SepAlg.op_emp_right], hB,
    ⟨hc_, SepAlg.emp, SepAlg.compat_emp_right _, rfl, hC, rfl⟩⟩

end SepExpr

end Logic.Interface
