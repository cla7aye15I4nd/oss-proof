import Iris
import Logic.Interface.SepAlg

/-!
# A partial commutative monoid as an Iris camera (`Logic.Heap.PcmRA`)

Any `Logic.Interface.SepAlg H` (a monoid whose operation is defined on compatible pairs only)
becomes a discrete unital Iris camera `PcmR H`, so that the heap model the repository already has
(`Logic.Soundness.Heaplet`) is used as Iris ghost state without being rebuilt.

The carrier is `Option H` wrapped in a structure; `none` is the invalid element.
`a • b = some (op a b)` when `compat a b`, and invalid otherwise. The core is constantly the unit,
so no element other than the unit is persistent.
-/

namespace Logic

open Iris Logic.Interface

local stepindex Nat

/-- Totalised carrier of a `SepAlg`; `car = none` is the invalid element. -/
structure PcmR (H : Type) where
  car : Option H

namespace PcmR

/-- Injection of a valid element. -/
def ok {H : Type} (h : H) : PcmR H := ⟨some h⟩
/-- The invalid element. -/
def bot {H : Type} : PcmR H := ⟨none⟩

/-- An element is the invalid one or the injection of a valid one. -/
theorem cases_on' {H : Type} (x : PcmR H) : x = bot ∨ ∃ a, x = ok a := by
  cases x with | mk c => cases c with
    | none => exact .inl rfl
    | some a => exact .inr ⟨a, rfl⟩

theorem ok_ne_bot {H : Type} (a : H) : (ok a : PcmR H) ≠ bot := by simp [ok, bot]
theorem ok_inj {H : Type} {a b : H} (h : (ok a : PcmR H) = ok b) : a = b := by
  simpa [ok] using h

open Classical
noncomputable section

variable {H : Type} [SepAlg H]

/-- Composition: defined on compatible valid elements, invalid otherwise. -/
def mul (x y : PcmR H) : PcmR H :=
  match x.car, y.car with
  | some a, some b => if SepAlg.compat a b then ok (SepAlg.op a b) else bot
  | _, _ => bot

/-- Validity: every element but `bot`. -/
def IsValid (x : PcmR H) : Prop := x.car.isSome

theorem mul_ok_ok (a b : H) :
    mul (ok a) (ok b) = if SepAlg.compat a b then ok (SepAlg.op a b) else bot := by
  simp [mul, ok]

theorem mul_ok_of_compat {a b : H} (h : SepAlg.compat a b) :
    mul (ok a) (ok b) = ok (SepAlg.op a b) := by
  simp [mul_ok_ok, h]

theorem mul_ok_of_not_compat {a b : H} (h : ¬ SepAlg.compat a b) :
    mul (ok a) (ok b) = bot := by
  simp [mul_ok_ok, h]

theorem mul_bot_left (y : PcmR H) : mul bot y = bot := by simp [mul, bot]
theorem mul_bot_right (x : PcmR H) : mul x bot = bot := by
  cases x with | mk c => cases c <;> simp [mul, bot]

theorem mul_comm (x y : PcmR H) : mul x y = mul y x := by
  rcases cases_on' x with rfl | ⟨a, rfl⟩
  · rw [mul_bot_left, mul_bot_right]
  rcases cases_on' y with rfl | ⟨b, rfl⟩
  · rw [mul_bot_left, mul_bot_right]
  · rw [mul_ok_ok, mul_ok_ok]
    by_cases h : SepAlg.compat a b
    · have h' := SepAlg.compat_symm _ _ h
      simp [h, h', SepAlg.op_comm a b h]
    · have h' : ¬ SepAlg.compat b a := fun hb => h (SepAlg.compat_symm _ _ hb)
      simp [h, h']

/-- The reverse direction of `SepAlg.compat_assoc`, derived by symmetry. -/
theorem compat_assoc_rev {a b c : H} (hbc : SepAlg.compat b c)
    (habc : SepAlg.compat a (SepAlg.op b c)) :
    SepAlg.compat a b ∧ SepAlg.compat (SepAlg.op a b) c := by
  have hcb := SepAlg.compat_symm _ _ hbc
  have h1 : SepAlg.compat (SepAlg.op c b) a := by
    rw [← SepAlg.op_comm b c hbc]; exact SepAlg.compat_symm _ _ habc
  obtain ⟨hba, hcba⟩ := SepAlg.compat_assoc c b a hcb h1
  have hab := SepAlg.compat_symm _ _ hba
  refine ⟨hab, ?_⟩
  rw [SepAlg.op_comm a b hab]; exact SepAlg.compat_symm _ _ hcba

theorem mul_assoc (x y z : PcmR H) : mul x (mul y z) = mul (mul x y) z := by
  rcases cases_on' x with rfl | ⟨a, rfl⟩
  · simp [mul_bot_left]
  rcases cases_on' y with rfl | ⟨b, rfl⟩
  · simp [mul_bot_left, mul_bot_right]
  rcases cases_on' z with rfl | ⟨c, rfl⟩
  · simp [mul_bot_right]
  by_cases hbc : SepAlg.compat b c
  · by_cases habc : SepAlg.compat a (SepAlg.op b c)
    · obtain ⟨hab, hab_c⟩ := compat_assoc_rev hbc habc
      rw [mul_ok_of_compat hbc, mul_ok_of_compat habc, mul_ok_of_compat hab,
        mul_ok_of_compat hab_c, SepAlg.op_assoc a b c hab hab_c]
    · rw [mul_ok_of_compat hbc, mul_ok_of_not_compat habc]
      by_cases hab : SepAlg.compat a b
      · rw [mul_ok_of_compat hab]
        have : ¬ SepAlg.compat (SepAlg.op a b) c := fun h =>
          habc (SepAlg.compat_assoc a b c hab h).2
        rw [mul_ok_of_not_compat this]
      · rw [mul_ok_of_not_compat hab, mul_bot_left]
  · rw [mul_ok_of_not_compat hbc, mul_bot_right]
    by_cases hab : SepAlg.compat a b
    · rw [mul_ok_of_compat hab]
      have : ¬ SepAlg.compat (SepAlg.op a b) c := fun h =>
        hbc (SepAlg.compat_assoc a b c hab h).1
      rw [mul_ok_of_not_compat this]
    · rw [mul_ok_of_not_compat hab, mul_bot_left]

theorem unit_mul (x : PcmR H) : mul (ok SepAlg.emp) x = x := by
  rcases cases_on' x with rfl | ⟨a, rfl⟩
  · exact mul_bot_right _
  · rw [mul_ok_of_compat (SepAlg.compat_emp_left a), SepAlg.op_emp_left]

theorem valid_mul_left (x y : PcmR H) (h : IsValid (mul x y)) : IsValid x := by
  rcases cases_on' x with rfl | ⟨a, rfl⟩
  · rw [mul_bot_left] at h; exact h
  · rfl

/-- A valid product is a product of compatible valid elements. -/
theorem valid_mul_iff {x y : PcmR H} :
    IsValid (mul x y) ↔ ∃ a b, x = ok a ∧ y = ok b ∧ SepAlg.compat a b := by
  constructor
  · intro h
    rcases cases_on' x with rfl | ⟨a, rfl⟩
    · rw [mul_bot_left] at h; cases h
    rcases cases_on' y with rfl | ⟨b, rfl⟩
    · rw [mul_bot_right] at h; cases h
    refine ⟨a, b, rfl, rfl, ?_⟩
    by_cases hc : SepAlg.compat a b
    · exact hc
    · rw [mul_ok_of_not_compat hc] at h; cases h
  · rintro ⟨a, b, rfl, rfl, hc⟩
    rw [mul_ok_of_compat hc]; rfl

instance : COFE (PcmR H) := COFE.ofDiscrete _
instance : OFE.Discrete (PcmR H) := ⟨fun h => h⟩

instance instCMRA : CMRA (PcmR H) :=
  CMRA.ofDiscreteTotal (fun _ => ok SepAlg.emp) mul IsValid
    mul_assoc mul_comm unit_mul (fun _ => rfl) valid_mul_left
    (fun _ _ => ⟨ok SepAlg.emp, (unit_mul _).symm⟩)

instance : IsTotal (PcmR H) where
  total _ := ⟨ok SepAlg.emp, rfl⟩

instance instUCMRA : UCMRA (PcmR H) :=
  UORA.ofUCMRAData {
    unit := ok SepAlg.emp
    unit_valid := rfl
    unit_left_id := unit_mul _
    pcore_unit := rfl }

instance : ORA.Discrete (PcmR H) := by
  unfold instUCMRA instCMRA; infer_instance

theorem valid_def (x : PcmR H) : ✓ x ↔ IsValid x := Iff.rfl

/-- Local update replacing fragment `h` by `h'` under the same frame `F`: sound whenever every
frame `c` that could stand for `F` next to `h` is still compatible with `h'` and composes to the
same whole. -/
theorem local_update {h h' F : H} (_hc' : SepAlg.compat h' F)
    (hfp : ∀ c, SepAlg.compat h c → SepAlg.op h c = SepAlg.op h F →
      SepAlg.compat h' c ∧ SepAlg.op h' c = SepAlg.op h' F) :
    ((ok (SepAlg.op h F) : PcmR H), ok h) ~l~> (ok (SepAlg.op h' F), ok h') := by
  intro n mz _ heq
  have heq' : ok (SepAlg.op h F) = (ok h : PcmR H) •? mz := heq
  refine ⟨(rfl : IsValid (ok (SepAlg.op h' F))), ?_⟩
  cases mz with
  | none =>
    have h1 : SepAlg.op h F = h := ok_inj heq'
    have := hfp SepAlg.emp (SepAlg.compat_emp_right h) (by rw [SepAlg.op_emp_right, h1])
    show ok (SepAlg.op h' F) = ok h'
    rw [← this.2, SepAlg.op_emp_right]
  | some z =>
    have h1 : ok (SepAlg.op h F) = mul (ok h) z := heq'
    rcases cases_on' z with rfl | ⟨c, rfl⟩
    · rw [mul_bot_right] at h1; exact absurd h1 (ok_ne_bot _)
    · by_cases hc : SepAlg.compat h c
      · rw [mul_ok_of_compat hc] at h1
        obtain ⟨hc2, he2⟩ := hfp c hc (ok_inj h1).symm
        show ok (SepAlg.op h' F) = mul (ok h') (ok c)
        rw [mul_ok_of_compat hc2, he2]
      · rw [mul_ok_of_not_compat hc] at h1; exact absurd h1 (ok_ne_bot _)

end

end PcmR

end Logic
