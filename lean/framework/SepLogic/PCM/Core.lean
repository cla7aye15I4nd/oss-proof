import SepLogic.Heap

/-!
# Byte-Granular Fractional-Permission PCM (`SepLogic.PCM.Core`)

Layer-2 logical resource algebra (Partial Commutative Monoid) over `Machine.Mem`,
adding zero lines to the trusted computing base:

1. **Fractional Permissions (`Frac`)** in `(0, 1]` represented canonically as reduced
   positive rationals `num / den` (`0 < num ≤ den`, `gcd num den = 1`), supporting
   arbitrary read-only sharing (`split`, `half`) and exclusive write access (`full`).
2. **Block Metadata & Heaplet PCM (`BlockMeta`, `Heaplet`)** separating three
   orthogonal resources per allocation:
   - per-byte fractional ownership (`bytes : BlockId × Nat → Option (Frac × MemByte)`),
   - persistent / duplicable block metadata (`meta : BlockId → Option BlockMeta`),
   - exclusive deallocation authority (`dealloc : BlockId → Option (Nat × AllocKind)`).
3. **Concrete Memory Interpretation (`Heaplet.Holds m h F`)** with sub-block framing
   for `readBytes`, `writeBytes`, `alloc`, `free`, `freeStack`, a bridge to
   `C99.Spec.FramePreserved`, and a lossless embedding `Heaplet.ofPMem` from legacy
   whole-block `C99.Logic.PMem`.
-/

namespace SepLogic.PCM

open Machine C99 C99.Proof C99.Spec

/-! ## Fractional Permissions in `(0, 1]` -/

/-- Canonical positive rational fractional permission `num / den ∈ (0, 1]`. -/
structure Frac where
  num : Nat
  den : Nat
  numPos : 0 < num
  numLeDen : num ≤ den
  coprime : Nat.gcd num den = 1
  deriving DecidableEq

namespace Frac

theorem denPos (q : Frac) : 0 < q.den :=
  Nat.lt_of_lt_of_le q.numPos q.numLeDen

private theorem gcd_div_coprime {a b : Nat} (ha : 0 < a) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hmul : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = Nat.gcd a b := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  have h1 : Nat.gcd a b * Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = Nat.gcd a b * 1 := by
    simpa using hmul
  exact Nat.eq_of_mul_eq_mul_left hg h1

/-- Normalize a positive pair `(a, b)` with `0 < a ≤ b` into a reduced `Frac`. -/
def mkNorm (a b : Nat) (ha : 0 < a) (hab : a ≤ b) : Frac :=
  let g := Nat.gcd a b
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hnumPos : 0 < a / g := by
    rcases hga with ⟨k, hk⟩
    have hkPos : 0 < k := by
      cases k with
      | zero => simp at hk; omega
      | succ k' => exact Nat.succ_pos k'
    rw [hk, Nat.mul_div_cancel_left k hgPos]
    exact hkPos
  have hle : a / g ≤ b / g := Nat.div_le_div_right hab
  ⟨a / g, b / g, hnumPos, hle, gcd_div_coprime ha⟩

theorem mkNorm_cross (a b : Nat) (ha : 0 < a) (hab : a ≤ b) :
    (mkNorm a b ha hab).num * b = a * (mkNorm a b ha hab).den := by
  dsimp [mkNorm]
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hgPos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  apply Nat.eq_of_mul_eq_mul_left hgPos
  calc Nat.gcd a b * (a / Nat.gcd a b * b)
      = (Nat.gcd a b * (a / Nat.gcd a b)) * b := by ac_rfl
    _ = a * b := by rw [Nat.mul_div_cancel' hga]
    _ = a * (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [Nat.mul_div_cancel' hgb]
    _ = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by ac_rfl

theorem eq_of_cross_mul {q1 q2 : Frac} (h : q1.num * q2.den = q2.num * q1.den) : q1 = q2 := by
  have hc1 : Nat.Coprime q1.num q1.den := q1.coprime
  have hc2 : Nat.Coprime q2.num q2.den := q2.coprime
  have hdvd12 : q1.num ∣ q2.num := by
    have hmul : q1.num ∣ q2.num * q1.den := ⟨q2.den, h.symm⟩
    exact hc1.dvd_of_dvd_mul_right hmul
  have hdvd21 : q2.num ∣ q1.num := by
    have hmul : q2.num ∣ q1.num * q2.den := ⟨q1.den, h⟩
    exact hc2.dvd_of_dvd_mul_right hmul
  have hnum : q1.num = q2.num := Nat.dvd_antisymm hdvd12 hdvd21
  have hden : q2.den = q1.den := Nat.eq_of_mul_eq_mul_left q1.numPos (by rw [← hnum] at h; exact h)
  cases q1; cases q2
  simp only at hnum hden
  subst hnum; subst hden; rfl

/-- Full (exclusive write) permission `1`. -/
def full : Frac := ⟨1, 1, by decide, by decide, by decide⟩

/-- Half (read-only shared) permission `1/2`. -/
def half : Frac := ⟨1, 2, by decide, by decide, by decide⟩

instance : Inhabited Frac := ⟨full⟩

/-- Halve a fractional permission: `q ↦ q / 2`. -/
def halfOf (q : Frac) : Frac :=
  mkNorm q.num (2 * q.den) q.numPos (by have := q.numLeDen; omega)

/-- Split a fractional permission into two equal halves: `q ↦ (q/2, q/2)`. -/
def split (q : Frac) : Frac × Frac := (halfOf q, halfOf q)

/-- Divide a fractional permission by a positive natural number `n`: `q ↦ q / n`. -/
def divNat (q : Frac) (n : Nat) (hn : 0 < n) : Frac :=
  mkNorm q.num (n * q.den) q.numPos (by
    have hle : q.den ≤ n * q.den := Nat.le_mul_of_pos_left q.den hn
    exact Nat.le_trans q.numLeDen hle)

/-- Fractional compatibility: `q1 + q2 ≤ 1`. -/
def Compat (q1 q2 : Frac) : Prop :=
  q1.num * q2.den + q2.num * q1.den ≤ q1.den * q2.den

instance : DecidableRel Compat := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))

/-- Fractional addition saturating at `full` (`min (q1 + q2) 1`).
Matches exact rational addition whenever `Compat q1 q2`, and is unconditionally
commutative and associative. -/
def add (q1 q2 : Frac) : Frac :=
  let n := q1.num * q2.den + q2.num * q1.den
  let d := q1.den * q2.den
  if h : n ≤ d then
    mkNorm n d (Nat.add_pos_left (Nat.mul_pos q1.numPos q2.denPos) _) h
  else
    full

theorem Compat.symm {q1 q2 : Frac} (h : Compat q1 q2) : Compat q2 q1 := by
  unfold Compat at h ⊢
  rw [Nat.add_comm, Nat.mul_comm q2.den q1.den]
  exact h

theorem add_cross {q1 q2 : Frac} (hc : Compat q1 q2) :
    (add q1 q2).num * (q1.den * q2.den) =
      (q1.num * q2.den + q2.num * q1.den) * (add q1 q2).den := by
  have h : q1.num * q2.den + q2.num * q1.den ≤ q1.den * q2.den := hc
  simp only [add, h, ↓reduceDIte]
  exact mkNorm_cross _ _ _ h

theorem add_eq_full_of_not_compat {q1 q2 : Frac} (h : ¬ Compat q1 q2) : add q1 q2 = full := by
  unfold Compat at h
  simp [add, h]

theorem add_comm (q1 q2 : Frac) : add q1 q2 = add q2 q1 := by
  by_cases hc : Compat q1 q2
  · have hc' : Compat q2 q1 := hc.symm
    have h1 := add_cross hc
    have h2 := add_cross hc'
    apply eq_of_cross_mul
    have hd : 0 < q1.den * q2.den := Nat.mul_pos q1.denPos q2.denPos
    apply Nat.eq_of_mul_eq_mul_right hd
    have hlhs : (add q1 q2).num * (add q2 q1).den * (q1.den * q2.den) =
        (add q1 q2).num * (q1.den * q2.den) * (add q2 q1).den := by
      rw [Nat.mul_right_comm]
    have hrhs : (add q2 q1).num * (add q1 q2).den * (q1.den * q2.den) =
        (add q2 q1).num * (q2.den * q1.den) * (add q1 q2).den := by
      rw [Nat.mul_comm q1.den q2.den, Nat.mul_right_comm]
    rw [hlhs, hrhs, h1, h2]
    rw [Nat.add_comm (q1.num * q2.den) (q2.num * q1.den), Nat.mul_right_comm]
  · have hc' : ¬ Compat q2 q1 := fun h => hc h.symm
    rw [add_eq_full_of_not_compat hc, add_eq_full_of_not_compat hc']

theorem not_compat_full_left (q : Frac) : ¬ Compat full q := by
  unfold Compat full
  intro h
  have hpos := q.numPos
  simp only [Nat.one_mul, Nat.mul_one] at h
  omega

theorem not_compat_full_right (q : Frac) : ¬ Compat q full :=
  fun h => not_compat_full_left q h.symm

theorem compat_add_iff_sum_le {q1 q2 q3 : Frac} (h12 : Compat q1 q2) :
    Compat (add q1 q2) q3 ↔
      q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den ≤
        q1.den * q2.den * q3.den := by
  unfold Compat
  have hcr := add_cross h12
  have hd : 0 < q1.den * q2.den := Nat.mul_pos q1.denPos q2.denPos
  have hda : 0 < (add q1 q2).den := (add q1 q2).denPos
  constructor
  · intro h
    have hmul : ((add q1 q2).num * q3.den + q3.num * (add q1 q2).den) * (q1.den * q2.den) ≤
        ((add q1 q2).den * q3.den) * (q1.den * q2.den) := Nat.mul_le_mul_right _ h
    have hl : ((add q1 q2).num * q3.den + q3.num * (add q1 q2).den) * (q1.den * q2.den) =
        (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
          (add q1 q2).den := by
      rw [Nat.add_mul]
      have t1 : (add q1 q2).num * q3.den * (q1.den * q2.den) =
          (add q1 q2).num * (q1.den * q2.den) * q3.den := by rw [Nat.mul_right_comm]
      rw [t1, hcr]
      have t2 : (q1.num * q2.den + q2.num * q1.den) * (add q1 q2).den * q3.den =
          (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den) * (add q1 q2).den := by
        rw [Nat.mul_right_comm, Nat.add_mul]
      have t3 : q3.num * (add q1 q2).den * (q1.den * q2.den) =
          (q3.num * q1.den * q2.den) * (add q1 q2).den := by ac_rfl
      rw [t2, t3, ← Nat.add_mul]
    have hr : ((add q1 q2).den * q3.den) * (q1.den * q2.den) =
        (q1.den * q2.den * q3.den) * (add q1 q2).den := by ac_rfl
    rw [hl, hr] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hda
  · intro h
    have hmul : (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
        (add q1 q2).den ≤ (q1.den * q2.den * q3.den) * (add q1 q2).den :=
      Nat.mul_le_mul_right _ h
    have hl : (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
        (add q1 q2).den =
        ((add q1 q2).num * q3.den + q3.num * (add q1 q2).den) * (q1.den * q2.den) := by
      rw [Nat.add_mul]
      have t1 : (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den) * (add q1 q2).den =
          (q1.num * q2.den + q2.num * q1.den) * (add q1 q2).den * q3.den := by
        rw [← Nat.add_mul, Nat.mul_right_comm]
      have t2 : (q3.num * q1.den * q2.den) * (add q1 q2).den =
          q3.num * (add q1 q2).den * (q1.den * q2.den) := by ac_rfl
      rw [t1, ← hcr, t2, Nat.mul_right_comm (add q1 q2).num, ← Nat.add_mul]
    have hr : (q1.den * q2.den * q3.den) * (add q1 q2).den =
        ((add q1 q2).den * q3.den) * (q1.den * q2.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hd

theorem compat_add_left {q1 q2 q3 : Frac} (h12 : Compat q1 q2) (h123 : Compat (add q1 q2) q3) :
    Compat q2 q3 ∧ Compat q1 (add q2 q3) := by
  have hsum := (compat_add_iff_sum_le h12).mp h123
  have h23 : Compat q2 q3 := by
    unfold Compat
    have hd1 : 0 < q1.den := q1.denPos
    apply Nat.le_of_mul_le_mul_left _ hd1
    have h1 : q1.den * (q2.num * q3.den + q3.num * q2.den) =
        q2.num * q1.den * q3.den + q3.num * q1.den * q2.den := by
      rw [Nat.mul_add]
      congr 1
      · rw [← Nat.mul_assoc, Nat.mul_comm q1.den q2.num]
      · rw [← Nat.mul_assoc, Nat.mul_comm q1.den q3.num]
    have h2 : q1.den * (q2.den * q3.den) = q1.den * q2.den * q3.den := (Nat.mul_assoc _ _ _).symm
    rw [h1, h2]
    omega
  refine ⟨h23, ?_⟩
  apply Compat.symm
  rw [compat_add_iff_sum_le h23]
  have hrearr1 :
      q2.num * q3.den * q1.den + q3.num * q2.den * q1.den + q1.num * q2.den * q3.den =
      q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den := by
    have a1 : q2.num * q3.den * q1.den = q2.num * q1.den * q3.den := Nat.mul_right_comm _ _ _
    have a2 : q3.num * q2.den * q1.den = q3.num * q1.den * q2.den := Nat.mul_right_comm _ _ _
    rw [a1, a2]; omega
  have hrearr2 : q2.den * q3.den * q1.den = q1.den * q2.den * q3.den := by
    rw [Nat.mul_comm (q2.den * q3.den) q1.den, Nat.mul_assoc]
  rw [hrearr1, hrearr2]
  exact hsum

theorem compat_add_right {q1 q2 q3 : Frac} (h23 : Compat q2 q3) (h123 : Compat q1 (add q2 q3)) :
    Compat q1 q2 ∧ Compat (add q1 q2) q3 := by
  have h123' : Compat (add q3 q2) q1 := by rw [add_comm q3 q2]; exact h123.symm
  have ⟨h21, h312⟩ := compat_add_left h23.symm h123'
  exact ⟨h21.symm, by rw [add_comm q1 q2]; exact h312.symm⟩

theorem add_assoc (q1 q2 q3 : Frac) : add (add q1 q2) q3 = add q1 (add q2 q3) := by
  by_cases h12 : Compat q1 q2
  · by_cases h123 : Compat (add q1 q2) q3
    · obtain ⟨h23, h1_23⟩ := compat_add_left h12 h123
      apply eq_of_cross_mul
      have hd12 : 0 < q1.den * q2.den := Nat.mul_pos q1.denPos q2.denPos
      have hd3 : 0 < q3.den := q3.denPos
      have hd : 0 < q1.den * q2.den * q3.den := Nat.mul_pos hd12 hd3
      apply Nat.eq_of_mul_eq_mul_right hd
      have hcr12 := add_cross h12
      have hcrL := add_cross h123
      have hcr23 := add_cross h23
      have hcrR := add_cross h1_23
      have hL : (add (add q1 q2) q3).num * (q1.den * q2.den * q3.den) =
          (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
            (add (add q1 q2) q3).den := by
        apply Nat.eq_of_mul_eq_mul_right (add q1 q2).denPos
        calc (add (add q1 q2) q3).num * (q1.den * q2.den * q3.den) * (add q1 q2).den
            = (add (add q1 q2) q3).num * ((add q1 q2).den * q3.den) * (q1.den * q2.den) := by
                simp only [Nat.mul_assoc]; ac_rfl
          _ = ((add q1 q2).num * q3.den + q3.num * (add q1 q2).den) *
                (add (add q1 q2) q3).den * (q1.den * q2.den) := by rw [hcrL]
          _ = ((add q1 q2).num * (q1.den * q2.den) * q3.den +
                q3.num * (q1.den * q2.den) * (add q1 q2).den) * (add (add q1 q2) q3).den := by
                rw [Nat.mul_right_comm, Nat.add_mul]
                congr 1; congr 1
                · simp only [Nat.mul_assoc]; ac_rfl
                · simp only [Nat.mul_assoc]; ac_rfl
          _ = ((q1.num * q2.den + q2.num * q1.den) * (add q1 q2).den * q3.den +
                q3.num * (q1.den * q2.den) * (add q1 q2).den) * (add (add q1 q2) q3).den := by
                rw [hcr12]
          _ = (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
                (add (add q1 q2) q3).den * (add q1 q2).den := by
                have e1 : (q1.num * q2.den + q2.num * q1.den) * (add q1 q2).den * q3.den =
                    (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den) * (add q1 q2).den := by
                  rw [Nat.mul_right_comm, Nat.add_mul]
                rw [e1, ← Nat.mul_assoc q3.num, ← Nat.add_mul, Nat.mul_right_comm]
      have hR : (add q1 (add q2 q3)).num * (q1.den * q2.den * q3.den) =
          (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
            (add q1 (add q2 q3)).den := by
        apply Nat.eq_of_mul_eq_mul_right (add q2 q3).denPos
        calc (add q1 (add q2 q3)).num * (q1.den * q2.den * q3.den) * (add q2 q3).den
            = (add q1 (add q2 q3)).num * (q1.den * (add q2 q3).den) * (q2.den * q3.den) := by
                simp only [Nat.mul_assoc]; ac_rfl
          _ = (q1.num * (add q2 q3).den + (add q2 q3).num * q1.den) *
                (add q1 (add q2 q3)).den * (q2.den * q3.den) := by rw [hcrR]
          _ = (q1.num * (q2.den * q3.den) * (add q2 q3).den +
                (add q2 q3).num * (q2.den * q3.den) * q1.den) * (add q1 (add q2 q3)).den := by
                rw [Nat.mul_right_comm, Nat.add_mul]
                congr 1; congr 1
                · simp only [Nat.mul_assoc]; ac_rfl
                · simp only [Nat.mul_assoc]; ac_rfl
          _ = (q1.num * (q2.den * q3.den) * (add q2 q3).den +
                (q2.num * q3.den + q3.num * q2.den) * (add q2 q3).den * q1.den) *
                (add q1 (add q2 q3)).den := by rw [hcr23]
          _ = (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
                (add q1 (add q2 q3)).den * (add q2 q3).den := by
                have e2 : (q2.num * q3.den + q3.num * q2.den) * (add q2 q3).den * q1.den =
                    (q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) * (add q2 q3).den := by
                  rw [Nat.mul_right_comm, Nat.add_mul]
                  congr 1; congr 1
                  · ac_rfl
                  · ac_rfl
                rw [e2, ← Nat.mul_assoc q1.num, ← Nat.add_mul, Nat.add_assoc, Nat.mul_right_comm]
      calc (add (add q1 q2) q3).num * (add q1 (add q2 q3)).den * (q1.den * q2.den * q3.den)
          = (add (add q1 q2) q3).num * (q1.den * q2.den * q3.den) * (add q1 (add q2 q3)).den := by
              rw [Nat.mul_right_comm]
        _ = (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
              (add (add q1 q2) q3).den * (add q1 (add q2 q3)).den := by rw [hL]
        _ = (q1.num * q2.den * q3.den + q2.num * q1.den * q3.den + q3.num * q1.den * q2.den) *
              (add q1 (add q2 q3)).den * (add (add q1 q2) q3).den := by rw [Nat.mul_right_comm]
        _ = (add q1 (add q2 q3)).num * (q1.den * q2.den * q3.den) * (add (add q1 q2) q3).den := by
              rw [hR]
        _ = (add q1 (add q2 q3)).num * (add (add q1 q2) q3).den * (q1.den * q2.den * q3.den) := by
              rw [Nat.mul_right_comm]
    · rw [add_eq_full_of_not_compat h123]
      by_cases h23 : Compat q2 q3
      · have hnot : ¬ Compat q1 (add q2 q3) := fun h => h123 (compat_add_right h23 h).2
        rw [add_eq_full_of_not_compat hnot]
      · rw [add_eq_full_of_not_compat h23, add_eq_full_of_not_compat (not_compat_full_right q1)]
  · rw [add_eq_full_of_not_compat h12, add_eq_full_of_not_compat (not_compat_full_left q3)]
    by_cases h23 : Compat q2 q3
    · have hnot : ¬ Compat q1 (add q2 q3) := fun h => h12 (compat_add_right h23 h).1
      rw [add_eq_full_of_not_compat hnot]
    · rw [add_eq_full_of_not_compat h23, add_eq_full_of_not_compat (not_compat_full_right q1)]

theorem halfOf_cross (q : Frac) : (halfOf q).num * (2 * q.den) = q.num * (halfOf q).den :=
  mkNorm_cross q.num (2 * q.den) q.numPos (by have := q.numLeDen; omega)

theorem split_compat (q : Frac) : Compat (split q).1 (split q).2 := by
  unfold Compat split
  have hcr := halfOf_cross q
  have hle : q.num ≤ q.den := q.numLeDen
  have hd : 0 < q.den := q.denPos
  apply Nat.le_of_mul_le_mul_right _ hd
  have hl : ((halfOf q).num * (halfOf q).den + (halfOf q).num * (halfOf q).den) * q.den =
      (halfOf q).num * (2 * q.den) * (halfOf q).den := by
    have h2 : (halfOf q).num * (halfOf q).den + (halfOf q).num * (halfOf q).den =
        2 * ((halfOf q).num * (halfOf q).den) := by omega
    rw [h2]; simp only [Nat.mul_assoc]; ac_rfl
  rw [hl, hcr]
  have hr : q.num * (halfOf q).den * (halfOf q).den ≤
      (halfOf q).den * (halfOf q).den * q.den := by
    rw [Nat.mul_comm ((halfOf q).den * (halfOf q).den) q.den, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
  exact hr

theorem split_add (q : Frac) : add (split q).1 (split q).2 = q := by
  have hc := split_compat q
  have hcr := add_cross hc
  have hhc := halfOf_cross q
  apply eq_of_cross_mul
  have hd2 : 0 < (halfOf q).den * (halfOf q).den := Nat.mul_pos (halfOf q).denPos (halfOf q).denPos
  apply Nat.eq_of_mul_eq_mul_right hd2
  have hlhs : (add (split q).1 (split q).2).num * q.den * ((halfOf q).den * (halfOf q).den) =
      (add (halfOf q) (halfOf q)).num * ((halfOf q).den * (halfOf q).den) * q.den := by
    dsimp [split]; rw [Nat.mul_right_comm]
  rw [hlhs]
  dsimp [split] at hcr
  rw [hcr]
  have h2 : (halfOf q).num * (halfOf q).den + (halfOf q).num * (halfOf q).den =
      2 * ((halfOf q).num * (halfOf q).den) := by omega
  rw [h2]
  calc 2 * ((halfOf q).num * (halfOf q).den) * (add (halfOf q) (halfOf q)).den * q.den
      = (halfOf q).num * (2 * q.den) * (halfOf q).den * (add (halfOf q) (halfOf q)).den := by
          simp only [Nat.mul_assoc]; ac_rfl
    _ = q.num * (halfOf q).den * (halfOf q).den * (add (halfOf q) (halfOf q)).den := by
          rw [hhc]
    _ = q.num * (add (split q).1 (split q).2).den * ((halfOf q).den * (halfOf q).den) := by
          dsimp [split]; simp only [Nat.mul_assoc]; ac_rfl

theorem split_full : split full = (half, half) := by
  have h : halfOf full = half := by
    apply eq_of_cross_mul
    have hcr := halfOf_cross full
    dsimp [full, half] at hcr ⊢
    omega
  simp [split, h]

theorem half_compat : Compat half half := by
  unfold Compat half; decide

theorem half_add_half : add half half = full := by
  have h := split_add full
  rw [split_full] at h
  exact h

theorem add_left_cancel {q1 q2 q3 : Frac} (h12 : Compat q1 q2) (h13 : Compat q1 q3)
    (heq : add q1 q2 = add q1 q3) : q2 = q3 := by
  apply eq_of_cross_mul
  have hcr12 := add_cross h12
  have hcr13 := add_cross h13
  rw [heq] at hcr12
  have hda : 0 < (add q1 q3).den := (add q1 q3).denPos
  have hd1 : 0 < q1.den := q1.denPos
  have h1 : (q1.num * q2.den + q2.num * q1.den) * q3.den * (add q1 q3).den =
      (q1.num * q3.den + q3.num * q1.den) * q2.den * (add q1 q3).den := by
    calc (q1.num * q2.den + q2.num * q1.den) * q3.den * (add q1 q3).den
        = (q1.num * q2.den + q2.num * q1.den) * (add q1 q3).den * q3.den := by rw [Nat.mul_right_comm]
      _ = (add q1 q3).num * (q1.den * q2.den) * q3.den := by rw [← hcr12]
      _ = (add q1 q3).num * (q1.den * q3.den) * q2.den := by simp only [Nat.mul_assoc]; ac_rfl
      _ = (q1.num * q3.den + q3.num * q1.den) * (add q1 q3).den * q2.den := by rw [hcr13]
      _ = (q1.num * q3.den + q3.num * q1.den) * q2.den * (add q1 q3).den := by rw [Nat.mul_right_comm]
  have h2 := Nat.eq_of_mul_eq_mul_right hda h1
  rw [Nat.add_mul, Nat.add_mul] at h2
  have hcomm : q1.num * q2.den * q3.den = q1.num * q3.den * q2.den := Nat.mul_right_comm _ _ _
  rw [hcomm] at h2
  have h3 := Nat.add_left_cancel h2
  have h4 : q1.den * (q2.num * q3.den) = q1.den * (q3.num * q2.den) := by
    have a1 : q1.den * (q2.num * q3.den) = q2.num * q1.den * q3.den := by
      simp only [Nat.mul_assoc]; ac_rfl
    have a2 : q1.den * (q3.num * q2.den) = q3.num * q1.den * q2.den := by
      simp only [Nat.mul_assoc]; ac_rfl
    rw [a1, a2]; exact h3
  exact Nat.eq_of_mul_eq_mul_left hd1 h4

end Frac

/-! ## Block Metadata & Byte-Granular Fractional Heaplet PCM -/

/-- Persistent metadata describing an allocated block's bounds, alignment, access permission,
allocation kind, and base address. -/
structure BlockMeta where
  size : Nat
  align : Nat
  perm : Machine.Perm
  kind : AllocKind
  baseAddr : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace BlockMeta

/-- Extract block metadata from a concrete `Machine.Block`. -/
def ofBlock (blk : Block) : BlockMeta where
  size := blk.size
  align := blk.align
  perm := blk.perm
  kind := blk.kind
  baseAddr := blk.baseAddr

def inBounds (bm : BlockMeta) (off : Int64) (len : Nat) : Bool :=
  0 ≤ off.toInt && decide (off.toInt.toNat + len ≤ bm.size)

def isAligned (bm : BlockMeta) (off : Int64) (al : Nat) : Bool :=
  0 ≤ off.toInt && al > 0 && decide ((bm.baseAddr.toNat + off.toInt.toNat) % al == 0)

theorem inBounds_ofBlock (blk : Block) (off : Int64) (len : Nat) :
    (ofBlock blk).inBounds off len = Mem.inBounds blk off len := rfl

theorem isAligned_ofBlock (blk : Block) (off : Int64) (al : Nat) :
    (ofBlock blk).isAligned off al = Mem.isAligned blk off al := rfl

theorem ofBlock_with_bytes (blk : Block) (f : Nat → MemByte) :
    ofBlock { blk with bytes := f } = ofBlock blk := rfl

end BlockMeta

/-- Byte-granular fractional heaplet (Separation Algebra / Resource Algebra).
- `bytes`: fractional ownership of individual `(BlockId, offset)` cells with agreeing `MemByte`.
- `meta`: duplicable (agreement) block metadata for bounds, alignment, and `ro`/`rw` checks.
- `dealloc`: exclusive deallocation authority required by `free` / `freeStack`. -/
structure Heaplet where
  bytes   : BlockId × Nat → Option (Frac × MemByte)
  blockMeta    : BlockId → Option BlockMeta
  dealloc : BlockId → Option (Nat × AllocKind)

namespace Heaplet

@[ext] theorem ext {h1 h2 : Heaplet}
    (hb : h1.bytes = h2.bytes) (hm : h1.blockMeta = h2.blockMeta) (hd : h1.dealloc = h2.dealloc) :
    h1 = h2 := by
  cases h1; cases h2; cases hb; cases hm; cases hd; rfl

/-- The empty heaplet (PCM identity element). -/
def empty : Heaplet where
  bytes   := fun _ => none
  blockMeta    := fun _ => none
  dealloc := fun _ => none

instance : Inhabited Heaplet := ⟨empty⟩

/-- Duplicable singleton metadata heaplet for block `b`. -/
def metaOnly (b : BlockId) (bm : BlockMeta) : Heaplet where
  bytes   := fun _ => none
  blockMeta    := fun x => if x = b then some bm else none
  dealloc := fun _ => none

/-- Exclusive deallocation-authority heaplet for block `b`. -/
def deallocOnly (b : BlockId) (sz : Nat) (kd : AllocKind) : Heaplet where
  bytes   := fun _ => none
  blockMeta    := fun _ => none
  dealloc := fun x => if x = b then some (sz, kd) else none

/-- Byte-slice heaplet owning `[o, o + bs.length)` of block `b` with fraction `q`. -/
def bytesSlice (b : BlockId) (o : Nat) (q : Frac) (bs : List MemByte) : Heaplet where
  bytes   := fun (x, i) =>
    if h : x = b ∧ o ≤ i ∧ i < o + bs.length then
      some (q, bs[i - o]'(by omega))
    else none
  blockMeta    := fun _ => none
  dealloc := fun _ => none

/-- Full-block heaplet corresponding to a concrete `Machine.Block`. -/
def ofBlock (b : BlockId) (blk : Block) : Heaplet where
  bytes   := fun (x, i) => if x = b ∧ i < blk.size then some (Frac.full, blk.bytes i) else none
  blockMeta    := fun x => if x = b then some (BlockMeta.ofBlock blk) else none
  dealloc := fun x => if x = b then some (blk.size, blk.kind) else none

/-- PCM compatibility:
- overlapping bytes have compatible fractions and identical `MemByte` contents,
- overlapping metadata entries agree,
- deallocation tokens are disjoint. -/
def Compat (h1 h2 : Heaplet) : Prop :=
  (∀ p q1 v1 q2 v2, h1.bytes p = some (q1, v1) → h2.bytes p = some (q2, v2) →
    Frac.Compat q1 q2 ∧ v1 = v2) ∧
  (∀ b m1 m2, h1.blockMeta b = some m1 → h2.blockMeta b = some m2 → m1 = m2) ∧
  (∀ b, h1.dealloc b = none ∨ h2.dealloc b = none)

/-- PCM composition (combining compatible heaplets). -/
def op (h1 h2 : Heaplet) : Heaplet where
  bytes := fun p =>
    match h1.bytes p, h2.bytes p with
    | none, x => x
    | x, none => x
    | some (q1, v1), some (q2, _) => some (Frac.add q1 q2, v1)
  blockMeta := fun b =>
    match h1.blockMeta b with
    | some m => some m
    | none => h2.blockMeta b
  dealloc := fun b =>
    match h1.dealloc b with
    | some d => some d
    | none => h2.dealloc b

theorem Compat.symm {h1 h2 : Heaplet} (h : Compat h1 h2) : Compat h2 h1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q1 v1 q2 v2 h2p h1p
    obtain ⟨hc, hv⟩ := h.1 p q2 v2 q1 v1 h1p h2p
    exact ⟨hc.symm, hv.symm⟩
  · intro b m1 m2 h2b h1b
    exact (h.2.1 b m2 m1 h1b h2b).symm
  · intro b
    exact (h.2.2 b).symm

theorem compat_empty_left (h : Heaplet) : Compat empty h :=
  ⟨fun _ _ _ _ _ h1 => (by cases h1), fun _ _ _ h1 => (by cases h1), fun _ => .inl rfl⟩

theorem compat_empty_right (h : Heaplet) : Compat h empty :=
  (compat_empty_left h).symm

@[simp] theorem op_empty_left (h : Heaplet) : op empty h = h := by
  ext p : 2 <;> rfl

@[simp] theorem op_empty_right (h : Heaplet) : op h empty = h := by
  apply ext
  · funext p; simp only [op, empty]; cases h.bytes p <;> rfl
  · funext b; simp only [op, empty]; cases h.blockMeta b <;> rfl
  · funext b; simp only [op, empty]; cases h.dealloc b <;> rfl

theorem op_comm {h1 h2 : Heaplet} (hc : Compat h1 h2) : op h1 h2 = op h2 h1 := by
  apply ext
  · funext p
    simp only [op]
    cases e1 : h1.bytes p with
    | none => cases h2.bytes p <;> rfl
    | some pv1 =>
      cases e2 : h2.bytes p with
      | none => rfl
      | some pv2 =>
        obtain ⟨q1, v1⟩ := pv1
        obtain ⟨q2, v2⟩ := pv2
        obtain ⟨_, hv⟩ := hc.1 p q1 v1 q2 v2 e1 e2
        dsimp only
        rw [hv, Frac.add_comm]
  · funext b
    simp only [op]
    cases e1 : h1.blockMeta b with
    | none => cases h2.blockMeta b <;> rfl
    | some m1 =>
      cases e2 : h2.blockMeta b with
      | none => rfl
      | some m2 => exact congrArg some (hc.2.1 b m1 m2 e1 e2)
  · funext b
    simp only [op]
    rcases hc.2.2 b with h1b | h2b
    · rw [h1b]; cases h2.dealloc b <;> rfl
    · rw [h2b]; cases h1.dealloc b <;> rfl

theorem op_assoc (h1 h2 h3 : Heaplet) : op (op h1 h2) h3 = op h1 (op h2 h3) := by
  apply ext
  · funext p
    simp only [op]
    cases h1.bytes p with
    | none => cases h2.bytes p <;> cases h3.bytes p <;> rfl
    | some pv1 =>
      cases h2.bytes p with
      | none => cases h3.bytes p <;> rfl
      | some pv2 =>
        cases h3.bytes p with
        | none => rfl
        | some pv3 =>
          obtain ⟨q1, v1⟩ := pv1; obtain ⟨q2, v2⟩ := pv2; obtain ⟨q3, v3⟩ := pv3
          simp [Frac.add_assoc]
  · funext b
    simp only [op]
    cases h1.blockMeta b <;> rfl
  · funext b
    simp only [op]
    cases h1.dealloc b <;> rfl

theorem op_left_comm {h1 h2 : Heaplet} (hc : Compat h1 h2) (h3 : Heaplet) :
    op h1 (op h2 h3) = op h2 (op h1 h3) := by
  rw [← op_assoc, op_comm hc, op_assoc]

theorem compat_op_left {h1 h2 h3 : Heaplet} (h12 : Compat h1 h2) (h123 : Compat (op h1 h2) h3) :
    Compat h2 h3 ∧ Compat h1 (op h2 h3) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p q2 v2 q3 v3 e2 e3
    cases e1 : h1.bytes p with
    | none =>
      have hop : (op h1 h2).bytes p = some (q2, v2) := by simp [op, e1, e2]
      exact h123.1 p q2 v2 q3 v3 hop e3
    | some pv1 =>
      obtain ⟨q1, v1⟩ := pv1
      obtain ⟨hc12, hv12⟩ := h12.1 p q1 v1 q2 v2 e1 e2
      have hop : (op h1 h2).bytes p = some (Frac.add q1 q2, v1) := by simp [op, e1, e2]
      obtain ⟨hc123, hv13⟩ := h123.1 p (Frac.add q1 q2) v1 q3 v3 hop e3
      exact ⟨(Frac.compat_add_left hc12 hc123).1, hv12.symm.trans hv13⟩
  · intro b m2 m3 e2 e3
    cases e1 : h1.blockMeta b with
    | none =>
      have hop : (op h1 h2).blockMeta b = some m2 := by simp [op, e1, e2]
      exact h123.2.1 b m2 m3 hop e3
    | some m1 =>
      have hm12 := h12.2.1 b m1 m2 e1 e2
      have hop : (op h1 h2).blockMeta b = some m1 := by simp [op, e1]
      exact hm12.symm.trans (h123.2.1 b m1 m3 hop e3)
  · intro b
    rcases h123.2.2 b with hop | h3b
    · simp only [op] at hop
      cases e1 : h1.dealloc b with
      | none => rw [e1] at hop; exact .inl hop
      | some d1 => rw [e1] at hop; cases hop
    · exact .inr h3b
  · intro p q1 v1 q23 v23 e1 e23
    simp only [op] at e23
    cases e2 : h2.bytes p with
    | none =>
      rw [e2] at e23
      have hop : (op h1 h2).bytes p = some (q1, v1) := by simp [op, e1, e2]
      exact h123.1 p q1 v1 q23 v23 hop e23
    | some pv2 =>
      obtain ⟨q2, v2⟩ := pv2
      cases e3 : h3.bytes p with
      | none =>
        rw [e2, e3] at e23
        simp only [Option.some.injEq, Prod.mk.injEq] at e23
        obtain ⟨rfl, rfl⟩ := e23
        exact h12.1 p q1 v1 q2 v2 e1 e2
      | some pv3 =>
        obtain ⟨q3, v3⟩ := pv3
        rw [e2, e3] at e23
        simp only [Option.some.injEq, Prod.mk.injEq] at e23
        obtain ⟨rfl, rfl⟩ := e23
        obtain ⟨hc12, hv12⟩ := h12.1 p q1 v1 q2 v2 e1 e2
        have hop : (op h1 h2).bytes p = some (Frac.add q1 q2, v1) := by simp [op, e1, e2]
        obtain ⟨hc123, _⟩ := h123.1 p (Frac.add q1 q2) v1 q3 v3 hop e3
        exact ⟨(Frac.compat_add_left hc12 hc123).2, hv12⟩
  · intro b m1 m23 e1 e23
    simp only [op] at e23
    cases e2 : h2.blockMeta b with
    | none =>
      rw [e2] at e23
      have hop : (op h1 h2).blockMeta b = some m1 := by simp [op, e1]
      exact h123.2.1 b m1 m23 hop e23
    | some m2 =>
      rw [e2] at e23
      simp only [Option.some.injEq] at e23
      subst e23
      exact h12.2.1 b m1 m2 e1 e2
  · intro b
    rcases h12.2.2 b with h1b | h2b
    · exact .inl h1b
    · rcases h123.2.2 b with hop | h3b
      · simp only [op] at hop
        cases e1 : h1.dealloc b with
        | none => exact .inl rfl
        | some d1 => rw [e1] at hop; cases hop
      · right; simp [op, h2b, h3b]

theorem compat_op_right {h1 h2 h3 : Heaplet} (h23 : Compat h2 h3) (h123 : Compat h1 (op h2 h3)) :
    Compat h1 h2 ∧ Compat (op h1 h2) h3 := by
  have hsym := compat_op_left h23.symm (by rw [op_comm h23.symm]; exact h123.symm)
  exact ⟨hsym.1.symm, by rw [op_comm hsym.1.symm]; exact hsym.2.symm⟩

theorem compat_op_mono_left {h1 h2 h3 : Heaplet} (h12 : Compat h1 h2)
    (h123 : Compat (op h1 h2) h3) : Compat h1 h3 ∧ Compat h2 h3 := by
  have ⟨h23, _⟩ := compat_op_left h12 h123
  rw [op_comm h12] at h123
  have ⟨h13, _⟩ := compat_op_left h12.symm h123
  exact ⟨h13, h23⟩

theorem compat_metaOnly_self (b : BlockId) (bm : BlockMeta) :
    Compat (metaOnly b bm) (metaOnly b bm) := by
  refine ⟨fun _ _ _ _ _ h1 => (by cases h1), ?_, fun _ => .inl rfl⟩
  intro x m1 m2 h1 h2
  simp only [metaOnly] at h1 h2
  by_cases hx : x = b
  · simp [hx] at h1 h2; rw [← h1, ← h2]
  · simp [hx] at h1

theorem op_metaOnly_self (b : BlockId) (bm : BlockMeta) :
    op (metaOnly b bm) (metaOnly b bm) = metaOnly b bm := by
  apply ext
  · funext p; rfl
  · funext x; by_cases hx : x = b <;> simp [op, metaOnly, hx]
  · funext x; rfl

/-! ## Concrete Memory Interpretation (`ValidIn`, `Holds`) -/

/-- Every byte, metadata entry, and deallocation token in heaplet `H` is sound in `m`.
Note that `meta` records immutable historical allocation metadata (`b < m.nextBlock`,
agreeing whenever `b` is live), so duplicable `BlockInfo` remains valid even after `free`. -/
def ValidIn (m : Mem) (H : Heaplet) : Prop :=
  (∀ b o q v, H.bytes (b, o) = some (q, v) →
    ∃ blk, m.blocks b = some blk ∧ o < blk.size ∧ blk.bytes o = v) ∧
  (∀ b bm, H.blockMeta b = some bm →
    b < m.nextBlock ∧ ∀ blk, m.blocks b = some blk → BlockMeta.ofBlock blk = bm) ∧
  (∀ b sz kd, H.dealloc b = some (sz, kd) →
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz ∧ blk.kind = kd)

/-- Concrete memory `m` validates the owned heaplet `h` composed with an arbitrary
compatible frame `F`. -/
def Holds (m : Mem) (h F : Heaplet) : Prop :=
  Compat h F ∧ ValidIn m (op h F)

theorem ValidIn.empty (m : Mem) : ValidIn m empty :=
  ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem ValidIn.op_iff {m : Mem} {h1 h2 : Heaplet} (hc : Compat h1 h2) :
    ValidIn m (op h1 h2) ↔ ValidIn m h1 ∧ ValidIn m h2 := by
  constructor
  · intro hv
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro b o q v he
      cases e2 : h2.bytes (b, o) with
      | none => exact hv.1 b o q v (by simp [op, he, e2])
      | some pv2 => exact hv.1 b o (Frac.add q pv2.1) v (by simp [op, he, e2])
    · intro b bm he
      exact hv.2.1 b bm (by simp [op, he])
    · intro b sz kd he
      exact hv.2.2 b sz kd (by simp [op, he])
    · intro b o q v he
      rw [op_comm hc] at hv
      cases e1 : h1.bytes (b, o) with
      | none => exact hv.1 b o q v (by simp [op, he, e1])
      | some pv1 => exact hv.1 b o (Frac.add q pv1.1) v (by simp [op, he, e1])
    · intro b bm he
      rw [op_comm hc] at hv
      exact hv.2.1 b bm (by simp [op, he])
    · intro b sz kd he
      rw [op_comm hc] at hv
      exact hv.2.2 b sz kd (by simp [op, he])
  · rintro ⟨hv1, hv2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro b o q v he
      simp only [op] at he
      cases e1 : h1.bytes (b, o) with
      | none => rw [e1] at he; exact hv2.1 b o q v he
      | some pv1 =>
        cases e2 : h2.bytes (b, o) with
        | none =>
          rw [e1, e2] at he
          simp only [Option.some.injEq] at he
          subst he; exact hv1.1 b o q v e1
        | some pv2 =>
          rw [e1, e2] at he
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨_, rfl⟩ := he
          exact hv1.1 b o pv1.1 pv1.2 e1
    · intro b bm he
      simp only [op] at he
      cases e1 : h1.blockMeta b with
      | none => rw [e1] at he; exact hv2.2.1 b bm he
      | some m1 =>
        rw [e1] at he
        simp only [Option.some.injEq] at he
        subst he; exact hv1.2.1 b m1 e1
    · intro b sz kd he
      simp only [op] at he
      cases e1 : h1.dealloc b with
      | none => rw [e1] at he; exact hv2.2.2 b sz kd he
      | some d1 =>
        obtain ⟨sz1, kd1⟩ := d1
        rw [e1] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hv1.2.2 b sz1 kd1 e1

theorem Holds.comm_frame {m : Mem} {h F : Heaplet} (hH : Holds m h F) : Holds m F h :=
  ⟨hH.1.symm, by rw [op_comm hH.1.symm]; exact hH.2⟩

theorem Holds.assoc_in {m : Mem} {h1 h2 F : Heaplet}
    (hH : Holds m (op h1 h2) F) (h12 : Compat h1 h2) : Holds m h1 (op h2 F) :=
  ⟨(compat_op_left h12 hH.1).2, by rw [← op_assoc]; exact hH.2⟩

theorem Holds.assoc_out {m : Mem} {h1 h2 F : Heaplet}
    (hH : Holds m h1 (op h2 F)) (h2F : Compat h2 F) :
    Holds m (op h1 h2) F ∧ Compat h1 h2 := by
  have ⟨h12, h12F⟩ := compat_op_right h2F hH.1
  exact ⟨⟨h12F, by rw [op_assoc]; exact hH.2⟩, h12⟩

theorem Holds.drop_left {m : Mem} {h1 h2 F : Heaplet}
    (hH : Holds m (op h1 h2) F) (h12 : Compat h1 h2) : Holds m h2 F := by
  have h2F := (compat_op_left h12 hH.1).1
  have h12F := hH.1
  have hv12F := (ValidIn.op_iff h12F).mp hH.2
  have hv2 := ((ValidIn.op_iff h12).mp hv12F.1).2
  exact ⟨h2F, (ValidIn.op_iff h2F).mpr ⟨hv2, hv12F.2⟩⟩

theorem Holds.drop_right {m : Mem} {h1 h2 F : Heaplet}
    (hH : Holds m (op h1 h2) F) (h12 : Compat h1 h2) : Holds m h1 F := by
  rw [op_comm h12] at hH
  exact hH.drop_left h12.symm

theorem Holds.valid_owned {m : Mem} {h F : Heaplet} (hH : Holds m h F) : ValidIn m h :=
  ((ValidIn.op_iff hH.1).mp hH.2).1

theorem Holds.valid_frame {m : Mem} {h F : Heaplet} (hH : Holds m h F) : ValidIn m F :=
  ((ValidIn.op_iff hH.1).mp hH.2).2

theorem Holds.byte {m : Mem} {h F : Heaplet} {b o : Nat} {q : Frac} {v : MemByte}
    (hH : Holds m h F) (hb : h.bytes (b, o) = some (q, v)) :
    ∃ blk, m.blocks b = some blk ∧ o < blk.size ∧ blk.bytes o = v :=
  hH.valid_owned.1 b o q v hb

theorem Holds.meta_eq {m : Mem} {h F : Heaplet} {b : BlockId} {bm : BlockMeta} {blk : Block}
    (hH : Holds m h F) (hm : h.blockMeta b = some bm) (hb : m.blocks b = some blk) :
    BlockMeta.ofBlock blk = bm :=
  (hH.valid_owned.2.1 b bm hm).2 blk hb

theorem Holds.dealloc_eq {m : Mem} {h F : Heaplet} {b sz : Nat} {kd : AllocKind}
    (hH : Holds m h F) (hd : h.dealloc b = some (sz, kd)) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz ∧ blk.kind = kd :=
  hH.valid_owned.2.2 b sz kd hd

/-! ## Core Concrete Memory Transitions (`readBytes`, `writeBytes`, `alloc`, `free`, `freeStack`) -/

/-- Reading a byte slice succeeds with ANY fractional permission `q` per byte
(enabling read-only sharing without auxiliary frame predicates). -/
theorem Holds.readBytes_of_live {m : Mem} {h F : Heaplet} {b : BlockId} {off : Int64}
    {bs : List MemByte} {blk : Block}
    (hH : Holds m h F)
    (hlive : m.blocks b = some blk)
    (hoff : 0 ≤ off.toInt)
    (hbound : off.toInt.toNat + bs.length ≤ blk.size)
    (hbytes : ∀ i (hi : i < bs.length), ∃ q, h.bytes (b, off.toInt.toNat + i) = some (q, bs[i])) :
    m.readBytes b off bs.length = some bs := by
  have hin : Mem.inBounds blk off bs.length = true := inBounds_iff.mpr ⟨hoff, hbound⟩
  rw [readBytes_of_bounds hlive hin]
  apply congrArg some
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨q, hbi⟩ := hbytes i hi2
    obtain ⟨blk', hblk', _, hv⟩ := hH.byte hbi
    rw [hlive, Option.some.injEq] at hblk'
    subst hblk'
    exact hv

/-- Reading a non-empty byte slice needs only `h.bytes` (any fraction `q` per byte):
block liveness and bounds follow automatically from the byte witnesses. -/
theorem Holds.readBytes {m : Mem} {h F : Heaplet} {b : BlockId} {off : Int64}
    {bs : List MemByte}
    (hH : Holds m h F)
    (hoff : 0 ≤ off.toInt)
    (hne : 0 < bs.length)
    (hbytes : ∀ i (hi : i < bs.length), ∃ q, h.bytes (b, off.toInt.toNat + i) = some (q, bs[i])) :
    m.readBytes b off bs.length = some bs := by
  obtain ⟨q0, h0⟩ := hbytes 0 hne
  obtain ⟨blk, hlive, _, _⟩ := hH.byte h0
  obtain ⟨ql, hl⟩ := hbytes (bs.length - 1) (by omega)
  obtain ⟨blk', hlive', hlt, _⟩ := hH.byte hl
  rw [hlive, Option.some.injEq] at hlive'
  subst hlive'
  exact hH.readBytes_of_live hlive hoff (by omega) hbytes

/-- Update a byte range `[base, base + bs.length)` inside heaplet `h` with full permission,
leaving every other byte (including sibling bytes of the same block `b`), all `meta`,
and all `dealloc` entries untouched. -/
def updateBytes (h : Heaplet) (b : BlockId) (base : Nat) (bs : List MemByte) : Heaplet where
  bytes := fun (x, i) =>
    if hi : x = b ∧ base ≤ i ∧ i < base + bs.length then
      some (Frac.full, bs[i - base]'(by omega))
    else h.bytes (x, i)
  blockMeta := h.blockMeta
  dealloc := h.dealloc

/-- Writing a byte slice requires `Frac.full` on `[off, off + bs.length)` and `bm.perm = .rw`.
It updates ONLY the written byte range while automatically framing ALL OTHER BYTES
OF THE SAME BLOCK `b` (in both `h` and `F`) untouched! -/
theorem Holds.writeBytes_of_live {m : Mem} {h F : Heaplet} {b : BlockId} {bm : BlockMeta}
    {off : Int64} {bs : List MemByte} {blk : Block}
    (hH : Holds m h F)
    (hlive : m.blocks b = some blk)
    (hmeta : h.blockMeta b = some bm)
    (hrw : bm.perm = .rw)
    (hoff : 0 ≤ off.toInt)
    (hbound : off.toInt.toNat + bs.length ≤ bm.size)
    (hfull : ∀ i < bs.length, ∃ old, h.bytes (b, off.toInt.toNat + i) = some (Frac.full, old)) :
    ∃ m', m.writeBytes b off bs = some m' ∧
      Holds m' (updateBytes h b off.toInt.toNat bs) F := by
  have hbm : BlockMeta.ofBlock blk = bm := hH.meta_eq hmeta hlive
  have hblk_rw : blk.perm = .rw := by
    have : (BlockMeta.ofBlock blk).perm = bm.perm := congrArg BlockMeta.perm hbm
    simpa [BlockMeta.ofBlock, hrw] using this
  have hblk_sz : blk.size = bm.size := by
    have : (BlockMeta.ofBlock blk).size = bm.size := congrArg BlockMeta.size hbm
    simpa [BlockMeta.ofBlock] using this
  have hin : Mem.inBounds blk off bs.length = true :=
    inBounds_iff.mpr ⟨hoff, hblk_sz ▸ hbound⟩
  obtain ⟨m', hwb⟩ := writeBytes_eq_some hlive hblk_rw hin
  have hblk' := writeBytes_blocks_eq hlive hwb
  have hnb : m'.nextBlock = m.nextBlock := writeBytes_nextBlock hwb
  let base := off.toInt.toNat
  let h' := updateBytes h b base bs
  have hFnone : ∀ i < bs.length, F.bytes (b, base + i) = none := by
    intro i hi
    obtain ⟨old, hbi⟩ := hfull i hi
    cases eF : F.bytes (b, base + i) with
    | none => rfl
    | some pv =>
      exfalso
      exact Frac.not_compat_full_left pv.1 (hH.1.1 (b, base + i) Frac.full old pv.1 pv.2 hbi eF).1
  have hCompat' : Compat h' F := by
    refine ⟨?_, hH.1.2.1, hH.1.2.2⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    dsimp only [h', updateBytes] at e1
    split at e1
    · next hcond =>
      obtain ⟨rfl, hlo, hhi⟩ := hcond
      have hidx : i - base < bs.length := by omega
      have hFn := hFnone (i - base) hidx
      have hadd : base + (i - base) = i := by omega
      rw [hadd] at hFn
      rw [hFn] at e2; cases e2
    · exact hH.1.1 (x, i) q1 v1 q2 v2 e1 e2
  refine ⟨m', hwb, hCompat', ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x i q v he
    by_cases hxb : x = b
    · subst hxb
      by_cases hinr : off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length
      · have hFn := hFnone (i - base) (by omega)
        have hadd : base + (i - base) = i := by omega
        rw [hadd] at hFn
        have he1 : h'.bytes (x, i) = some (Frac.full, bs[i - off.toInt.toNat]'(by omega)) := by
          dsimp only [h', updateBytes, base]
          split
          · rfl
          · next h => exact absurd ⟨rfl, hinr.1, hinr.2⟩ h
        have hop : (op h' F).bytes (x, i) = some (Frac.full, bs[i - off.toInt.toNat]'(by omega)) := by
          simp only [op, he1, hFn]
        rw [hop, Option.some.injEq, Prod.mk.injEq] at he
        refine ⟨_, hblk', ?_, ?_⟩
        · change i < blk.size; omega
        · have hiLen : i - off.toInt.toNat < bs.length := by omega
          have hget : bs[i - off.toInt.toNat]?.getD MemByte.undef = bs[i - off.toInt.toNat]'hiLen := by
            rw [List.getElem?_eq_getElem hiLen]; rfl
          show (if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length then
            bs[i - off.toInt.toNat]?.getD MemByte.undef else blk.bytes i) = v
          split
          · rw [hget]; exact he.2
          · next h => exact absurd hinr h
      · have he1 : h'.bytes (x, i) = h.bytes (x, i) := by
          dsimp only [h', updateBytes, base]
          split
          · next h => exact absurd ⟨h.2.1, h.2.2⟩ hinr
          · rfl
        have hop : (op h' F).bytes (x, i) = (op h F).bytes (x, i) := by
          simp only [op, he1]
        rw [hop] at he
        obtain ⟨blk0, hblk0, hlt, hv⟩ := hH.2.1 x i q v he
        rw [hlive, Option.some.injEq] at hblk0
        subst hblk0
        refine ⟨_, hblk', hlt, ?_⟩
        show (if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length then
          bs[i - off.toInt.toNat]?.getD MemByte.undef else blk.bytes i) = v
        split
        · next h => exact absurd h hinr
        · exact hv
    · have he1 : h'.bytes (x, i) = h.bytes (x, i) := by
        simp [h', updateBytes, hxb]
      have hop : (op h' F).bytes (x, i) = (op h F).bytes (x, i) := by
        simp [op, he1]
      rw [hop] at he
      obtain ⟨blk0, hblk0, hlt, hv⟩ := hH.2.1 x i q v he
      exact ⟨blk0, (writeBytes_blocks_ne hwb hxb).trans hblk0, hlt, hv⟩
  · intro x xm hm
    have hm0 : (op h F).blockMeta x = some xm := hm
    obtain ⟨hlt, hagree⟩ := hH.2.2.1 x xm hm0
    refine ⟨hnb.symm ▸ hlt, ?_⟩
    intro blk0 hblk0
    by_cases hxb : x = b
    · subst hxb
      rw [hblk', Option.some.injEq] at hblk0
      subst hblk0
      rw [BlockMeta.ofBlock_with_bytes]
      exact hagree blk hlive
    · rw [writeBytes_blocks_ne hwb hxb] at hblk0
      exact hagree blk0 hblk0
  · intro x sz kd hd
    have hd0 : (op h F).dealloc x = some (sz, kd) := hd
    obtain ⟨blk0, hblk0, hsz, hkd⟩ := hH.2.2.2 x sz kd hd0
    by_cases hxb : x = b
    · subst hxb
      rw [hlive, Option.some.injEq] at hblk0
      subst hblk0
      exact ⟨_, hblk', hsz, hkd⟩
    · exact ⟨blk0, (writeBytes_blocks_ne hwb hxb).trans hblk0, hsz, hkd⟩

/-- Writing a non-empty byte slice needs only `h.blockMeta b = some bm` (`bm.perm = .rw`)
and `Frac.full` ownership of the slice bytes; block liveness and bounds are inferred. -/
theorem Holds.writeBytes {m : Mem} {h F : Heaplet} {b : BlockId} {bm : BlockMeta}
    {off : Int64} {bs : List MemByte}
    (hH : Holds m h F)
    (hmeta : h.blockMeta b = some bm)
    (hrw : bm.perm = .rw)
    (hoff : 0 ≤ off.toInt)
    (hne : 0 < bs.length)
    (hfull : ∀ i < bs.length, ∃ old, h.bytes (b, off.toInt.toNat + i) = some (Frac.full, old)) :
    ∃ m', m.writeBytes b off bs = some m' ∧
      Holds m' (updateBytes h b off.toInt.toNat bs) F := by
  obtain ⟨old0, h0⟩ := hfull 0 hne
  obtain ⟨blk, hlive, _, _⟩ := hH.byte h0
  obtain ⟨oldL, hL⟩ := hfull (bs.length - 1) (by omega)
  obtain ⟨blk', hlive', hlt, _⟩ := hH.byte hL
  rw [hlive, Option.some.injEq] at hlive'
  subst hlive'
  have hbm := hH.meta_eq hmeta hlive
  have hsz : blk.size = bm.size := by
    have := congrArg BlockMeta.size hbm; simpa [BlockMeta.ofBlock] using this
  exact hH.writeBytes_of_live hlive hmeta hrw hoff (by omega) hfull

/-- Concrete allocation yields `dealloc`, `meta`, and full ownership of all `[0, size)`
initial bytes of the fresh block `bid`, composed compatibly with existing `h` and `F`. -/
theorem Holds.alloc {m : Mem} {h F : Heaplet}
    (hH : Holds m h F)
    (size align : Nat) (perm : Machine.Perm) (kind : AllocKind)
    (baseAddr : UInt64) (init : Nat → MemByte)
    (hsz : size < ptrDiffLimit) (hal : 0 < align) (hba : baseAddr.toNat % align = 0) :
    let res := m.alloc size align perm kind baseAddr init hsz hal hba
    let bid := res.1
    let m' := res.2
    let initList := (List.range size).map init
    let bm : BlockMeta := ⟨size, align, perm, kind, baseAddr⟩
    let hNew := op (deallocOnly bid size kind) (op (metaOnly bid bm) (bytesSlice bid 0 Frac.full initList))
    Compat hNew h ∧ Holds m' (op hNew h) F := by
  intro res bid m' initList bm hNew
  have hbid : bid = m.nextBlock := rfl
  have hfresh : m.blocks bid = none := m.fresh bid (Nat.le_refl _)
  have hNoBytes : ∀ o, (op h F).bytes (bid, o) = none := by
    intro o
    cases e : (op h F).bytes (bid, o) with
    | none => rfl
    | some pv =>
      obtain ⟨blk, hblk, _, _⟩ := hH.2.1 bid o pv.1 pv.2 e
      rw [hfresh] at hblk; cases hblk
  have hNoMeta : (op h F).blockMeta bid = none := by
    cases e : (op h F).blockMeta bid with
    | none => rfl
    | some xm =>
      have hlt : bid < m.nextBlock := (hH.2.2.1 bid xm e).1
      rw [hbid] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)
  have hNoDealloc : (op h F).dealloc bid = none := by
    cases e : (op h F).dealloc bid with
    | none => rfl
    | some d =>
      obtain ⟨blk, hblk, _, _⟩ := hH.2.2.2 bid d.1 d.2 e
      rw [hfresh] at hblk; cases hblk
  have hNewBytes : ∀ x o, hNew.bytes (x, o) =
      if x = bid ∧ o < size then some (Frac.full, init o) else none := by
    intro x o
    simp only [hNew, op, deallocOnly, metaOnly, bytesSlice, initList, List.length_map,
      List.length_range, Nat.zero_le, Nat.zero_add, true_and]
    by_cases hcond : x = bid ∧ o < size
    · simp [hcond]
    · simp [hcond]
  have hNewMeta : ∀ x, hNew.blockMeta x = if x = bid then some bm else none := by
    intro x
    by_cases hx : x = bid <;> simp [hNew, op, deallocOnly, metaOnly, bytesSlice, hx]
  have hNewDealloc : ∀ x, hNew.dealloc x = if x = bid then some (size, kind) else none := by
    intro x
    by_cases hx : x = bid <;> simp [hNew, op, deallocOnly, metaOnly, bytesSlice, hx]
  have hCompatAll : Compat hNew (op h F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, o⟩ q1 v1 q2 v2 e1 e2
      rw [hNewBytes] at e1
      split at e1
      · next hcond =>
        rw [hcond.1, hNoBytes o] at e2; cases e2
      · cases e1
    · intro x m1 m2 e1 e2
      rw [hNewMeta] at e1
      split at e1
      · next hx => subst hx; rw [hNoMeta] at e2; cases e2
      · cases e1
    · intro x
      by_cases hx : x = bid
      · subst hx; exact .inr hNoDealloc
      · left; rw [hNewDealloc]; simp [hx]
  have ⟨hNewH, hNewHF⟩ := compat_op_right hH.1 hCompatAll
  refine ⟨hNewH, hNewHF, ?_⟩
  have hblkEq : m'.blocks bid = some ⟨size, align, perm, kind, baseAddr, init, hsz, hal, hba⟩ :=
    alloc_blocks_eq m size align perm kind baseAddr init hsz hal hba
  have hnb : m'.nextBlock = m.nextBlock + 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x o q v he
    by_cases hxb : x = bid
    · subst hxb
      rw [op_assoc] at he
      have hFn : (op h F).bytes (bid, o) = none := hNoBytes o
      have he' : hNew.bytes (bid, o) = some (q, v) := by
        change (match hNew.bytes (bid, o), (op h F).bytes (bid, o) with
          | none, x => x
          | x, none => x
          | some (q1, v1), some (q2, _) => some (Frac.add q1 q2, v1)) = some (q, v) at he
        rw [hFn] at he
        cases e : hNew.bytes (bid, o) with
        | none => rw [e] at he; cases he
        | some pv => rw [e] at he; exact he
      rw [hNewBytes] at he'
      by_cases ho : o < size
      · simp only [ho, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he'
        obtain ⟨_, rfl⟩ := he'
        exact ⟨_, hblkEq, ho, rfl⟩
      · simp [ho] at he'
    · rw [op_assoc] at he
      have hnb1 : hNew.bytes (x, o) = none := by rw [hNewBytes]; simp [hxb]
      simp only [op, hnb1] at he
      obtain ⟨blk0, hblk0, hlt, hv⟩ := hH.2.1 x o q v he
      exact ⟨blk0, (alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba hxb).trans hblk0, hlt, hv⟩
  · intro x xm hm
    by_cases hxb : x = bid
    · subst hxb
      rw [op_assoc] at hm
      simp only [op, hNewMeta, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      refine ⟨by rw [hnb, hbid]; exact Nat.lt_succ_self _, ?_⟩
      intro blk0 hblk0
      rw [hblkEq, Option.some.injEq] at hblk0
      subst hblk0; rfl
    · rw [op_assoc] at hm
      have hnm : hNew.blockMeta x = none := by rw [hNewMeta]; simp [hxb]
      simp only [op, hnm] at hm
      obtain ⟨hlt, hagree⟩ := hH.2.2.1 x xm hm
      refine ⟨by rw [hnb]; exact Nat.lt_succ_of_lt hlt, ?_⟩
      intro blk0 hblk0
      rw [alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba hxb] at hblk0
      exact hagree blk0 hblk0
  · intro x sz' kd' hd
    by_cases hxb : x = bid
    · subst hxb
      rw [op_assoc] at hd
      simp only [op, hNewDealloc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨_, hblkEq, rfl, rfl⟩
    · rw [op_assoc] at hd
      have hnd : hNew.dealloc x = none := by rw [hNewDealloc]; simp [hxb]
      simp only [op, hnd] at hd
      obtain ⟨blk0, hblk0, hsz', hkd'⟩ := hH.2.2.2 x sz' kd' hd
      exact ⟨blk0, (alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba hxb).trans hblk0, hsz', hkd'⟩

/-- Generic block-drop lemma backing both `free` and `freeStack`: consuming `dealloc b (sz, kd)`
and full ownership of all bytes `[0, sz)` drops block `b` from concrete memory while keeping
any remaining heaplet `hRest` and frame `F` (even if `F` still carries duplicable `BlockInfo b`)! -/
private theorem Holds.drop_block_core {m m' : Mem} {hBlk hRest F : Heaplet}
    {b sz : Nat} {kd : AllocKind}
    (hH : Holds m (op hBlk hRest) F)
    (hBR : Compat hBlk hRest)
    (hdealloc : hBlk.dealloc b = some (sz, kd))
    (hfull : ∀ o < sz, ∃ v, hBlk.bytes (b, o) = some (Frac.full, v))
    (hnb : m'.nextBlock = m.nextBlock)
    (hbNone : m'.blocks b = none)
    (hother : ∀ x, x ≠ b → m'.blocks x = m.blocks x) :
    Holds m' hRest F := by
  have hCompatRF : Compat hRest F := (compat_op_left hBR hH.1).1
  have hCompatBlkRF : Compat hBlk (op hRest F) := (compat_op_left hBR hH.1).2
  have hOpDealloc : (op hBlk hRest).dealloc b = some (sz, kd) := by simp [op, hdealloc]
  obtain ⟨blk, hblk, hsz, _⟩ := hH.dealloc_eq hOpDealloc
  have hRFNoByte : ∀ o, (op hRest F).bytes (b, o) = none := by
    intro o
    cases e : (op hRest F).bytes (b, o) with
    | none => rfl
    | some pv =>
      exfalso
      have hvRF : ValidIn m (op hRest F) :=
        ((ValidIn.op_iff hCompatBlkRF).mp (by rw [← op_assoc]; exact hH.2)).2
      obtain ⟨blk', hblk', hlt, _⟩ := hvRF.1 b o pv.1 pv.2 e
      rw [hblk, Option.some.injEq] at hblk'
      subst hblk'
      obtain ⟨v0, hv0⟩ := hfull o (hsz ▸ hlt)
      exact Frac.not_compat_full_left pv.1 (hCompatBlkRF.1 (b, o) Frac.full v0 pv.1 pv.2 hv0 e).1
  have hRFNoDealloc : (op hRest F).dealloc b = none := by
    rcases hCompatBlkRF.2.2 b with h1 | h2
    · rw [hdealloc] at h1; cases h1
    · exact h2
  have hvRF : ValidIn m (op hRest F) :=
    ((ValidIn.op_iff hCompatBlkRF).mp (by rw [← op_assoc]; exact hH.2)).2
  refine ⟨hCompatRF, ?_, ?_, ?_⟩
  · intro x o q v he
    have hxb : x ≠ b := by
      rintro rfl; rw [hRFNoByte o] at he; cases he
    obtain ⟨blk0, hblk0, hlt, hv⟩ := hvRF.1 x o q v he
    exact ⟨blk0, (hother x hxb).trans hblk0, hlt, hv⟩
  · intro x xm hm
    obtain ⟨hlt, hagree⟩ := hvRF.2.1 x xm hm
    refine ⟨hnb.symm ▸ hlt, ?_⟩
    intro blk0 hblk0
    by_cases hxb : x = b
    · subst hxb; rw [hbNone] at hblk0; cases hblk0
    · rw [hother x hxb] at hblk0
      exact hagree blk0 hblk0
  · intro x sz' kd' hd
    have hxb : x ≠ b := by
      rintro rfl; rw [hRFNoDealloc] at hd; cases hd
    obtain ⟨blk0, hblk0, hsz', hkd'⟩ := hvRF.2.2 x sz' kd' hd
    exact ⟨blk0, (hother x hxb).trans hblk0, hsz', hkd'⟩

/-- Heap deallocation (`free`): consumes exclusive `dealloc b (sz, .heap)` and full ownership
of `[0, sz)`, returning the updated concrete memory with `hRest` and `F` preserved. -/
theorem Holds.free {m : Mem} {hBlk hRest F : Heaplet} {b sz : Nat}
    (hH : Holds m (op hBlk hRest) F)
    (hBR : Compat hBlk hRest)
    (hdealloc : hBlk.dealloc b = some (sz, .heap))
    (hfull : ∀ o < sz, ∃ v, hBlk.bytes (b, o) = some (Frac.full, v)) :
    ∃ m', m.free b = some m' ∧ Holds m' hRest F := by
  have hOpDealloc : (op hBlk hRest).dealloc b = some (sz, .heap) := by simp [op, hdealloc]
  obtain ⟨blk, hblk, _, hkd⟩ := hH.dealloc_eq hOpDealloc
  have hfree : m.free b = some
      { blocks := fun x => if x == b then none else m.blocks x
        nextBlock := m.nextBlock
        fresh := by
          intro x hx; split
          · rfl
          · exact m.fresh x hx } := by
    simp [Mem.free, hblk, hkd]
  refine ⟨_, hfree, ?_⟩
  exact hH.drop_block_core hBR hdealloc hfull rfl (by simp) (fun x hx => by simp [hx])

/-- Stack frame deallocation (`freeStack [b]`): consumes exclusive `dealloc b (sz, .stack)`
and full ownership of `[0, sz)`. -/
theorem Holds.freeStack {m : Mem} {hBlk hRest F : Heaplet} {b sz : Nat}
    (hH : Holds m (op hBlk hRest) F)
    (hBR : Compat hBlk hRest)
    (hdealloc : hBlk.dealloc b = some (sz, .stack))
    (hfull : ∀ o < sz, ∃ v, hBlk.bytes (b, o) = some (Frac.full, v)) :
    Holds (m.freeStack [b]) hRest F := by
  have hOpDealloc : (op hBlk hRest).dealloc b = some (sz, .stack) := by simp [op, hdealloc]
  obtain ⟨blk, hblk, _, hkd⟩ := hH.dealloc_eq hOpDealloc
  exact hH.drop_block_core hBR hdealloc hfull (freeStack_nextBlock m [b])
    (freeStack_blocks_mem_stack m [b] (by simp) hblk hkd)
    (fun x hx => freeStack_blocks_not_mem m [b] (by simp [hx]))

/-! ## Bridge to `C99.Spec.FramePreserved` -/

/-- A heaplet mentions block `b` if it holds any byte, metadata, or deallocation entry at `b`. -/
def Mentions (h : Heaplet) (b : BlockId) : Prop :=
  (∃ o, (h.bytes (b, o)).isSome = true) ∨ (h.blockMeta b).isSome = true ∨ (h.dealloc b).isSome = true

/-- Every block mentioned in `h` lies outside `allowed`. -/
def DisjointFromSet (h : Heaplet) (allowed : BlockSet) : Prop :=
  ∀ b, Mentions h b → ¬ allowed b

/-- Monotone allocation frontier with no block-ID reuse (holds for every `Machine.Mem` step). -/
def NoReuse (m m' : Mem) : Prop :=
  m.nextBlock ≤ m'.nextBlock ∧ ∀ b < m.nextBlock, m.blocks b = none → m'.blocks b = none

theorem NoReuse.refl (m : Mem) : NoReuse m m :=
  ⟨Nat.le_refl _, fun _ _ h => h⟩

theorem NoReuse.trans {m1 m2 m3 : Mem} (h12 : NoReuse m1 m2) (h23 : NoReuse m2 m3) :
    NoReuse m1 m3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun b hb hnone =>
    h23.2 b (Nat.lt_of_lt_of_le hb h12.1) (h12.2 b hb hnone)⟩

/-- Any heaplet whose footprint lies outside `allowed` remains valid across any transition
satisfying `C99.Spec.FramePreserved m m' allowed` and `NoReuse m m'`. -/
theorem ValidIn.of_framePreserved {m m' : Mem} {H : Heaplet} {allowed : BlockSet}
    (hv : ValidIn m H)
    (hfp : FramePreserved m m' allowed)
    (hnr : NoReuse m m')
    (hdisj : DisjointFromSet H allowed) :
    ValidIn m' H := by
  refine ⟨?_, ?_, ?_⟩
  · intro b o q v hb
    obtain ⟨blk, hblk, hlt, hval⟩ := hv.1 b o q v hb
    have hna : ¬ allowed b := hdisj b (.inl ⟨o, by simp [hb]⟩)
    have heq := hfp.1 b (by simp [hblk]) hna
    exact ⟨blk, heq.trans hblk, hlt, hval⟩
  · intro b bm hm
    obtain ⟨hlt, hagree⟩ := hv.2.1 b bm hm
    have hna : ¬ allowed b := hdisj b (.inr (.inl (by simp [hm])))
    refine ⟨Nat.lt_of_lt_of_le hlt hnr.1, ?_⟩
    intro blk' hblk'
    cases e : m.blocks b with
    | some blk =>
      have heq := hfp.1 b (by simp [e]) hna
      rw [heq, e, Option.some.injEq] at hblk'
      subst hblk'
      exact hagree blk e
    | none =>
      have hnone := hnr.2 b hlt e
      rw [hnone] at hblk'
      cases hblk'
  · intro b sz kd hd
    obtain ⟨blk, hblk, hsz, hkd⟩ := hv.2.2 b sz kd hd
    have hna : ¬ allowed b := hdisj b (.inr (.inr (by simp [hd])))
    have heq := hfp.1 b (by simp [hblk]) hna
    exact ⟨blk, heq.trans hblk, hsz, hkd⟩

/-- Bridge from `C99.Spec.FramePreserved` to PCM `Holds`: any frame `F` outside `allowed`
is automatically preserved when the owned heaplet updates to a valid compatible `h'`. -/
theorem Holds.frame_preserved {m m' : Mem} {h h' F : Heaplet} {allowed : BlockSet}
    (hH : Holds m h F)
    (hfp : FramePreserved m m' allowed)
    (hnr : NoReuse m m')
    (hdisj : DisjointFromSet F allowed)
    (hcompat : Compat h' F)
    (hvalid' : ValidIn m' h') :
    Holds m' h' F :=
  ⟨hcompat, (ValidIn.op_iff hcompat).mpr ⟨hvalid', hH.valid_frame.of_framePreserved hfp hnr hdisj⟩⟩

/-- Variant of `Holds.frame_preserved` for live-metadata frames (such as `ofPMem F`),
requiring only `FramePreserved` and `m.nextBlock ≤ m'.nextBlock` without `NoReuse`. -/
theorem Holds.frame_preserved_live {m m' : Mem} {h h' F : Heaplet} {allowed : BlockSet}
    (hH : Holds m h F)
    (hfp : FramePreserved m m' allowed)
    (hnb : m.nextBlock ≤ m'.nextBlock)
    (hdisj : DisjointFromSet F allowed)
    (hlive : ∀ b bm, F.blockMeta b = some bm → (m.blocks b).isSome = true)
    (hcompat : Compat h' F)
    (hvalid' : ValidIn m' h') :
    Holds m' h' F := by
  refine ⟨hcompat, (ValidIn.op_iff hcompat).mpr ⟨hvalid', ?_⟩⟩
  have hv := hH.valid_frame
  refine ⟨?_, ?_, ?_⟩
  · intro b o q v hb
    obtain ⟨blk, hblk, hlt, hval⟩ := hv.1 b o q v hb
    have hna : ¬ allowed b := hdisj b (.inl ⟨o, by simp [hb]⟩)
    exact ⟨blk, (hfp.1 b (by simp [hblk]) hna).trans hblk, hlt, hval⟩
  · intro b bm hm
    obtain ⟨hlt, hagree⟩ := hv.2.1 b bm hm
    have hna : ¬ allowed b := hdisj b (.inr (.inl (by simp [hm])))
    have hl := hlive b bm hm
    cases e : m.blocks b with
    | none => simp [e] at hl
    | some blk =>
      refine ⟨Nat.lt_of_lt_of_le hlt hnb, ?_⟩
      intro blk' hblk'
      have heq := hfp.1 b (by simp [e]) hna
      rw [heq, e, Option.some.injEq] at hblk'
      subst hblk'
      exact hagree blk e
  · intro b sz kd hd
    obtain ⟨blk, hblk, hsz, hkd⟩ := hv.2.2 b sz kd hd
    have hna : ¬ allowed b := hdisj b (.inr (.inr (by simp [hd])))
    exact ⟨blk, (hfp.1 b (by simp [hblk]) hna).trans hblk, hsz, hkd⟩

/-- Concrete `writeBytes` on block `b` satisfies `FramePreserved` (with `allowed := (· = b)`)
and `NoReuse`. -/
theorem writeBytes_framePreserved {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') :
    FramePreserved m m' (· = b) ∧ NoReuse m m' := by
  refine ⟨⟨fun x _ hne => writeBytes_blocks_ne hw hne, fun x blk hnone hsome hne => ?_⟩,
    Nat.le_of_eq (writeBytes_nextBlock hw).symm, fun x _ hnone => ?_⟩
  · rw [writeBytes_blocks_ne hw hne, hnone] at hsome; cases hsome
  · by_cases hxb : x = b
    · subst hxb
      unfold Mem.writeBytes at hw
      split at hw
      · cases hw
      · next blk0 hblk0 => rw [hnone] at hblk0; cases hblk0
    · rw [writeBytes_blocks_ne hw hxb, hnone]

/-- Concrete `alloc` satisfies `FramePreserved` (with `allowed := (· = m.nextBlock)`) and `NoReuse`. -/
theorem alloc_framePreserved (m : Mem) (size align : Nat) (perm : Machine.Perm) (kind : AllocKind)
    (baseAddr : UInt64) (init : Nat → MemByte)
    (hsz : size < ptrDiffLimit) (hal : 0 < align) (hba : baseAddr.toNat % align = 0) :
    let m' := (m.alloc size align perm kind baseAddr init hsz hal hba).2
    FramePreserved m m' (· = m.nextBlock) ∧ NoReuse m m' := by
  refine ⟨⟨fun x _ hne => alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba hne,
    fun x blk hnone hsome hne => ?_⟩, Nat.le_succ _, fun x hx hnone => ?_⟩
  · rw [alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba hne, hnone] at hsome
    cases hsome
  · rw [alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba (Nat.ne_of_lt hx), hnone]

/-- Concrete `free` on block `b` satisfies `FramePreserved` (with `allowed := (· = b)`) and `NoReuse`. -/
theorem free_framePreserved {m m' : Mem} {b : BlockId} (hf : m.free b = some m') :
    FramePreserved m m' (· = b) ∧ NoReuse m m' := by
  unfold Mem.free at hf
  split at hf
  · split at hf
    · cases hf
      refine ⟨⟨fun x _ hne => by simp [hne], fun x blk hnone hsome hne => ?_⟩,
        Nat.le_refl _, fun x _ hnone => by by_cases hxb : x = b <;> simp [hxb, hnone]⟩
      simp [hne, hnone] at hsome
    · cases hf
  · cases hf

/-- A full-block entry `ofBlock b blk` inside the frame `F` guarantees that `m'` still
contains block `b` with identical metadata and identical bytes on `[0, blk.size)`. -/
theorem Holds.frame_ofBlock_eq {m' : Mem} {h' F : Heaplet} {b : BlockId} {blk : Block}
    (hH : Holds m' h' (op (ofBlock b blk) F)) (hc : Compat (ofBlock b blk) F) :
    ∃ blk', m'.blocks b = some blk' ∧
      BlockMeta.ofBlock blk' = BlockMeta.ofBlock blk ∧
      ∀ o < blk.size, blk'.bytes o = blk.bytes o := by
  have hv := ((ValidIn.op_iff hc).mp hH.valid_frame).1
  obtain ⟨blk', hblk', _, _⟩ := hv.2.2 b blk.size blk.kind (by simp [ofBlock])
  have hbm := (hv.2.1 b (BlockMeta.ofBlock blk) (by simp [ofBlock])).2 blk' hblk'
  refine ⟨blk', hblk', hbm, fun o ho => ?_⟩
  obtain ⟨blk'', hblk'', _, hv'⟩ := hv.1 b o Frac.full (blk.bytes o) (by simp [ofBlock, ho])
  rw [hblk', Option.some.injEq] at hblk''
  subst hblk''
  exact hv'

/-! ## Bridge to Legacy `C99.Logic.PMem` -/

/-- Lossless embedding of legacy whole-block `C99.Logic.PMem` into the byte-granular PCM. -/
def ofPMem (pm : C99.Logic.PMem) : Heaplet where
  bytes := fun (b, o) =>
    match pm b with
    | some blk => if o < blk.size then some (Frac.full, blk.bytes o) else none
    | none => none
  blockMeta := fun b => (pm b).map BlockMeta.ofBlock
  dealloc := fun b => (pm b).map fun blk => (blk.size, blk.kind)

@[simp] theorem ofPMem_empty : ofPMem C99.Logic.PMem.empty = empty := by
  apply ext <;> funext x <;> rfl

theorem ofPMem_single (b : BlockId) (blk : Block) :
    ofPMem (C99.Logic.PMem.single b blk) = ofBlock b blk := by
  apply ext
  · funext ⟨x, o⟩
    simp only [ofPMem, C99.Logic.PMem.single, ofBlock]
    by_cases hx : x = b <;> simp [hx]
  · funext x
    simp only [ofPMem, C99.Logic.PMem.single, ofBlock]
    by_cases hx : x = b <;> simp [hx]
  · funext x
    simp only [ofPMem, C99.Logic.PMem.single, ofBlock]
    by_cases hx : x = b <;> simp [hx]

theorem ofPMem_compat_iff (p1 p2 : C99.Logic.PMem) :
    Compat (ofPMem p1) (ofPMem p2) ↔ C99.Logic.PMem.Disj p1 p2 := by
  constructor
  · intro hc b
    rcases hc.2.2 b with h1 | h2
    · left; simp only [ofPMem, Option.map_eq_none_iff] at h1; exact h1
    · right; simp only [ofPMem, Option.map_eq_none_iff] at h2; exact h2
  · intro hd
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨b, o⟩ q1 v1 q2 v2 e1 e2
      rcases hd b with hb1 | hb2
      · simp [ofPMem, hb1] at e1
      · simp [ofPMem, hb2] at e2
    · intro b m1 m2 e1 e2
      rcases hd b with hb1 | hb2
      · simp [ofPMem, hb1] at e1
      · simp [ofPMem, hb2] at e2
    · intro b
      rcases hd b with hb1 | hb2
      · left; simp [ofPMem, hb1]
      · right; simp [ofPMem, hb2]

theorem ofPMem_union {p1 p2 : C99.Logic.PMem} (hd : C99.Logic.PMem.Disj p1 p2) :
    ofPMem (C99.Logic.PMem.union p1 p2) = op (ofPMem p1) (ofPMem p2) := by
  apply ext
  · funext ⟨b, o⟩
    rcases hd b with hb1 | hb2
    · simp [ofPMem, op, C99.Logic.PMem.union, hb1]
    · simp only [ofPMem, op, C99.Logic.PMem.union, hb2]
      cases p1 b with
      | none => rfl
      | some blk => by_cases ho : o < blk.size <;> simp [ho]
  · funext b
    rcases hd b with hb1 | hb2
    · simp [ofPMem, op, C99.Logic.PMem.union, hb1]
    · simp only [ofPMem, op, C99.Logic.PMem.union, hb2]
      cases p1 b <;> simp
  · funext b
    rcases hd b with hb1 | hb2
    · simp [ofPMem, op, C99.Logic.PMem.union, hb1]
    · simp only [ofPMem, op, C99.Logic.PMem.union, hb2]
      cases p1 b <;> simp

theorem ofPMem_holds {m : Mem} {h F : C99.Logic.PMem} (hH : C99.Logic.Holds m h F) :
    Holds m (ofPMem h) (ofPMem F) := by
  have hc : Compat (ofPMem h) (ofPMem F) := (ofPMem_compat_iff h F).mpr hH.1
  refine ⟨hc, ?_⟩
  rw [← ofPMem_union hH.1]
  have hmem : ∀ b blk, C99.Logic.PMem.union h F b = some blk → m.blocks b = some blk := by
    intro b blk hu
    rcases C99.Logic.PMem.union_some.mp hu with h1 | ⟨_, h2⟩
    · exact hH.2 b blk (.inl h1)
    · exact hH.2 b blk (.inr h2)
  refine ⟨?_, ?_, ?_⟩
  · intro b o q v hb
    simp only [ofPMem] at hb
    cases eu : C99.Logic.PMem.union h F b with
    | none => rw [eu] at hb; cases hb
    | some blk =>
      rw [eu] at hb
      by_cases hlt : o < blk.size
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨_, rfl⟩ := hb
        exact ⟨blk, hmem b blk eu, hlt, rfl⟩
      · simp [hlt] at hb
  · intro b bm hm
    simp only [ofPMem, Option.map_eq_some_iff] at hm
    obtain ⟨blk, eu, rfl⟩ := hm
    have hmb := hmem b blk eu
    refine ⟨lt_nextBlock_of_some hmb, ?_⟩
    intro blk' hblk'
    rw [hmb, Option.some.injEq] at hblk'
    subst hblk'; rfl
  · intro b sz kd hd
    simp only [ofPMem, Option.map_eq_some_iff] at hd
    obtain ⟨blk, eu, heq⟩ := hd
    cases heq
    exact ⟨blk, hmem b blk eu, rfl, rfl⟩

end Heaplet
end SepLogic.PCM
