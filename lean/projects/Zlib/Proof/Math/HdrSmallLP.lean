import Zlib.Proof.Math.HdrSmall

/-!
# Linear relaxation of the small-buffer header bound (`Zlib.Proof.Math.HdrSmallLP`)

`LPV` collects the integer quantities of one dynamic block that the header bound for
`128 ≤ litBuf < 252` depends on (per-depth leaf counts and weights per region of the length
arrays, RLE symbol counts, zero-run counts, block size), and `LPCons DL DD v` the linear facts
about them (Kraft, RLE coverage, Fibonacci weight bounds, arm selection, header against every
comparison code) in the depth case `DL` (literal/length tree) / `DD` (distance tree).
The per-case certificates (`HdrSmallCert*.lean`) prove `LPGoal v` from `LPCons DL DD v`.

Regions: `A` = literals `0 … 255`, `B` = length codes `257 …`, `D` = distance codes;
`e` = the end-of-block code (one length).
-/

namespace Zlib.Proof.HdrSmall

open Zlib.Proof.Math.Trees

/-- The quantities of the relaxation (all lengths are `≤ 11` in this range). -/
structure LPV where
  hA : Nat → Nat
  hB : Nat → Nat
  hD : Nat → Nat
  e : Nat → Nat
  wA : Nat → Nat
  wB : Nat → Nat
  wD : Nat → Nat
  dd : Nat → Nat
  da : Nat → Nat
  qL : Nat → Nat
  qD : Nat → Nat
  qL16 : Nat
  qD16 : Nat
  z0A : Nat
  z17A : Nat
  z18A : Nat
  z0B : Nat
  z17B : Nat
  z18B : Nat
  z0D : Nat
  z17D : Nat
  z18D : Nat
  RA : Nat
  RB : Nat
  RD : Nat
  Lc : Nat
  M : Nat
  n : Nat
  lb : Nat
  H : Nat

/-- Sum over the lengths `1 … 11`. -/
def S11 (f : Nat → Nat) : Nat :=
  f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

/-- Twice the header cost against comparison code `a` (RLE symbol counts `qL, qD, z…`),
plus one bit per RLE symbol (`BlTreeNearOpt 1 2`). -/
def altCost (a : Nat → Nat) (v : LPV) : Nat :=
  S11 (fun l => (2 * a l + 1) * (v.qL l + v.qD l)) +
  (2 * (a 16 + 2) + 1) * (v.qL16 + v.qD16) +
  (2 * a 0 + 1) * (v.z0A + v.z0B + v.z0D) +
  (2 * (a 17 + 3) + 1) * (v.z17A + v.z17B + v.z17D) +
  (2 * (a 18 + 7) + 1) * (v.z18A + v.z18B + v.z18D)

/-- The linear facts of depth case `(DL, DD)`. -/
structure LPCons (DL DD : Nat) (v : LPV) : Prop where
  eob : S11 v.e = 1
  kraftL : S11 (fun l => (v.hA l + v.hB l + v.e l) * 2 ^ (11 - l)) ≤ 2 ^ 11
  kraftD : S11 (fun l => v.hD l * 2 ^ (11 - l)) ≤ 2 ^ 11
  covL : ∀ l, v.qL l ≤ v.hA l + v.hB l + v.e l
  covD : ∀ l, v.qD l ≤ v.hD l
  covLnz : S11 v.qL + 3 * v.qL16 ≤ S11 v.hA + S11 v.hB + S11 v.e
  covDnz : S11 v.qD + 3 * v.qD16 ≤ S11 v.hD
  covZA : v.z0A + 3 * v.z17A + 11 * v.z18A + S11 v.hA ≤ 256
  covZB : v.z0B + 3 * v.z17B + 11 * v.z18B + S11 v.hB ≤ 29
  covZD : v.z0D + 3 * v.z17D + 11 * v.z18D + S11 v.hD ≤ 30
  runsA : v.RA ≤ S11 v.hA + 1
  runsB : v.RB ≤ S11 v.hB + 1
  runsD : v.RD ≤ S11 v.hD + 1
  runsZA : v.RA + S11 v.hA ≤ 256
  runsZB : v.RB + S11 v.hB ≤ 29
  runsZD : v.RD + S11 v.hD ≤ 30
  chunkA : v.z0A + 2 * v.z17A + 2 * v.z18A ≤ 2 * v.RA + 4
  chunkB : v.z0B + 2 * v.z17B + 2 * v.z18B ≤ 2 * v.RB
  chunkD : v.z0D + 2 * v.z17D + 2 * v.z18D ≤ 2 * v.RD
  depA : ∀ l, DL < l → v.hA l = 0
  depB : ∀ l, DL < l → v.hB l = 0
  depD : ∀ l, DD < l → v.hD l = 0
  depE : ∀ l, (DL < l ∨ 1 < fib (DL - l + 1)) → v.e l = 0
  maxL : 1 ≤ v.hA DL + v.hB DL + v.e DL
  maxD : 1 ≤ v.hD DD
  wubA : ∀ l, v.wA l ≤ 251 * v.hA l
  wubB : ∀ l, v.wB l ≤ 251 * v.hB l
  wubD : ∀ l, v.wD l ≤ 251 * v.hD l
  fwA : ∀ l, l ≤ DL → fib (DL - l + 1) * v.hA l ≤ v.wA l + fib (DL - l + 1) * v.da l
  fwB : ∀ l, l ≤ DL → fib (DL - l + 1) * v.hB l ≤ v.wB l
  fwD : ∀ l, l ≤ DD → fib (DD - l + 1) * v.hD l ≤ v.wD l + fib (DD - l + 1) * v.dd l
  dummies : S11 v.dd ≤ if DD = 1 then 3 else 0
  dummiesL : S11 v.da ≤ if DL = 1 then 3 else 0
  sumA : S11 v.wA = v.Lc
  sumB : S11 v.wB = v.M
  sumD : S11 v.wD = v.M
  nsum : v.Lc + v.M = v.n
  fibdepL : fib (DL + 2) ≤ v.n + 3
  fibdepD : fib (DD + 2) ≤ v.M + 2
  nlb : v.n + 1 ≤ v.lb
  lb128 : 128 ≤ v.lb
  lb252 : v.lb ≤ 251
  hopt : v.H + 1 + S11 (fun l => l * (v.wA l + v.wB l + v.wD l + v.e l)) ≤
    S11 (fun l => 9 * v.wA l + 8 * v.wB l + 5 * v.wD l + 7 * v.e l)
  hdr : ∀ a : Nat → Nat, (∀ b < 19, 1 ≤ a b ∧ a b ≤ 16) →
    rs (fun b => 2 ^ (16 - a b)) 19 ≤ 2 ^ 16 → 2 * v.H ≤ 142 + altCost a v

/-- The conclusion: the sharpened allowance of `dyn_compress_prefix_safe_small`. -/
def LPGoal (v : LPV) : Prop := v.H + v.n + v.M + 21 ≤ 8 * v.lb

theorem fib_vals : fib 1 = 1 ∧ fib 2 = 1 ∧ fib 3 = 2 ∧ fib 4 = 3 ∧ fib 5 = 5 ∧ fib 6 = 8 ∧
    fib 7 = 13 ∧ fib 8 = 21 ∧ fib 9 = 34 ∧ fib 10 = 55 ∧ fib 11 = 89 ∧ fib 12 = 144 ∧
    fib 13 = 233 := by decide

theorem fib_v1 : fib 1 = 1 := by decide
theorem fib_v2 : fib 2 = 1 := by decide
theorem fib_v3 : fib 3 = 2 := by decide
theorem fib_v4 : fib 4 = 3 := by decide
theorem fib_v5 : fib 5 = 5 := by decide
theorem fib_v6 : fib 6 = 8 := by decide
theorem fib_v7 : fib 7 = 13 := by decide
theorem fib_v8 : fib 8 = 21 := by decide
theorem fib_v9 : fib 9 = 34 := by decide
theorem fib_v10 : fib 10 = 55 := by decide
theorem fib_v11 : fib 11 = 89 := by decide
theorem fib_v12 : fib 12 = 144 := by decide
theorem fib_v13 : fib 13 = 233 := by decide

/-- Closing step of a certificate: from the multiplier-weighted sum `P ≤ Q` and the linear
identity `X K + S + c₁ + Q = P + Y K + c₂` (checked by `omega` as an identity of linear forms),
with `c₂ + 20 K < c₁`, conclude `X + 21 ≤ Y`. -/
theorem cert_close {P Q X Y S c1 c2 K : Nat} (hs : P ≤ Q)
    (key : X * K + S + c1 + Q = P + Y * K + c2) (hc : c2 + 20 * K < c1) : X + 21 ≤ Y := by
  have h1 : X * K + c1 ≤ Y * K + c2 := by omega
  have h2 : (X + 20) * K < Y * K := by rw [Nat.add_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right h2
  omega

/-! ## Reflected LP dual verifier

Instead of replaying each LP dual certificate with tactic-generated `Nat.add_le_add` chains
and `omega`, we check the dual dominance inequalities and comparison-code Kraft bounds by a
pure computable `Bool` function (`checkDualCert` / `checkDualCertSplit`) proved sound once
below. Each per-case certificate theorem reduces to a single `rfl` proof term.
-/

/-- Lookup table for `fib n` (`n ≤ 13`), avoiding exponential recursion in kernel reduction. -/
def fibFast : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 8
  | 7 => 13 | 8 => 21 | 9 => 34 | 10 => 55 | 11 => 89 | 12 => 144 | 13 => 233
  | n => fib n

theorem fibFast_eq (n : Nat) : fibFast n = fib n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => decide
  | _ + 14 => rfl

/-- Per-length dual weights for lengths `1 … 11`. -/
structure V11 where
  c1 : Nat := 0
  c2 : Nat := 0
  c3 : Nat := 0
  c4 : Nat := 0
  c5 : Nat := 0
  c6 : Nat := 0
  c7 : Nat := 0
  c8 : Nat := 0
  c9 : Nat := 0
  c10 : Nat := 0
  c11 : Nat := 0

def V11.zero : V11 := {}

def V11.get (v : V11) : Nat → Nat
  | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4 | 5 => v.c5 | 6 => v.c6
  | 7 => v.c7 | 8 => v.c8 | 9 => v.c9 | 10 => v.c10 | 11 => v.c11
  | _ => 0

/-- Comparison bit-length code on the 19 RLE symbols `0 … 18`. -/
structure Alt19 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  a8 : Nat
  a9 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a15 : Nat
  a16 : Nat
  a17 : Nat
  a18 : Nat

def Alt19.fn (a : Alt19) : Nat → Nat
  | 0 => a.a0 | 1 => a.a1 | 2 => a.a2 | 3 => a.a3 | 4 => a.a4
  | 5 => a.a5 | 6 => a.a6 | 7 => a.a7 | 8 => a.a8 | 9 => a.a9
  | 10 => a.a10 | 11 => a.a11 | 12 => a.a12 | 13 => a.a13 | 14 => a.a14
  | 15 => a.a15 | 16 => a.a16 | 17 => a.a17 | 18 => a.a18
  | _ => 16

def in16 (x : Nat) : Bool := Nat.ble 1 x && Nat.ble x 16

def Alt19.valid (a : Alt19) : Bool :=
  in16 a.a0 && in16 a.a1 && in16 a.a2 && in16 a.a3 && in16 a.a4 &&
  in16 a.a5 && in16 a.a6 && in16 a.a7 && in16 a.a8 && in16 a.a9 &&
  in16 a.a10 && in16 a.a11 && in16 a.a12 && in16 a.a13 && in16 a.a14 &&
  in16 a.a15 && in16 a.a16 && in16 a.a17 && in16 a.a18 &&
  Nat.ble
    (2 ^ (16 - a.a0) + 2 ^ (16 - a.a1) + 2 ^ (16 - a.a2) + 2 ^ (16 - a.a3) +
     2 ^ (16 - a.a4) + 2 ^ (16 - a.a5) + 2 ^ (16 - a.a6) + 2 ^ (16 - a.a7) +
     2 ^ (16 - a.a8) + 2 ^ (16 - a.a9) + 2 ^ (16 - a.a10) + 2 ^ (16 - a.a11) +
     2 ^ (16 - a.a12) + 2 ^ (16 - a.a13) + 2 ^ (16 - a.a14) + 2 ^ (16 - a.a15) +
     2 ^ (16 - a.a16) + 2 ^ (16 - a.a17) + 2 ^ (16 - a.a18))
    65536

theorem Alt19.valid_bounds {a : Alt19} (h : a.valid = true) :
    ∀ b < 19, 1 ≤ a.fn b ∧ a.fn b ≤ 16 := by
  unfold Alt19.valid in16 at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  intro b hb
  match b with
  | 0 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  | 1 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 2 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 3 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 4 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 5 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 6 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 7 => exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 8 => exact h.1.1.1.1.1.1.1.1.1.1.1.2
  | 9 => exact h.1.1.1.1.1.1.1.1.1.1.2
  | 10 => exact h.1.1.1.1.1.1.1.1.1.2
  | 11 => exact h.1.1.1.1.1.1.1.1.2
  | 12 => exact h.1.1.1.1.1.1.1.2
  | 13 => exact h.1.1.1.1.1.1.2
  | 14 => exact h.1.1.1.1.1.2
  | 15 => exact h.1.1.1.1.2
  | 16 => exact h.1.1.1.2
  | 17 => exact h.1.1.2
  | 18 => exact h.1.2
  | _ + 19 => omega

theorem Alt19.valid_kraft {a : Alt19} (h : a.valid = true) :
    rs (fun b => 2 ^ (16 - a.fn b)) 19 ≤ 2 ^ 16 := by
  unfold Alt19.valid at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  simp only [rs, Alt19.fn, Nat.zero_add]
  exact h.2

/-- Aggregated weighted coefficients from a list of `hdr` comparison-code constraints. -/
structure HdrAgg where
  ok : Bool
  wSum : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q16 : Nat
  z0 : Nat
  z17 : Nat
  z18 : Nat

def HdrAgg.q (g : HdrAgg) : Nat → Nat
  | 1 => g.q1 | 2 => g.q2 | 3 => g.q3 | 4 => g.q4 | 5 => g.q5 | 6 => g.q6
  | 7 => g.q7 | 8 => g.q8 | 9 => g.q9 | 10 => g.q10 | 11 => g.q11
  | _ => 0

def aggHdrs : List (Nat × Alt19) → HdrAgg
  | [] => ⟨true, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | (w, a) :: rest =>
    match aggHdrs rest with
    | ⟨ok, wSum, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q16, z0, z17, z18⟩ =>
      ⟨ok && a.valid,
       w + wSum,
       w * (2 * a.a1 + 1) + q1,
       w * (2 * a.a2 + 1) + q2,
       w * (2 * a.a3 + 1) + q3,
       w * (2 * a.a4 + 1) + q4,
       w * (2 * a.a5 + 1) + q5,
       w * (2 * a.a6 + 1) + q6,
       w * (2 * a.a7 + 1) + q7,
       w * (2 * a.a8 + 1) + q8,
       w * (2 * a.a9 + 1) + q9,
       w * (2 * a.a10 + 1) + q10,
       w * (2 * a.a11 + 1) + q11,
       w * (2 * (a.a16 + 2) + 1) + q16,
       w * (2 * a.a0 + 1) + z0,
       w * (2 * (a.a17 + 3) + 1) + z17,
       w * (2 * (a.a18 + 7) + 1) + z18⟩

/-- Scaled integer dual certificate for `LPCons DL DD v → LPGoal v`. -/
structure DualCert where
  K : Nat
  hdrs : List (Nat × Alt19) := []
  eobLe : Nat := 0
  eobGe : Nat := 0
  kraftL : Nat := 0
  kraftD : Nat := 0
  covL : V11 := V11.zero
  covD : V11 := V11.zero
  covLnz : Nat := 0
  covDnz : Nat := 0
  covZA : Nat := 0
  covZB : Nat := 0
  covZD : Nat := 0
  runsA : Nat := 0
  runsB : Nat := 0
  runsD : Nat := 0
  runsZB : Nat := 0
  runsZD : Nat := 0
  chunkA : Nat := 0
  chunkB : Nat := 0
  chunkD : Nat := 0
  maxL : Nat := 0
  maxD : Nat := 0
  wubB : V11 := V11.zero
  wubD : V11 := V11.zero
  fwA : V11 := V11.zero
  fwB : V11 := V11.zero
  fwD : V11 := V11.zero
  dummies : Nat := 0
  dummiesL : Nat := 0
  sumALe : Nat := 0
  sumBLe : Nat := 0
  sumDLe : Nat := 0
  nsumLe : Nat := 0
  fibdepL : Nat := 0
  fibdepD : Nat := 0
  nlb : Nat := 0
  lb128 : Nat := 0
  lb252 : Nat := 0
  hopt : Nat := 0
  k1LLe : Nat := 0
  k1LGe : Nat := 0
  k1DLe : Nat := 0
  k1DGe : Nat := 0

/-- Optional split bound on a length-1 leaf count (`none`, `= k`, or `≥ k`). -/
inductive BoundSpec (x : Nat) : Nat → Nat → Bool → Prop where
  | none : BoundSpec x 0 0 false
  | eq (k : Nat) (h : x = k) : BoundSpec x k k true
  | ge (k : Nat) (h : k ≤ x) : BoundSpec x k 0 false

theorem BoundSpec.ge_bound {x lo hi : Nat} {useHi : Bool} (hb : BoundSpec x lo hi useHi) :
    lo ≤ x := by
  cases hb with
  | none => exact Nat.zero_le _
  | eq _ h => exact Nat.le_of_eq h.symm
  | ge _ h => exact h

theorem BoundSpec.le_bound {x lo hi : Nat} {useHi : Bool} (hb : BoundSpec x lo hi useHi)
    (hu : useHi = true) : x ≤ hi := by
  cases hb with
  | none => exact Bool.noConfusion hu
  | eq _ h => exact Nat.le_of_eq h
  | ge _ _ => exact Bool.noConfusion hu

def condW (b : Bool) (w : Nat) : Nat := if b then w else 0

def depECond (DL l : Nat) : Bool :=
  Nat.ble (DL + 1) l || Nat.ble 2 (fibFast (DL - l + 1))

theorem depECond_spec {DL l : Nat} (h : depECond DL l = true) :
    DL < l ∨ 1 < fib (DL - l + 1) := by
  unfold depECond at h
  simp only [Bool.or_eq_true, Nat.ble_eq, fibFast_eq] at h
  rcases h with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem nat_cases_1_11 {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ 11) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  match k with
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 3 => exact Or.inr (Or.inr (Or.inl rfl))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 9 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 10 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | 11 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
  | 0 => exact absurd h1 (by decide)
  | _ + 12 => omega

def all11 (p : Nat → Bool) : Bool :=
  p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9 && p 10 && p 11

theorem all11_spec {p : Nat → Bool} (h : all11 p = true) :
    ∀ l, 1 ≤ l → l ≤ 11 → p l = true := by
  unfold all11 at h
  simp only [Bool.and_eq_true] at h
  intro l h1 h2
  rcases nat_cases_1_11 h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- Linear form over all `LPV` fields plus constant term. -/
structure LPForm where
  hA : Nat → Nat := fun _ => 0
  hB : Nat → Nat := fun _ => 0
  hD : Nat → Nat := fun _ => 0
  e : Nat → Nat := fun _ => 0
  wA : Nat → Nat := fun _ => 0
  wB : Nat → Nat := fun _ => 0
  wD : Nat → Nat := fun _ => 0
  dd : Nat → Nat := fun _ => 0
  da : Nat → Nat := fun _ => 0
  qL : Nat → Nat := fun _ => 0
  qD : Nat → Nat := fun _ => 0
  qL16 : Nat := 0
  qD16 : Nat := 0
  z0A : Nat := 0
  z17A : Nat := 0
  z18A : Nat := 0
  z0B : Nat := 0
  z17B : Nat := 0
  z18B : Nat := 0
  z0D : Nat := 0
  z17D : Nat := 0
  z18D : Nat := 0
  RA : Nat := 0
  RB : Nat := 0
  RD : Nat := 0
  Lc : Nat := 0
  M : Nat := 0
  n : Nat := 0
  lb : Nat := 0
  H : Nat := 0
  const : Nat := 0

def evalForm (F : LPForm) (v : LPV) : Nat :=
  S11 (fun l => F.hA l * v.hA l) +
  S11 (fun l => F.hB l * v.hB l) +
  S11 (fun l => F.hD l * v.hD l) +
  S11 (fun l => F.e l * v.e l) +
  S11 (fun l => F.wA l * v.wA l) +
  S11 (fun l => F.wB l * v.wB l) +
  S11 (fun l => F.wD l * v.wD l) +
  S11 (fun l => F.dd l * v.dd l) +
  S11 (fun l => F.da l * v.da l) +
  S11 (fun l => F.qL l * v.qL l) +
  S11 (fun l => F.qD l * v.qD l) +
  F.qL16 * v.qL16 + F.qD16 * v.qD16 +
  F.z0A * v.z0A + F.z17A * v.z17A + F.z18A * v.z18A +
  F.z0B * v.z0B + F.z17B * v.z17B + F.z18B * v.z18B +
  F.z0D * v.z0D + F.z17D * v.z17D + F.z18D * v.z18D +
  F.RA * v.RA + F.RB * v.RB + F.RD * v.RD +
  F.Lc * v.Lc + F.M * v.M + F.n * v.n + F.lb * v.lb + F.H * v.H +
  F.const

def lhsForm (DL DD loL : Nat) (useHiL : Bool) (loD : Nat) (useHiD : Bool)
    (c : DualCert) (g : HdrAgg) : LPForm where
  hA l := c.kraftL * 2 ^ (11 - l) + c.covZA +
    (if l ≤ DL then fibFast (DL - l + 1) * c.fwA.get l else 0) +
    (if l == 1 then condW useHiL c.k1LLe else 0)
  hB l := c.kraftL * 2 ^ (11 - l) + c.covZB + c.runsZB +
    (if l ≤ DL then fibFast (DL - l + 1) * c.fwB.get l else 0) +
    (if l == 1 then condW useHiL c.k1LLe else 0)
  hD l := c.kraftD * 2 ^ (11 - l) + c.covZD + c.runsZD +
    (if l ≤ DD then fibFast (DD - l + 1) * c.fwD.get l else 0) +
    (if l == 1 then condW useHiD c.k1DLe else 0)
  e l := c.eobLe + c.kraftL * 2 ^ (11 - l) + l * c.hopt +
    (if l == 1 then condW useHiL c.k1LLe else 0)
  wA l := c.sumALe + l * c.hopt
  wB l := c.wubB.get l + c.sumBLe + l * c.hopt
  wD l := c.wubD.get l + c.sumDLe + l * c.hopt
  dd _ := c.dummies
  da _ := c.dummiesL
  qL l := c.covL.get l + c.covLnz
  qD l := c.covD.get l + c.covDnz
  qL16 := 3 * c.covLnz
  qD16 := 3 * c.covDnz
  z0A := c.covZA + c.chunkA
  z17A := 3 * c.covZA + 2 * c.chunkA
  z18A := 11 * c.covZA + 2 * c.chunkA
  z0B := c.covZB + c.chunkB
  z17B := 3 * c.covZB + 2 * c.chunkB
  z18B := 11 * c.covZB + 2 * c.chunkB
  z0D := c.covZD + c.chunkD
  z17D := 3 * c.covZD + 2 * c.chunkD
  z18D := 11 * c.covZD + 2 * c.chunkD
  RA := c.runsA
  RB := c.runsB + c.runsZB
  RD := c.runsD + c.runsZD
  Lc := c.nsumLe
  M := c.nsumLe
  n := c.nlb
  lb := c.lb252
  H := c.hopt + 2 * g.wSum
  const := c.eobGe + c.maxL + c.maxD +
    fibFast (DL + 2) * c.fibdepL + fibFast (DD + 2) * c.fibdepD +
    c.nlb + 128 * c.lb128 + c.hopt + loL * c.k1LGe + loD * c.k1DGe

def rhsForm (DL DD hiL : Nat) (useHiL : Bool) (hiD : Nat) (useHiD : Bool)
    (c : DualCert) (g : HdrAgg) : LPForm where
  hA l := c.covL.get l + c.covLnz + c.runsA +
    (if l == DL then c.maxL else 0) + (if l == 1 then c.k1LGe else 0)
  hB l := c.covL.get l + c.covLnz + c.runsB +
    (if l == DL then c.maxL else 0) + 251 * c.wubB.get l + (if l == 1 then c.k1LGe else 0)
  hD l := c.covD.get l + c.covDnz + c.runsD +
    (if l == DD then c.maxD else 0) + 251 * c.wubD.get l + (if l == 1 then c.k1DGe else 0)
  e l := c.eobGe + c.covL.get l + c.covLnz +
    (if l == DL then c.maxL else 0) + 7 * c.hopt + (if l == 1 then c.k1LGe else 0)
  wA l := (if l ≤ DL then c.fwA.get l else 0) + 9 * c.hopt
  wB l := (if l ≤ DL then c.fwB.get l else 0) + 8 * c.hopt
  wD l := (if l ≤ DD then c.fwD.get l else 0) + 5 * c.hopt
  dd l := if l ≤ DD then fibFast (DD - l + 1) * c.fwD.get l else 0
  da l := if l ≤ DL then fibFast (DL - l + 1) * c.fwA.get l else 0
  qL l := g.q l
  qD l := g.q l
  qL16 := g.q16
  qD16 := g.q16
  z0A := g.z0
  z17A := g.z17
  z18A := g.z18
  z0B := g.z0
  z17B := g.z17
  z18B := g.z18
  z0D := g.z0
  z17D := g.z17
  z18D := g.z18
  RA := 2 * c.chunkA
  RB := 2 * c.chunkB
  RD := 2 * c.chunkD
  Lc := c.sumALe
  M := c.sumBLe + c.sumDLe + c.fibdepD
  n := c.nsumLe + c.fibdepL
  lb := c.nlb + c.lb128
  H := 0
  const := c.eobLe + 2048 * c.kraftL + 2048 * c.kraftD +
    256 * c.covZA + 29 * c.covZB + 30 * c.covZD +
    c.runsA + c.runsB + c.runsD + 29 * c.runsZB + 30 * c.runsZD +
    4 * c.chunkA + (if DD == 1 then 3 else 0) * c.dummies + (if DL == 1 then 3 else 0) * c.dummiesL +
    3 * c.fibdepL + 2 * c.fibdepD + 251 * c.lb252 + 142 * g.wSum +
    condW useHiL (hiL * c.k1LLe) + condW useHiD (hiD * c.k1DLe)

def checkWithAgg (DL DD loL hiL : Nat) (useHiL : Bool) (loD hiD : Nat) (useHiD : Bool)
    (c : DualCert) (g : HdrAgg) : Bool :=
  let L := lhsForm DL DD loL useHiL loD useHiD c g
  let R := rhsForm DL DD hiL useHiL hiD useHiD c g
  g.ok &&
  Nat.ble 1 DL && Nat.ble DL 11 && Nat.ble 1 DD && Nat.ble DD 11 &&
  all11 (fun l => Nat.ble (DL + 1) l || Nat.ble (R.hA l) (L.hA l)) &&
  all11 (fun l => Nat.ble (DL + 1) l || Nat.ble (R.hB l) (L.hB l)) &&
  all11 (fun l => Nat.ble (DD + 1) l || Nat.ble (R.hD l) (L.hD l)) &&
  all11 (fun l => depECond DL l || Nat.ble (R.e l) (L.e l)) &&
  all11 (fun l => Nat.ble (R.wA l) (L.wA l)) &&
  all11 (fun l => Nat.ble (R.wB l) (L.wB l)) &&
  all11 (fun l => Nat.ble (R.wD l) (L.wD l)) &&
  all11 (fun l => Nat.ble (R.dd l) (L.dd l)) &&
  all11 (fun l => Nat.ble (R.da l) (L.da l)) &&
  all11 (fun l => Nat.ble (R.qL l) (L.qL l)) &&
  all11 (fun l => Nat.ble (R.qD l) (L.qD l)) &&
  Nat.ble R.qL16 L.qL16 && Nat.ble R.qD16 L.qD16 &&
  Nat.ble R.z0A L.z0A && Nat.ble R.z17A L.z17A && Nat.ble R.z18A L.z18A &&
  Nat.ble R.z0B L.z0B && Nat.ble R.z17B L.z17B && Nat.ble R.z18B L.z18B &&
  Nat.ble R.z0D L.z0D && Nat.ble R.z17D L.z17D && Nat.ble R.z18D L.z18D &&
  Nat.ble R.RA L.RA && Nat.ble R.RB L.RB && Nat.ble R.RD L.RD &&
  Nat.ble R.Lc L.Lc &&
  Nat.ble (c.K + R.M) L.M &&
  Nat.ble (c.K + R.n) L.n &&
  Nat.ble R.lb (L.lb + 8 * c.K) &&
  Nat.ble (c.K + R.H) L.H &&
  Nat.ble (R.const + 20 * c.K + 1) L.const

def checkDualCertSplit (DL DD loL hiL : Nat) (useHiL : Bool) (loD hiD : Nat) (useHiD : Bool)
    (c : DualCert) : Bool :=
  match aggHdrs c.hdrs with
  | HdrAgg.mk ok wSum q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q16 z0 z17 z18 =>
    checkWithAgg DL DD loL hiL useHiL loD hiD useHiD c
      ⟨ok, wSum, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q16, z0, z17, z18⟩

def checkDualCert (DL DD : Nat) (c : DualCert) : Bool :=
  checkDualCertSplit DL DD 0 0 false 0 0 false c

theorem checkDualCertSplit_eq (DL DD loL hiL : Nat) (useHiL : Bool) (loD hiD : Nat) (useHiD : Bool)
    (c : DualCert) :
    checkDualCertSplit DL DD loL hiL useHiL loD hiD useHiD c =
      checkWithAgg DL DD loL hiL useHiL loD hiD useHiD c (aggHdrs c.hdrs) := by
  unfold checkDualCertSplit
  cases aggHdrs c.hdrs
  rfl

private theorem add_interleave (a1 a2 b1 b2 : Nat) : (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2) := by
  rw [Nat.add_assoc, Nat.add_left_comm a2 b1 b2, ← Nat.add_assoc]

private theorem zip_step {s a b x y : Nat} (h : s = a + b) :
    s + (x + y) = (a + x) + (b + y) := by
  rw [h]; exact add_interleave a b x y

private theorem S11_add (f g : Nat → Nat) : S11 (fun l => f l + g l) = S11 f + S11 g := by
  unfold S11; dsimp only
  repeat apply zip_step
  rfl

private theorem S11_mul (c : Nat) (f : Nat → Nat) : S11 (fun l => c * f l) = c * S11 f := by
  unfold S11; simp only [Nat.mul_add]

private theorem S11_le {f g : Nat → Nat} (h : ∀ l, 1 ≤ l → l ≤ 11 → f l ≤ g l) : S11 f ≤ S11 g := by
  unfold S11
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)))
      (h 3 (by decide) (by decide))) (h 4 (by decide) (by decide)))
      (h 5 (by decide) (by decide))) (h 6 (by decide) (by decide)))
      (h 7 (by decide) (by decide))) (h 8 (by decide) (by decide)))
      (h 9 (by decide) (by decide))) (h 10 (by decide) (by decide)))
      (h 11 (by decide) (by decide))

private theorem S11_ite_eq {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 11) (w : Nat) (f : Nat → Nat) :
    S11 (fun l => (if l == k then w else 0) * f l) = w * f k := by
  unfold S11
  rcases nat_cases_1_11 hk1 hk2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem aggHdrs_sound {DL DD : Nat} {v : LPV} (h : LPCons DL DD v) :
    ∀ hdrs : List (Nat × Alt19), (aggHdrs hdrs).ok = true →
      2 * (aggHdrs hdrs).wSum * v.H ≤
        142 * (aggHdrs hdrs).wSum +
        S11 (fun l => (aggHdrs hdrs).q l * v.qL l) +
        S11 (fun l => (aggHdrs hdrs).q l * v.qD l) +
        (aggHdrs hdrs).q16 * v.qL16 + (aggHdrs hdrs).q16 * v.qD16 +
        (aggHdrs hdrs).z0 * v.z0A + (aggHdrs hdrs).z0 * v.z0B + (aggHdrs hdrs).z0 * v.z0D +
        (aggHdrs hdrs).z17 * v.z17A + (aggHdrs hdrs).z17 * v.z17B + (aggHdrs hdrs).z17 * v.z17D +
        (aggHdrs hdrs).z18 * v.z18A + (aggHdrs hdrs).z18 * v.z18B + (aggHdrs hdrs).z18 * v.z18D
  | [], _ => by simp [aggHdrs, HdrAgg.q, S11]
  | (w, a) :: rest, hok => by
    simp only [aggHdrs] at hok ⊢
    generalize hrec : aggHdrs rest = r at hok ⊢
    rcases r with ⟨rok, wSum, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q16, z0, z17, z18⟩
    simp only [Bool.and_eq_true] at hok
    have ih := aggHdrs_sound h rest (by rw [hrec]; exact hok.1)
    rw [hrec] at ih
    have ha := Nat.mul_le_mul_left w (h.hdr a.fn (Alt19.valid_bounds hok.2) (Alt19.valid_kraft hok.2))
    have hsum := Nat.add_le_add ha ih
    have hqL : S11 (fun l => HdrAgg.q ⟨rok && a.valid, w + wSum,
        w * (2 * a.a1 + 1) + q1, w * (2 * a.a2 + 1) + q2, w * (2 * a.a3 + 1) + q3,
        w * (2 * a.a4 + 1) + q4, w * (2 * a.a5 + 1) + q5, w * (2 * a.a6 + 1) + q6,
        w * (2 * a.a7 + 1) + q7, w * (2 * a.a8 + 1) + q8, w * (2 * a.a9 + 1) + q9,
        w * (2 * a.a10 + 1) + q10, w * (2 * a.a11 + 1) + q11,
        w * (2 * (a.a16 + 2) + 1) + q16, w * (2 * a.a0 + 1) + z0,
        w * (2 * (a.a17 + 3) + 1) + z17, w * (2 * (a.a18 + 7) + 1) + z18⟩ l * v.qL l) =
      w * S11 (fun l => (2 * a.fn l + 1) * v.qL l) +
      S11 (fun l => HdrAgg.q ⟨rok, wSum, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
        q16, z0, z17, z18⟩ l * v.qL l) := by
      rw [← S11_mul, ← S11_add]
      unfold S11; dsimp only [HdrAgg.q, Alt19.fn]
      simp only [Nat.add_mul, Nat.mul_assoc]
    have hqD : S11 (fun l => HdrAgg.q ⟨rok && a.valid, w + wSum,
        w * (2 * a.a1 + 1) + q1, w * (2 * a.a2 + 1) + q2, w * (2 * a.a3 + 1) + q3,
        w * (2 * a.a4 + 1) + q4, w * (2 * a.a5 + 1) + q5, w * (2 * a.a6 + 1) + q6,
        w * (2 * a.a7 + 1) + q7, w * (2 * a.a8 + 1) + q8, w * (2 * a.a9 + 1) + q9,
        w * (2 * a.a10 + 1) + q10, w * (2 * a.a11 + 1) + q11,
        w * (2 * (a.a16 + 2) + 1) + q16, w * (2 * a.a0 + 1) + z0,
        w * (2 * (a.a17 + 3) + 1) + z17, w * (2 * (a.a18 + 7) + 1) + z18⟩ l * v.qD l) =
      w * S11 (fun l => (2 * a.fn l + 1) * v.qD l) +
      S11 (fun l => HdrAgg.q ⟨rok, wSum, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
        q16, z0, z17, z18⟩ l * v.qD l) := by
      rw [← S11_mul, ← S11_add]
      unfold S11; dsimp only [HdrAgg.q, Alt19.fn]
      simp only [Nat.add_mul, Nat.mul_assoc]
    have halt : S11 (fun l => (2 * a.fn l + 1) * (v.qL l + v.qD l)) =
        S11 (fun l => (2 * a.fn l + 1) * v.qL l) + S11 (fun l => (2 * a.fn l + 1) * v.qD l) := by
      simp only [Nat.mul_add, S11_add]
    rw [hqL, hqD]
    unfold altCost at hsum
    rw [halt] at hsum
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hsum (Nat.le_of_eq ?_))
    · rw [Nat.mul_add, Nat.add_mul, show 2 * w * v.H = w * (2 * v.H) by ac_rfl]
    · dsimp only [Alt19.fn]
      generalize 2 * (a.a16 + 2) + 1 = c16
      generalize 2 * a.a0 + 1 = c0
      generalize 2 * (a.a17 + 3) + 1 = c17
      generalize 2 * (a.a18 + 7) + 1 = c18
      rw [Nat.mul_add 142 w wSum, Nat.mul_comm 142 w]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      ac_rfl

private theorem dual_sum_le {DL DD loL hiL : Nat} {useHiL : Bool} {loD hiD : Nat} {useHiD : Bool}
    {v : LPV} (h : LPCons DL DD v)
    (hL : BoundSpec (v.hA 1 + v.hB 1 + v.e 1) loL hiL useHiL)
    (hD : BoundSpec (v.hD 1) loD hiD useHiD)
    (c : DualCert) (hDL1 : 1 ≤ DL) (hDL2 : DL ≤ 11) (hDD1 : 1 ≤ DD) (hDD2 : DD ≤ 11)
    (hok : (aggHdrs c.hdrs).ok = true) :
    evalForm (lhsForm DL DD loL useHiL loD useHiD c (aggHdrs c.hdrs)) v ≤
    evalForm (rhsForm DL DD hiL useHiL hiD useHiD c (aggHdrs c.hdrs)) v := by
  have h_eobLe : S11 (fun l => c.eobLe * v.e l) ≤ c.eobLe := by
    rw [S11_mul, h.eob, Nat.mul_one]; exact Nat.le_refl _
  have h_eobGe : c.eobGe ≤ S11 (fun l => c.eobGe * v.e l) := by
    rw [S11_mul, h.eob, Nat.mul_one]; exact Nat.le_refl _
  have h_kraftL : S11 (fun l => c.kraftL * 2 ^ (11 - l) * v.hA l) +
      S11 (fun l => c.kraftL * 2 ^ (11 - l) * v.hB l) +
      S11 (fun l => c.kraftL * 2 ^ (11 - l) * v.e l) ≤ 2048 * c.kraftL := by
    have hk := Nat.mul_le_mul_left c.kraftL h.kraftL
    rw [← S11_mul] at hk
    have h1 : S11 (fun l => c.kraftL * ((v.hA l + v.hB l + v.e l) * 2 ^ (11 - l))) =
        S11 (fun l => c.kraftL * 2 ^ (11 - l) * v.hA l) +
        S11 (fun l => c.kraftL * 2 ^ (11 - l) * v.hB l) +
        S11 (fun l => c.kraftL * 2 ^ (11 - l) * v.e l) := by
      rw [← S11_add, ← S11_add]
      congr 1; funext l
      simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
    rw [h1, show c.kraftL * 2 ^ 11 = 2048 * c.kraftL by rw [Nat.mul_comm]] at hk
    exact hk
  have h_kraftD : S11 (fun l => c.kraftD * 2 ^ (11 - l) * v.hD l) ≤ 2048 * c.kraftD := by
    have hk := Nat.mul_le_mul_left c.kraftD h.kraftD
    rw [← S11_mul] at hk
    have h1 : S11 (fun l => c.kraftD * (v.hD l * 2 ^ (11 - l))) =
        S11 (fun l => c.kraftD * 2 ^ (11 - l) * v.hD l) := by
      congr 1; funext l; ac_rfl
    rw [h1, show c.kraftD * 2 ^ 11 = 2048 * c.kraftD by rw [Nat.mul_comm]] at hk
    exact hk
  have h_covL : S11 (fun l => c.covL.get l * v.qL l) ≤
      S11 (fun l => c.covL.get l * v.hA l) + S11 (fun l => c.covL.get l * v.hB l) +
      S11 (fun l => c.covL.get l * v.e l) := by
    rw [← S11_add, ← S11_add]
    exact S11_le (fun l _ _ => by
      have := Nat.mul_le_mul_left (c.covL.get l) (h.covL l)
      simp only [Nat.mul_add] at this; exact this)
  have h_covD : S11 (fun l => c.covD.get l * v.qD l) ≤ S11 (fun l => c.covD.get l * v.hD l) :=
    S11_le (fun l _ _ => Nat.mul_le_mul_left (c.covD.get l) (h.covD l))
  have h_covLnz : S11 (fun l => c.covLnz * v.qL l) + 3 * c.covLnz * v.qL16 ≤
      S11 (fun l => c.covLnz * v.hA l) + S11 (fun l => c.covLnz * v.hB l) +
      S11 (fun l => c.covLnz * v.e l) := by
    have hk := Nat.mul_le_mul_left c.covLnz h.covLnz
    simp only [Nat.mul_add, ← S11_mul] at hk
    rwa [show c.covLnz * (3 * v.qL16) = 3 * c.covLnz * v.qL16 by ac_rfl] at hk
  have h_covDnz : S11 (fun l => c.covDnz * v.qD l) + 3 * c.covDnz * v.qD16 ≤
      S11 (fun l => c.covDnz * v.hD l) := by
    have hk := Nat.mul_le_mul_left c.covDnz h.covDnz
    simp only [Nat.mul_add, ← S11_mul] at hk
    rwa [show c.covDnz * (3 * v.qD16) = 3 * c.covDnz * v.qD16 by ac_rfl] at hk
  have h_covZA : c.covZA * v.z0A + 3 * c.covZA * v.z17A + 11 * c.covZA * v.z18A +
      S11 (fun l => c.covZA * v.hA l) ≤ 256 * c.covZA := by
    have hk := Nat.mul_le_mul_left c.covZA h.covZA
    simp only [Nat.mul_add, ← S11_mul] at hk
    have h1 : c.covZA * (3 * v.z17A) = 3 * c.covZA * v.z17A := by ac_rfl
    have h2 : c.covZA * (11 * v.z18A) = 11 * c.covZA * v.z18A := by ac_rfl
    have h3 : c.covZA * 256 = 256 * c.covZA := Nat.mul_comm _ _
    rwa [h1, h2, h3] at hk
  have h_covZB : c.covZB * v.z0B + 3 * c.covZB * v.z17B + 11 * c.covZB * v.z18B +
      S11 (fun l => c.covZB * v.hB l) ≤ 29 * c.covZB := by
    have hk := Nat.mul_le_mul_left c.covZB h.covZB
    simp only [Nat.mul_add, ← S11_mul] at hk
    have h1 : c.covZB * (3 * v.z17B) = 3 * c.covZB * v.z17B := by ac_rfl
    have h2 : c.covZB * (11 * v.z18B) = 11 * c.covZB * v.z18B := by ac_rfl
    have h3 : c.covZB * 29 = 29 * c.covZB := Nat.mul_comm _ _
    rwa [h1, h2, h3] at hk
  have h_covZD : c.covZD * v.z0D + 3 * c.covZD * v.z17D + 11 * c.covZD * v.z18D +
      S11 (fun l => c.covZD * v.hD l) ≤ 30 * c.covZD := by
    have hk := Nat.mul_le_mul_left c.covZD h.covZD
    simp only [Nat.mul_add, ← S11_mul] at hk
    have h1 : c.covZD * (3 * v.z17D) = 3 * c.covZD * v.z17D := by ac_rfl
    have h2 : c.covZD * (11 * v.z18D) = 11 * c.covZD * v.z18D := by ac_rfl
    have h3 : c.covZD * 30 = 30 * c.covZD := Nat.mul_comm _ _
    rwa [h1, h2, h3] at hk
  have h_runsA : c.runsA * v.RA ≤ S11 (fun l => c.runsA * v.hA l) + c.runsA := by
    have hk := Nat.mul_le_mul_left c.runsA h.runsA
    simp only [Nat.mul_add, Nat.mul_one, ← S11_mul] at hk; exact hk
  have h_runsB : c.runsB * v.RB ≤ S11 (fun l => c.runsB * v.hB l) + c.runsB := by
    have hk := Nat.mul_le_mul_left c.runsB h.runsB
    simp only [Nat.mul_add, Nat.mul_one, ← S11_mul] at hk; exact hk
  have h_runsD : c.runsD * v.RD ≤ S11 (fun l => c.runsD * v.hD l) + c.runsD := by
    have hk := Nat.mul_le_mul_left c.runsD h.runsD
    simp only [Nat.mul_add, Nat.mul_one, ← S11_mul] at hk; exact hk
  have h_runsZB : c.runsZB * v.RB + S11 (fun l => c.runsZB * v.hB l) ≤ 29 * c.runsZB := by
    have hk := Nat.mul_le_mul_left c.runsZB h.runsZB
    simp only [Nat.mul_add, ← S11_mul] at hk
    rwa [Nat.mul_comm c.runsZB 29] at hk
  have h_runsZD : c.runsZD * v.RD + S11 (fun l => c.runsZD * v.hD l) ≤ 30 * c.runsZD := by
    have hk := Nat.mul_le_mul_left c.runsZD h.runsZD
    simp only [Nat.mul_add, ← S11_mul] at hk
    rwa [Nat.mul_comm c.runsZD 30] at hk
  have h_chunkA : c.chunkA * v.z0A + 2 * c.chunkA * v.z17A + 2 * c.chunkA * v.z18A ≤
      2 * c.chunkA * v.RA + 4 * c.chunkA := by
    have hk := Nat.mul_le_mul_left c.chunkA h.chunkA
    simp only [Nat.mul_add] at hk
    have h1 : c.chunkA * (2 * v.z17A) = 2 * c.chunkA * v.z17A := by ac_rfl
    have h2 : c.chunkA * (2 * v.z18A) = 2 * c.chunkA * v.z18A := by ac_rfl
    have h3 : c.chunkA * (2 * v.RA) = 2 * c.chunkA * v.RA := by ac_rfl
    have h4 : c.chunkA * 4 = 4 * c.chunkA := Nat.mul_comm _ _
    rwa [h1, h2, h3, h4] at hk
  have h_chunkB : c.chunkB * v.z0B + 2 * c.chunkB * v.z17B + 2 * c.chunkB * v.z18B ≤
      2 * c.chunkB * v.RB := by
    have hk := Nat.mul_le_mul_left c.chunkB h.chunkB
    simp only [Nat.mul_add] at hk
    have h1 : c.chunkB * (2 * v.z17B) = 2 * c.chunkB * v.z17B := by ac_rfl
    have h2 : c.chunkB * (2 * v.z18B) = 2 * c.chunkB * v.z18B := by ac_rfl
    have h3 : c.chunkB * (2 * v.RB) = 2 * c.chunkB * v.RB := by ac_rfl
    rwa [h1, h2, h3] at hk
  have h_chunkD : c.chunkD * v.z0D + 2 * c.chunkD * v.z17D + 2 * c.chunkD * v.z18D ≤
      2 * c.chunkD * v.RD := by
    have hk := Nat.mul_le_mul_left c.chunkD h.chunkD
    simp only [Nat.mul_add] at hk
    have h1 : c.chunkD * (2 * v.z17D) = 2 * c.chunkD * v.z17D := by ac_rfl
    have h2 : c.chunkD * (2 * v.z18D) = 2 * c.chunkD * v.z18D := by ac_rfl
    have h3 : c.chunkD * (2 * v.RD) = 2 * c.chunkD * v.RD := by ac_rfl
    rwa [h1, h2, h3] at hk
  have h_maxL : c.maxL ≤ S11 (fun l => (if l == DL then c.maxL else 0) * v.hA l) +
      S11 (fun l => (if l == DL then c.maxL else 0) * v.hB l) +
      S11 (fun l => (if l == DL then c.maxL else 0) * v.e l) := by
    rw [S11_ite_eq hDL1 hDL2, S11_ite_eq hDL1 hDL2, S11_ite_eq hDL1 hDL2]
    have hk := Nat.mul_le_mul_left c.maxL h.maxL
    simp only [Nat.mul_one, Nat.mul_add] at hk; exact hk
  have h_maxD : c.maxD ≤ S11 (fun l => (if l == DD then c.maxD else 0) * v.hD l) := by
    rw [S11_ite_eq hDD1 hDD2]
    have hk := Nat.mul_le_mul_left c.maxD h.maxD
    simpa only [Nat.mul_one] using hk
  have h_wubB : S11 (fun l => c.wubB.get l * v.wB l) ≤
      S11 (fun l => 251 * c.wubB.get l * v.hB l) :=
    S11_le (fun l _ _ => by
      have hk := Nat.mul_le_mul_left (c.wubB.get l) (h.wubB l)
      rwa [show c.wubB.get l * (251 * v.hB l) = 251 * c.wubB.get l * v.hB l by ac_rfl] at hk)
  have h_wubD : S11 (fun l => c.wubD.get l * v.wD l) ≤
      S11 (fun l => 251 * c.wubD.get l * v.hD l) :=
    S11_le (fun l _ _ => by
      have hk := Nat.mul_le_mul_left (c.wubD.get l) (h.wubD l)
      rwa [show c.wubD.get l * (251 * v.hD l) = 251 * c.wubD.get l * v.hD l by ac_rfl] at hk)
  have h_fwA : S11 (fun l => (if l ≤ DL then fibFast (DL - l + 1) * c.fwA.get l else 0) * v.hA l) ≤
      S11 (fun l => (if l ≤ DL then c.fwA.get l else 0) * v.wA l) +
      S11 (fun l => (if l ≤ DL then fibFast (DL - l + 1) * c.fwA.get l else 0) * v.da l) := by
    rw [← S11_add]
    exact S11_le (fun l _ _ => by
      by_cases hl : l ≤ DL
      · simp only [hl, ↓reduceIte, fibFast_eq]
        have hk := Nat.mul_le_mul_left (c.fwA.get l) (h.fwA l hl)
        simp only [Nat.mul_add] at hk
        have h1 : c.fwA.get l * (fib (DL - l + 1) * v.hA l) =
            fib (DL - l + 1) * c.fwA.get l * v.hA l := by ac_rfl
        have h2 : c.fwA.get l * (fib (DL - l + 1) * v.da l) =
            fib (DL - l + 1) * c.fwA.get l * v.da l := by ac_rfl
        rwa [h1, h2] at hk
      · simp [hl])
  have h_fwB : S11 (fun l => (if l ≤ DL then fibFast (DL - l + 1) * c.fwB.get l else 0) * v.hB l) ≤
      S11 (fun l => (if l ≤ DL then c.fwB.get l else 0) * v.wB l) :=
    S11_le (fun l _ _ => by
      by_cases hl : l ≤ DL
      · simp only [hl, ↓reduceIte, fibFast_eq]
        have hk := Nat.mul_le_mul_left (c.fwB.get l) (h.fwB l hl)
        rwa [show c.fwB.get l * (fib (DL - l + 1) * v.hB l) =
            fib (DL - l + 1) * c.fwB.get l * v.hB l by ac_rfl] at hk
      · simp [hl])
  have h_fwD : S11 (fun l => (if l ≤ DD then fibFast (DD - l + 1) * c.fwD.get l else 0) * v.hD l) ≤
      S11 (fun l => (if l ≤ DD then c.fwD.get l else 0) * v.wD l) +
      S11 (fun l => (if l ≤ DD then fibFast (DD - l + 1) * c.fwD.get l else 0) * v.dd l) := by
    rw [← S11_add]
    exact S11_le (fun l _ _ => by
      by_cases hl : l ≤ DD
      · simp only [hl, ↓reduceIte, fibFast_eq]
        have hk := Nat.mul_le_mul_left (c.fwD.get l) (h.fwD l hl)
        simp only [Nat.mul_add] at hk
        have h1 : c.fwD.get l * (fib (DD - l + 1) * v.hD l) =
            fib (DD - l + 1) * c.fwD.get l * v.hD l := by ac_rfl
        have h2 : c.fwD.get l * (fib (DD - l + 1) * v.dd l) =
            fib (DD - l + 1) * c.fwD.get l * v.dd l := by ac_rfl
        rwa [h1, h2] at hk
      · simp [hl])
  have h_dummies : S11 (fun l => c.dummies * v.dd l) ≤
      (if DD == 1 then 3 else 0) * c.dummies := by
    have hk := Nat.mul_le_mul_left c.dummies h.dummies
    rw [← S11_mul] at hk
    by_cases h1 : DD = 1
    · subst h1; simpa [Nat.mul_comm] using hk
    · simp only [h1, ↓reduceIte, beq_iff_eq] at hk ⊢; simpa using hk
  have h_dummiesL : S11 (fun l => c.dummiesL * v.da l) ≤
      (if DL == 1 then 3 else 0) * c.dummiesL := by
    have hk := Nat.mul_le_mul_left c.dummiesL h.dummiesL
    rw [← S11_mul] at hk
    by_cases h1 : DL = 1
    · subst h1; simpa [Nat.mul_comm] using hk
    · simp only [h1, ↓reduceIte, beq_iff_eq] at hk ⊢; simpa using hk
  have h_sumA : S11 (fun l => c.sumALe * v.wA l) ≤ c.sumALe * v.Lc := by
    rw [S11_mul, h.sumA]; exact Nat.le_refl _
  have h_sumB : S11 (fun l => c.sumBLe * v.wB l) ≤ c.sumBLe * v.M := by
    rw [S11_mul, h.sumB]; exact Nat.le_refl _
  have h_sumD : S11 (fun l => c.sumDLe * v.wD l) ≤ c.sumDLe * v.M := by
    rw [S11_mul, h.sumD]; exact Nat.le_refl _
  have h_nsum : c.nsumLe * v.Lc + c.nsumLe * v.M ≤ c.nsumLe * v.n := by
    rw [← Nat.mul_add, h.nsum]; exact Nat.le_refl _
  have h_fibdepL : fibFast (DL + 2) * c.fibdepL ≤ c.fibdepL * v.n + 3 * c.fibdepL := by
    rw [fibFast_eq]
    have hk := Nat.mul_le_mul_left c.fibdepL h.fibdepL
    rw [Nat.mul_add, Nat.mul_comm c.fibdepL (fib (DL + 2)), Nat.mul_comm c.fibdepL 3] at hk
    exact hk
  have h_fibdepD : fibFast (DD + 2) * c.fibdepD ≤ c.fibdepD * v.M + 2 * c.fibdepD := by
    rw [fibFast_eq]
    have hk := Nat.mul_le_mul_left c.fibdepD h.fibdepD
    rw [Nat.mul_add, Nat.mul_comm c.fibdepD (fib (DD + 2)), Nat.mul_comm c.fibdepD 2] at hk
    exact hk
  have h_nlb : c.nlb * v.n + c.nlb ≤ c.nlb * v.lb := by
    have hk := Nat.mul_le_mul_left c.nlb h.nlb
    simpa only [Nat.mul_add, Nat.mul_one] using hk
  have h_lb128 : 128 * c.lb128 ≤ c.lb128 * v.lb := by
    have hk := Nat.mul_le_mul_left c.lb128 h.lb128
    rwa [Nat.mul_comm c.lb128 128] at hk
  have h_lb252 : c.lb252 * v.lb ≤ 251 * c.lb252 := by
    have hk := Nat.mul_le_mul_left c.lb252 h.lb252
    rwa [Nat.mul_comm c.lb252 251] at hk
  have h_hopt : c.hopt * v.H + c.hopt +
      S11 (fun l => l * c.hopt * v.wA l) + S11 (fun l => l * c.hopt * v.wB l) +
      S11 (fun l => l * c.hopt * v.wD l) + S11 (fun l => l * c.hopt * v.e l) ≤
      S11 (fun l => 9 * c.hopt * v.wA l) + S11 (fun l => 8 * c.hopt * v.wB l) +
      S11 (fun l => 5 * c.hopt * v.wD l) + S11 (fun l => 7 * c.hopt * v.e l) := by
    have hk := Nat.mul_le_mul_left c.hopt h.hopt
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← S11_mul, ← S11_mul] at hk
    have hL1 : S11 (fun l => c.hopt * (l * (v.wA l + v.wB l + v.wD l + v.e l))) =
        S11 (fun l => l * c.hopt * v.wA l) + S11 (fun l => l * c.hopt * v.wB l) +
        S11 (fun l => l * c.hopt * v.wD l) + S11 (fun l => l * c.hopt * v.e l) := by
      rw [← S11_add, ← S11_add, ← S11_add]
      congr 1; funext l; simp only [Nat.mul_add]; ac_rfl
    have hR1 : S11 (fun l => c.hopt * (9 * v.wA l + 8 * v.wB l + 5 * v.wD l + 7 * v.e l)) =
        S11 (fun l => 9 * c.hopt * v.wA l) + S11 (fun l => 8 * c.hopt * v.wB l) +
        S11 (fun l => 5 * c.hopt * v.wD l) + S11 (fun l => 7 * c.hopt * v.e l) := by
      rw [← S11_add, ← S11_add, ← S11_add]
      congr 1; funext l; simp only [Nat.mul_add]
      have a1 : c.hopt * (9 * v.wA l) = 9 * c.hopt * v.wA l := by ac_rfl
      have a2 : c.hopt * (8 * v.wB l) = 8 * c.hopt * v.wB l := by ac_rfl
      have a3 : c.hopt * (5 * v.wD l) = 5 * c.hopt * v.wD l := by ac_rfl
      have a4 : c.hopt * (7 * v.e l) = 7 * c.hopt * v.e l := by ac_rfl
      rw [a1, a2, a3, a4]
    rw [hL1, hR1] at hk
    simpa only [Nat.add_assoc] using hk
  have h_hdr := aggHdrs_sound h c.hdrs hok
  have h_k1LGe : loL * c.k1LGe ≤
      S11 (fun l => (if l == 1 then c.k1LGe else 0) * v.hA l) +
      S11 (fun l => (if l == 1 then c.k1LGe else 0) * v.hB l) +
      S11 (fun l => (if l == 1 then c.k1LGe else 0) * v.e l) := by
    rw [S11_ite_eq (by decide) (by decide), S11_ite_eq (by decide) (by decide),
      S11_ite_eq (by decide) (by decide)]
    have hk := Nat.mul_le_mul_left c.k1LGe hL.ge_bound
    rw [Nat.mul_comm c.k1LGe loL, Nat.mul_add, Nat.mul_add] at hk; exact hk
  have h_k1DGe : loD * c.k1DGe ≤ S11 (fun l => (if l == 1 then c.k1DGe else 0) * v.hD l) := by
    rw [S11_ite_eq (by decide) (by decide)]
    have hk := Nat.mul_le_mul_left c.k1DGe hD.ge_bound
    rwa [Nat.mul_comm c.k1DGe loD] at hk
  have h_k1LLe : S11 (fun l => (if l == 1 then condW useHiL c.k1LLe else 0) * v.hA l) +
      S11 (fun l => (if l == 1 then condW useHiL c.k1LLe else 0) * v.hB l) +
      S11 (fun l => (if l == 1 then condW useHiL c.k1LLe else 0) * v.e l) ≤
      condW useHiL (hiL * c.k1LLe) := by
    rw [S11_ite_eq (by decide) (by decide), S11_ite_eq (by decide) (by decide),
      S11_ite_eq (by decide) (by decide)]
    cases useHiL
    · simp [condW]
    · simp only [condW, ↓reduceIte]
      have hk := Nat.mul_le_mul_left c.k1LLe (hL.le_bound rfl)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm c.k1LLe hiL] at hk; exact hk
  have h_k1DLe : S11 (fun l => (if l == 1 then condW useHiD c.k1DLe else 0) * v.hD l) ≤
      condW useHiD (hiD * c.k1DLe) := by
    rw [S11_ite_eq (by decide) (by decide)]
    cases useHiD
    · simp [condW]
    · simp only [condW, ↓reduceIte]
      have hk := Nat.mul_le_mul_left c.k1DLe (hD.le_bound rfl)
      rwa [Nat.mul_comm c.k1DLe hiD] at hk
  have h_grp1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_eobLe h_eobGe)
    (Nat.add_le_add h_kraftL h_kraftD))
    (Nat.add_le_add (Nat.add_le_add h_covL h_covD) (Nat.add_le_add h_covLnz h_covDnz))
  have h_grp2 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_covZA h_covZB)
    (Nat.add_le_add h_covZD h_runsA))
    (Nat.add_le_add (Nat.add_le_add h_runsB h_runsD) (Nat.add_le_add h_runsZB h_runsZD))
  have h_grp3 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_chunkA h_chunkB)
    (Nat.add_le_add h_chunkD h_maxL))
    (Nat.add_le_add (Nat.add_le_add h_maxD h_wubB) (Nat.add_le_add h_wubD h_fwA))
  have h_grp4 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_fwB h_fwD)
    (Nat.add_le_add h_dummies h_dummiesL))
    (Nat.add_le_add (Nat.add_le_add h_sumA h_sumB) (Nat.add_le_add h_sumD h_nsum))
  have h_grp5 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_fibdepL h_fibdepD)
    (Nat.add_le_add h_nlb h_lb128))
    (Nat.add_le_add (Nat.add_le_add h_lb252 h_hopt) h_hdr)
  have h_grp6 := Nat.add_le_add (Nat.add_le_add h_k1LGe h_k1DGe) (Nat.add_le_add h_k1LLe h_k1DLe)
  have h_all := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h_grp1 h_grp2) h_grp3)
    (Nat.add_le_add (Nat.add_le_add h_grp4 h_grp5) h_grp6)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h_all (Nat.le_of_eq ?_))
  · unfold evalForm lhsForm
    simp only [Nat.add_mul, S11_add]
    ac_rfl
  · unfold evalForm rhsForm
    simp only [Nat.add_mul, S11_add, Nat.zero_mul, Nat.add_zero]
    ac_rfl

/-- Reflected LP dual verifier (with optional length-1 split bounds). -/
theorem verify_lp_cert_split {DL DD loL hiL : Nat} {useHiL : Bool} {loD hiD : Nat} {useHiD : Bool}
    {v : LPV} (h : LPCons DL DD v)
    (hL : BoundSpec (v.hA 1 + v.hB 1 + v.e 1) loL hiL useHiL)
    (hD : BoundSpec (v.hD 1) loD hiD useHiD)
    (c : DualCert)
    (hchk : checkDualCertSplit DL DD loL hiL useHiL loD hiD useHiD c = true) : LPGoal v := by
  rw [checkDualCertSplit_eq] at hchk
  unfold checkWithAgg at hchk
  dsimp only at hchk
  let g := aggHdrs c.hdrs
  let L := lhsForm DL DD loL useHiL loD useHiD c g
  let R := rhsForm DL DD hiL useHiL hiD useHiD c g
  change (((((((((((((((((((((((((((((((((((
      g.ok && Nat.ble 1 DL) && Nat.ble DL 11) && Nat.ble 1 DD) && Nat.ble DD 11) &&
      all11 (fun l => Nat.ble (DL + 1) l || Nat.ble (R.hA l) (L.hA l))) &&
      all11 (fun l => Nat.ble (DL + 1) l || Nat.ble (R.hB l) (L.hB l))) &&
      all11 (fun l => Nat.ble (DD + 1) l || Nat.ble (R.hD l) (L.hD l))) &&
      all11 (fun l => depECond DL l || Nat.ble (R.e l) (L.e l))) &&
      all11 (fun l => Nat.ble (R.wA l) (L.wA l))) &&
      all11 (fun l => Nat.ble (R.wB l) (L.wB l))) &&
      all11 (fun l => Nat.ble (R.wD l) (L.wD l))) &&
      all11 (fun l => Nat.ble (R.dd l) (L.dd l))) &&
      all11 (fun l => Nat.ble (R.da l) (L.da l))) &&
      all11 (fun l => Nat.ble (R.qL l) (L.qL l))) &&
      all11 (fun l => Nat.ble (R.qD l) (L.qD l))) &&
      Nat.ble R.qL16 L.qL16) && Nat.ble R.qD16 L.qD16) &&
      Nat.ble R.z0A L.z0A) && Nat.ble R.z17A L.z17A) && Nat.ble R.z18A L.z18A) &&
      Nat.ble R.z0B L.z0B) && Nat.ble R.z17B L.z17B) && Nat.ble R.z18B L.z18B) &&
      Nat.ble R.z0D L.z0D) && Nat.ble R.z17D L.z17D) && Nat.ble R.z18D L.z18D) &&
      Nat.ble R.RA L.RA) && Nat.ble R.RB L.RB) && Nat.ble R.RD L.RD) &&
      Nat.ble R.Lc L.Lc) &&
      Nat.ble (c.K + R.M) L.M) &&
      Nat.ble (c.K + R.n) L.n) &&
      Nat.ble R.lb (L.lb + 8 * c.K)) &&
      Nat.ble (c.K + R.H) L.H) &&
      Nat.ble (R.const + 20 * c.K + 1) L.const) = true at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hok, hDL1⟩, hDL2⟩, hDD1⟩, hDD2⟩,
      hhA⟩, hhB⟩, hhD⟩, hhe⟩, hwA⟩, hwB⟩, hwD⟩, hdd⟩, hda⟩, hqL⟩, hqD⟩,
      hqL16⟩, hqD16⟩, hz0A⟩, hz17A⟩, hz18A⟩, hz0B⟩, hz17B⟩, hz18B⟩, hz0D⟩, hz17D⟩, hz18D⟩,
      hRA⟩, hRB⟩, hRD⟩, hLc⟩, hM⟩, hn⟩, hlb⟩, hH⟩, hconst⟩
  have hDL1' : 1 ≤ DL := Nat.ble_eq.mp hDL1
  have hDL2' : DL ≤ 11 := Nat.ble_eq.mp hDL2
  have hDD1' : 1 ≤ DD := Nat.ble_eq.mp hDD1
  have hDD2' : DD ≤ 11 := Nat.ble_eq.mp hDD2
  have hsum : evalForm L v ≤ evalForm R v :=
    dual_sum_le h hL hD c hDL1' hDL2' hDD1' hDD2' hok
  have dhA : S11 (fun l => R.hA l * v.hA l) ≤ S11 (fun l => L.hA l * v.hA l) :=
    S11_le (fun l h1 h2 => by
      have := all11_spec hhA l h1 h2
      simp only [Bool.or_eq_true, Nat.ble_eq] at this
      rcases this with hlt | hle
      · rw [h.depA l (by omega)]; simp
      · exact Nat.mul_le_mul_right _ hle)
  have dhB : S11 (fun l => R.hB l * v.hB l) ≤ S11 (fun l => L.hB l * v.hB l) :=
    S11_le (fun l h1 h2 => by
      have := all11_spec hhB l h1 h2
      simp only [Bool.or_eq_true, Nat.ble_eq] at this
      rcases this with hlt | hle
      · rw [h.depB l (by omega)]; simp
      · exact Nat.mul_le_mul_right _ hle)
  have dhD : S11 (fun l => R.hD l * v.hD l) ≤ S11 (fun l => L.hD l * v.hD l) :=
    S11_le (fun l h1 h2 => by
      have := all11_spec hhD l h1 h2
      simp only [Bool.or_eq_true, Nat.ble_eq] at this
      rcases this with hlt | hle
      · rw [h.depD l (by omega)]; simp
      · exact Nat.mul_le_mul_right _ hle)
  have dhe : S11 (fun l => R.e l * v.e l) ≤ S11 (fun l => L.e l * v.e l) :=
    S11_le (fun l h1 h2 => by
      have := all11_spec hhe l h1 h2
      simp only [Bool.or_eq_true] at this
      rcases this with hc | hle
      · rw [h.depE l (depECond_spec hc)]; simp
      · exact Nat.mul_le_mul_right _ (Nat.ble_eq.mp hle))
  have dwA : S11 (fun l => R.wA l * v.wA l) ≤ S11 (fun l => L.wA l * v.wA l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hwA l h1 h2)))
  have dwB : S11 (fun l => R.wB l * v.wB l) ≤ S11 (fun l => L.wB l * v.wB l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hwB l h1 h2)))
  have dwD : S11 (fun l => R.wD l * v.wD l) ≤ S11 (fun l => L.wD l * v.wD l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hwD l h1 h2)))
  have ddd : S11 (fun l => R.dd l * v.dd l) ≤ S11 (fun l => L.dd l * v.dd l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hdd l h1 h2)))
  have dda : S11 (fun l => R.da l * v.da l) ≤ S11 (fun l => L.da l * v.da l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hda l h1 h2)))
  have dqL : S11 (fun l => R.qL l * v.qL l) ≤ S11 (fun l => L.qL l * v.qL l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hqL l h1 h2)))
  have dqD : S11 (fun l => R.qD l * v.qD l) ≤ S11 (fun l => L.qD l * v.qD l) :=
    S11_le (fun l h1 h2 => Nat.mul_le_mul_right _ (Nat.ble_eq.mp (all11_spec hqD l h1 h2)))
  have dqL16 : R.qL16 * v.qL16 ≤ L.qL16 * v.qL16 := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hqL16)
  have dqD16 : R.qD16 * v.qD16 ≤ L.qD16 * v.qD16 := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hqD16)
  have dz0A : R.z0A * v.z0A ≤ L.z0A * v.z0A := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz0A)
  have dz17A : R.z17A * v.z17A ≤ L.z17A * v.z17A := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz17A)
  have dz18A : R.z18A * v.z18A ≤ L.z18A * v.z18A := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz18A)
  have dz0B : R.z0B * v.z0B ≤ L.z0B * v.z0B := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz0B)
  have dz17B : R.z17B * v.z17B ≤ L.z17B * v.z17B := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz17B)
  have dz18B : R.z18B * v.z18B ≤ L.z18B * v.z18B := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz18B)
  have dz0D : R.z0D * v.z0D ≤ L.z0D * v.z0D := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz0D)
  have dz17D : R.z17D * v.z17D ≤ L.z17D * v.z17D := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz17D)
  have dz18D : R.z18D * v.z18D ≤ L.z18D * v.z18D := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hz18D)
  have dRA : R.RA * v.RA ≤ L.RA * v.RA := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hRA)
  have dRB : R.RB * v.RB ≤ L.RB * v.RB := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hRB)
  have dRD : R.RD * v.RD ≤ L.RD * v.RD := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hRD)
  have dLc : R.Lc * v.Lc ≤ L.Lc * v.Lc := Nat.mul_le_mul_right _ (Nat.ble_eq.mp hLc)
  have dM : c.K * v.M + R.M * v.M ≤ L.M * v.M := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.ble_eq.mp hM)
  have dn : c.K * v.n + R.n * v.n ≤ L.n * v.n := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.ble_eq.mp hn)
  have dlb : R.lb * v.lb ≤ L.lb * v.lb + 8 * c.K * v.lb := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.ble_eq.mp hlb)
  have dH : c.K * v.H + R.H * v.H ≤ L.H * v.H := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.ble_eq.mp hH)
  have dconst : R.const + 20 * c.K < L.const := by
    have := Nat.ble_eq.mp hconst; omega
  have dpre := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add dhA dhB) dhD) dhe) dwA) dwB) dwD) ddd) dda) dqL) dqD)
    dqL16) dqD16) dz0A) dz17A) dz18A) dz0B) dz17B) dz18B) dz0D) dz17D) dz18D)
    dRA) dRB) dRD) dLc
  have hdom : c.K * v.H + c.K * v.n + c.K * v.M + 20 * c.K + evalForm R v <
      evalForm L v + 8 * c.K * v.lb := by
    unfold evalForm
    clear dhA dhB dhD dhe dwA dwB dwD ddd dda dqL dqD dqL16 dqD16 dz0A dz17A dz18A
      dz0B dz17B dz18B dz0D dz17D dz18D dRA dRB dRD dLc
    omega
  have hlt : (v.H + v.n + v.M + 20) * c.K < (8 * v.lb) * c.K := by
    have e1 : (v.H + v.n + v.M + 20) * c.K = c.K * v.H + c.K * v.n + c.K * v.M + 20 * c.K := by
      simp only [Nat.add_mul]; ac_rfl
    have e2 : (8 * v.lb) * c.K = 8 * c.K * v.lb := by ac_rfl
    rw [e1, e2]; omega
  have := Nat.lt_of_mul_lt_mul_right hlt
  unfold LPGoal; omega

/-- Reflected LP dual verifier (standard case, no length-1 split). -/
theorem verify_lp_cert {DL DD : Nat} {v : LPV} (h : LPCons DL DD v) (c : DualCert)
    (hchk : checkDualCert DL DD c = true) : LPGoal v :=
  verify_lp_cert_split h .none .none c hchk

end Zlib.Proof.HdrSmall
