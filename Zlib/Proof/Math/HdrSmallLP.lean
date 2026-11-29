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

end Zlib.Proof.HdrSmall
