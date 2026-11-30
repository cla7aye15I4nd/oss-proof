import Zlib.Proof.Math.BlNearOpt

/-!
# The bit-length tree gap: finite check over depth profiles (`Zlib.Proof.Math.BlNearOpt2`)

For at most 15 used symbols with Huffman depths in `[1, 11]` (Kraft-complete), the lengths after
`gen_bitlen`'s clamp to 7 and overflow repair exceed the Huffman depths, position by position, by
`δ p ≥ 0` with `2 · Σ_p δ p / fib (d p + 1) ≤ 1`. Since `w p · fib (d p + 1) ≤ W`
(`huffLen_fib`), this gives `2 · (repaired cost) ≤ 2 · (Huffman cost) + W`.

`checkList ds` decides the inequality for one sorted depth list; `explore` enumerates all sorted
Kraft-complete depth lists of length `≤ 15` with entries in `[1, 11]`; `explore_ok` is the
kernel evaluation (`decide`).
-/

namespace Zlib.Proof.Math.BlNearOpt

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.RepairCost

/-- `lcm (fib 2, …, fib 12)`. -/
def PP : Nat := 1090449360

/-- `PP / fib (d + 1)`. -/
def kq (d : Nat) : Nat := PP / fib (d + 1)

/-- Clamped length counts of a depth list. -/
def clampCnt (ds : List Nat) (b : Nat) : Nat := (ds.filter (fun x => min x 7 = b)).length

/-- Kraft excess (scale `2 ^ 7`) of the clamped counts. -/
def excessL (ds : List Nat) : Nat :=
  clampCnt ds 1 * 64 + clampCnt ds 2 * 32 + clampCnt ds 3 * 16 + clampCnt ds 4 * 8 +
    clampCnt ds 5 * 4 + clampCnt ds 6 * 2 + clampCnt ds 7 - 128

/-- Counts after the repair loop. -/
def finalCnt (ds : List Nat) : Nat → Nat := repairIter 7 (excessL ds) (clampCnt ds)

/-- Level of sorted position `p` for counts `c` (levels `1 … 7`). -/
def lvlAt (c : Nat → Nat) (p : Nat) : Nat :=
  if p < cum c 1 then 1 else if p < cum c 2 then 2 else if p < cum c 3 then 3 else
  if p < cum c 4 then 4 else if p < cum c 5 then 5 else if p < cum c 6 then 6 else 7

/-- Weighted positive excess of the repaired lengths over the depths, from position `p` on. -/
def excessSum (c : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | p, d :: ds => (if d < lvlAt c p then (lvlAt c p - d) * kq d else 0) + excessSum c (p + 1) ds

def checkList (k : Nat) (ds : List Nat) : Bool := Nat.ble (k * excessSum (finalCnt ds) 0 ds) PP

/-- Enumeration of sorted Kraft-complete depth lists (accumulator reversed). -/
def explore (k : Nat) : Nat → List Nat → Nat → Nat → Bool
  | 0, acc, _, rem => if rem = 0 then checkList k acc.reverse else true
  | f + 1, acc, last, rem =>
    if rem = 0 then checkList k acc.reverse
    else if (f + 1) * 2 ^ (11 - last) < rem then true
    else (List.range' last (12 - last)).all fun e =>
      if 2 ^ (11 - e) ≤ rem then explore k f (e :: acc) e (rem - 2 ^ (11 - e)) else true

set_option maxRecDepth 100000 in
theorem explore_ok : explore 2 15 [] 1 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem explore_ok1 : explore 1 16 [] 1 2048 = true := by decide +kernel

/-! ## Soundness of the enumeration -/

/-- Kraft sum of a depth list at scale `2 ^ 11`. -/
def kraftSum (l : List Nat) : Nat := (l.map fun e => 2 ^ (11 - e)).sum

theorem kraftSum_cons (e : Nat) (l : List Nat) : kraftSum (e :: l) = 2 ^ (11 - e) + kraftSum l := by
  simp [kraftSum]

theorem kraftSum_le_len {last : Nat} : ∀ l : List Nat, (∀ e ∈ l, last ≤ e) →
    kraftSum l ≤ l.length * 2 ^ (11 - last)
  | [], _ => by simp [kraftSum]
  | e :: l, h => by
    rw [kraftSum_cons, List.length_cons, Nat.succ_mul]
    have h1 := kraftSum_le_len l (fun x hx => h x (List.mem_cons_of_mem e hx))
    have h2 : 2 ^ (11 - e) ≤ 2 ^ (11 - last) :=
      Nat.pow_le_pow_right (by decide) (by have := h e (List.mem_cons_self ..); omega)
    omega

theorem explore_sound (k : Nat) : ∀ (rest : List Nat) (fuel : Nat) (acc : List Nat) (last rem : Nat),
    explore k fuel acc last rem = true → rest.Pairwise (· ≤ ·) →
    (∀ e ∈ rest, last ≤ e ∧ e ≤ 11) → kraftSum rest = rem → rest.length ≤ fuel →
    checkList k (acc.reverse ++ rest) = true
  | [], fuel, acc, last, rem, hex, _, _, hk, _ => by
    simp only [kraftSum, List.map_nil, List.sum_nil] at hk
    subst hk
    rw [List.append_nil]
    cases fuel with
    | zero => simpa [explore] using hex
    | succ f => simpa [explore] using hex
  | e :: rest, fuel, acc, last, rem, hex, hsort, hrng, hk, hlen => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    rw [kraftSum_cons] at hk
    have hpos : 1 ≤ 2 ^ (11 - e) := Nat.one_le_two_pow
    have hrem0 : rem ≠ 0 := by omega
    have hle := kraftSum_le_len (last := last) (e :: rest) (fun x hx => (hrng x hx).1)
    rw [kraftSum_cons, List.length_cons] at hle
    have hnp : ¬ ((f + 1) * 2 ^ (11 - last) < rem) := by
      simp at hlen
      have := Nat.mul_le_mul_right (2 ^ (11 - last)) (show rest.length + 1 ≤ f + 1 by omega)
      omega
    simp only [explore, hrem0, ↓reduceIte, hnp, List.all_eq_true] at hex
    have he := hrng e (List.mem_cons_self ..)
    have hmem : e ∈ List.range' last (12 - last) := by
      rw [List.mem_range'_1]; omega
    have h1 := hex e hmem
    rw [ite_eq_left (by omega)] at h1
    rw [List.pairwise_cons] at hsort
    have ih := explore_sound k rest f (e :: acc) e (rem - 2 ^ (11 - e)) h1 hsort.2
      (fun x hx => ⟨hsort.1 x hx, (hrng x (List.mem_cons_of_mem e hx)).2⟩) (by omega)
      (by simp at hlen; omega)
    simpa using ih

end Zlib.Proof.Math.BlNearOpt
