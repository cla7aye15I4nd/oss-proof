import Zlib.Proof.Gzread.Look.Spec

/-! # `gz_fetch` loop measure (`Zlib.Proof.GzreadFetchMeas`)

Termination mode only (`os.readBudget = some rb`); the safe-mode loop needs just its invariant.
At the head of an iteration with read budget `rb`, `strm->avail_in = a` and `how`:
* `phase = 0` for `GZIP` with the inflate state at `HEAD`-ready (`mode = 16180`, `bits = 0`), and for `COPY`,
* `phase = 1` for `LOOK`,
* `phase = 2` for `GZIP` otherwise.
`COPY` (after one more iteration), the default case and a `LOOK` that keeps `how = LOOK` return. Per back edge:
* `GZIP` → `LOOK` (`gz_decomp` returned 0 with nothing produced): `rb' < rb`, or `rb' = rb ∧ a' ≤ a` and
  `a' < a` when the phase was 0 (`GzDecompPost`);
* `LOOK` → `GZIP` (`gz_look` returned 0 with `how' = 2`): `rb' < rb ∨ (rb' = rb ∧ a' ≤ a)`, and the new state
  has phase 0 (`GzLookPost`);
* `LOOK` → `COPY`: `rb' ≤ rb` and `a' = 0` (invariant clause `how = 1 → avail_in = 0`).
`gzFetchMeas rb a phase = rb * 2^34 + a * 4 + phase` decreases strictly in all cases (`a < 2^32`, `phase ≤ 2`). -/

namespace Zlib.Proof

def gzFetchMeas (rb a phase : Nat) : Nat := rb * 2 ^ 34 + a * 4 + phase

theorem gzFetchMeas_lt_rb {rb a p rb' a' p' : Nat} (hrb : rb' < rb) (ha : a' < 2 ^ 32) (hp : p' < 4) :
    gzFetchMeas rb' a' p' < gzFetchMeas rb a p := by
  unfold gzFetchMeas
  have : rb' * 2 ^ 34 + 2 ^ 34 ≤ rb * 2 ^ 34 := by
    have := Nat.mul_le_mul_right (2 ^ 34) (Nat.succ_le_of_lt hrb); rw [Nat.succ_mul] at this; exact this
  omega

theorem gzFetchMeas_lt_a {rb a p a' p' : Nat} (ha : a' < a) (hp : p' < 4) :
    gzFetchMeas rb a' p' < gzFetchMeas rb a p := by
  unfold gzFetchMeas; omega

theorem gzFetchMeas_lt_phase {rb a p a' p' : Nat} (ha : a' ≤ a) (hp : p' < p) :
    gzFetchMeas rb a' p' < gzFetchMeas rb a p := by
  unfold gzFetchMeas; omega

/-- `GZIP` (phase 0 or 2) → `LOOK` (phase 1). -/
theorem gzFetchMeas_gzip_look {rb a p rb' a' : Nat} (hp : p = 0 ∨ p = 2) (ha' : a' < 2 ^ 32)
    (h : rb' < rb ∨ (rb' = rb ∧ a' ≤ a ∧ (p = 0 → a' < a))) :
    gzFetchMeas rb' a' 1 < gzFetchMeas rb a p := by
  rcases h with h | ⟨rfl, h1, h2⟩
  · exact gzFetchMeas_lt_rb h ha' (by decide)
  · rcases hp with rfl | rfl
    · exact gzFetchMeas_lt_a (h2 rfl) (by decide)
    · exact gzFetchMeas_lt_phase h1 (by decide)

/-- `LOOK` (phase 1) → `GZIP` with the inflate state reset (phase 0). -/
theorem gzFetchMeas_look_gzip {rb a rb' a' : Nat} (ha' : a' < 2 ^ 32) (h : rb' < rb ∨ (rb' = rb ∧ a' ≤ a)) :
    gzFetchMeas rb' a' 0 < gzFetchMeas rb a 1 := by
  rcases h with h | ⟨rfl, h1⟩
  · exact gzFetchMeas_lt_rb h ha' (by decide)
  · exact gzFetchMeas_lt_phase h1 (by decide)

/-- `LOOK` (phase 1) → `COPY` (phase 0, `avail_in = 0`). -/
theorem gzFetchMeas_look_copy {rb a rb' : Nat} (h : rb' ≤ rb) : gzFetchMeas rb' 0 0 < gzFetchMeas rb a 1 := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact gzFetchMeas_lt_rb h (by decide) (by decide)
  · unfold gzFetchMeas; omega

end Zlib.Proof
