import Zlib.Proof.DeflateMainBoundary

/-!
# `deflate()` — `block_done` measure arithmetic (`Zlib.Proof.DeflateMainDoneMeas`)

Component-level lemmas for the `block_done` exits. Tuples are `(c1, c2, c3, pend-part, lf-part)` as in
`deflateFlushMeasure` / `deflateFlushMeasureL`; `k ≤ 7` is what `_tr_align` (`pend' ≤ pend + 4`) or the empty
stored block (`(bv + 10) / 8 + 4` with `bv < 8`) adds to the zero `pending` the block function leaves, `aOm` is
`avail_out` at the dispatch entry (unchanged by the `block_done` block function when it writes no output).

* `dm_done_ret_meas`: the `avail_out == 0` return decreases `deflateFlushMeasureL` given the output accounting
  `aO3 ≤ aOm + p3` of the leading `flush_pending` and `8 ≤ aO3` when `lf ∈ {-1, flush}`.
* `dm_done_ret_cex`: without `8 ≤ aO3` for `lf = flush` the decrease fails (`pending = 2`, `avail_out = 3`
  after `deflatePrime(strm, 16, ·)` following a completed `Z_SYNC_FLUSH`, then `deflate(strm, Z_SYNC_FLUSH)`).
* `dm_done_fall_meas`: the fall-through (`avail_out ≠ 0`, so `pending = 0` and `last_flush = flush`).
-/

namespace Zlib.Proof.DeflateMain

open Zlib.Proof

theorem dm_done_ret_meas (a1 a2 a3 b1 b2 b3 p3 k aOm aO3 : Nat) (lf f : Int)
    (hlex : a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ a3 ≤ b3))))
    (hk : k ≤ 7) (hkO : aOm ≤ k) (hacc : aO3 ≤ aOm + p3) (h8 : lf = -1 ∨ lf = f → 8 ≤ aO3) :
    Tuple5Lt (a1, a2, a3, k - aOm, 1)
      (b1, b2, b3, p3 + (if lf = f ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0) := by
  simp only [Tuple5Lt]
  by_cases e1 : lf = -1
  · have := h8 (Or.inl e1); simp only [e1, or_true, ↓reduceIte]; omega
  · by_cases e2 : lf = f
    · have := h8 (Or.inr e2); simp only [e2, true_or, ↓reduceIte]; simp only [← e2, e1, ↓reduceIte]; omega
    · simp only [e1, e2, or_self, ↓reduceIte]; omega

/-- The decrease is false without `8 ≤ aO3` at `lf = flush`: `p3 = 2`, `aO3 = 3`, so `aOm = 1`; the empty
stored block adds `k = 5`; the final `flush_pending` moves 1 byte; `pending = 4 > 2`. -/
theorem dm_done_ret_cex (r : Nat) :
    ¬ Tuple5Lt (0, 0, r, 5 - 1, 1) (0, 0, r, 2 + (if (2 : Int) = 2 ∨ (2 : Int) = -1 then 0 else 8),
      if (2 : Int) = -1 then 1 else 0) := by
  simp [Tuple5Lt]

theorem dm_done_fall_meas (a1 a2 a3 b1 b2 b3 p3 : Nat) (lf f : Int)
    (hlex : a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ a3 ≤ b3))))
    (hidle : lf = f → p3 = 0 → a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ a3 < b3)))) :
    Tuple5Lt (a1, a2, a3, 0, 0)
      (b1, b2, b3, p3 + (if lf = f ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0) := by
  simp only [Tuple5Lt]
  by_cases e1 : lf = -1
  · simp only [e1, or_true, ↓reduceIte]; omega
  · by_cases e2 : lf = f
    · simp only [e2, true_or, ↓reduceIte]; simp only [← e2, e1, ↓reduceIte]
      by_cases hp : p3 = 0
      · have := hidle e2 hp; omega
      · omega
    · simp only [e1, e2, or_self, ↓reduceIte]; omega

end Zlib.Proof.DeflateMain
