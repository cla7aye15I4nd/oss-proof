import Zlib.Proof.Deflate.Main.Boundary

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

/-- The emit-tuple chain at the `block_done` state (`t2 = (0, 0, c, 0, 0)`): never above the entry tuple. -/
theorem dm_done_le (t2 tm t3 : Nat × Nat × Nat × Nat × Nat) (aO aOm : Nat)
    (h2 : t2.1 = 0 ∧ t2.2.1 = 0 ∧ t2.2.2.1 = tm.2.2.1 ∧ t2.2.2.2.1 = 0 ∧ t2.2.2.2.2 = 0)
    (hm : tm.2.2.2.1 = 0 ∧ tm.2.2.2.2 = 0) (h35 : t3.2.2.2.2 = 0)
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hOm : aOm ≤ aO) : Tuple5Le t2 t3 ∧ dmLex3Le t2 t3 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t2
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  simp only at h2 hm h35
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := hm
  subst h35
  have hT : b1 < c1 ∨ (b1 = c1 ∧ (b2 < c2 ∨ (b2 = c2 ∧ (a3 < c3 ∨ (a3 = c3 ∧ 0 ≤ c4))))) := by
    simp only [Tuple5Lt, dmLex3Le] at hlex hpg
    rcases Nat.lt_or_ge aOm aO with hl | hl
    · have := hpg hl; omega
    · have := hlex (by omega); omega
  by_cases hq : c1 = 0 ∧ c2 = 0 ∧ c3 = a3 ∧ c4 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    exact ⟨Or.inl rfl, by simp [dmLex3Le]⟩
  · refine ⟨Or.inr ?_, ?_⟩ <;> simp only [Tuple5Lt, dmLex3Le] <;> omega

/-- The strict decrease at the `block_done` state when all output space was used. -/
theorem dm_done_lt (t2 tm t3 : Nat × Nat × Nat × Nat × Nat) (aO aOm aO1 : Nat)
    (h2 : t2.1 = 0 ∧ t2.2.1 = 0 ∧ t2.2.2.1 = tm.2.2.1 ∧ t2.2.2.2.1 = 0 ∧ t2.2.2.2.2 = 0)
    (hm : tm.2.2.2.1 = 0 ∧ tm.2.2.2.2 = 0) (h35 : t3.2.2.2.2 = 0)
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hblk : aO1 < aOm → aO1 = 0 → aOm ≥ 8 → Tuple5Lt t2 tm)
    (hOm : aOm ≤ aO) (h0 : aO1 = 0) (h8 : aO ≥ 8) : Tuple5Lt t2 t3 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t2
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  simp only [Tuple5Lt, dmLex3Le] at *
  rcases Nat.lt_or_ge aOm aO with hl | hl
  · have := hpg hl; omega
  · have := hlex (by omega); have := hblk (by omega) h0 (by omega); omega

/-- The `block_done` return: either the first three components dropped, or nothing but `pending` was written
(no block output, and the leading `flush_pending` sent the entry `pending`). -/
theorem dm_done_ret_split (t2 tm t3 : Nat × Nat × Nat × Nat × Nat) (aO aOm aO1 : Nat)
    (h2 : t2.1 = 0 ∧ t2.2.1 = 0 ∧ t2.2.2.1 = tm.2.2.1 ∧ t2.2.2.2.1 = 0 ∧ t2.2.2.2.2 = 0)
    (hm : tm.2.2.2.1 = 0 ∧ tm.2.2.2.2 = 0) (h35 : t3.2.2.2.2 = 0)
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hblk : aO1 < aOm → Tuple5Lt t2 tm)
    (hacc : aO ≤ aOm + t3.2.2.2.1 ∨
      Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, 0, 0) (t3.1, t3.2.1, t3.2.2.1, 0, 0))
    (hO1 : aO1 ≤ aOm) (hOm : aOm ≤ aO) :
    (t2.1 < t3.1 ∨ (t2.1 = t3.1 ∧ (t2.2.1 < t3.2.1 ∨ (t2.2.1 = t3.2.1 ∧ t2.2.2.1 < t3.2.2.1)))) ∨
    (t2.1 = t3.1 ∧ t2.2.1 = t3.2.1 ∧ t2.2.2.1 = t3.2.2.1 ∧ aO1 = aOm ∧ aO ≤ aOm + t3.2.2.2.1) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t2
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  simp only [Tuple5Lt, dmLex3Le] at *
  rcases Nat.lt_or_ge aO1 aOm with hb | hb
  · have := hblk hb
    rcases Nat.lt_or_ge aOm aO with hl | hl
    · have := hpg hl; omega
    · have := hlex (by omega); omega
  · rcases Nat.lt_or_ge aOm aO with hl | hl
    · have := hpg hl; omega
    · have := hlex (by omega); omega

theorem dm_done_ret_fin (t2 t3 : Nat × Nat × Nat × Nat × Nat) (q pend aO1 aOm aO : Nat)
    (hs : (t2.1 < t3.1 ∨ (t2.1 = t3.1 ∧ (t2.2.1 < t3.2.1 ∨ (t2.2.1 = t3.2.1 ∧ t2.2.2.1 < t3.2.2.1)))) ∨
      (t2.1 = t3.1 ∧ t2.2.1 = t3.2.1 ∧ t2.2.2.1 = t3.2.2.1 ∧ aO1 = aOm ∧ aO ≤ aOm + t3.2.2.2.1))
    (hq : q = pend - aO1) (hp6 : pend ≤ 6) (hq1 : aO1 ≤ pend) (h8 : 8 ≤ aO) :
    Tuple5Lt (t2.1, t2.2.1, t2.2.2.1, q, 1) t3 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t2
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  simp only [Tuple5Lt] at *
  omega

theorem dm_done_ret_gl (t2 t3 : Nat × Nat × Nat × Nat × Nat) (q pend aO1 aOm aO : Nat) (lf f : Int)
    (hs : (t2.1 < t3.1 ∨ (t2.1 = t3.1 ∧ (t2.2.1 < t3.2.1 ∨ (t2.2.1 = t3.2.1 ∧ t2.2.2.1 < t3.2.2.1)))) ∨
      (t2.1 = t3.1 ∧ t2.2.1 = t3.2.1 ∧ t2.2.2.1 = t3.2.2.1 ∧ aO1 = aOm ∧ aO ≤ aOm + t3.2.2.2.1))
    (hq : q = pend - aO1) (hp6 : pend ≤ 6) (hq1 : aO1 ≤ pend)
    (h8 : t2.1 = t3.1 ∧ t2.2.1 = t3.2.1 ∧ t2.2.2.1 = t3.2.2.1 → lf = -1 ∨ lf = f → 8 ≤ aO) :
    Tuple5Lt (t2.1, t2.2.1, t2.2.2.1, q + 0, 1)
      (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1 + (if lf = f ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0) := by
  rcases hs with hs | ⟨e1, e2, e3, e4, hacc⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := t2
    obtain ⟨c1, c2, c3, c4, c5⟩ := t3
    simp only [Tuple5Lt] at *
    omega
  · have hh := dm_done_ret_meas t2.1 t2.2.1 t2.2.2.1 t3.1 t3.2.1 t3.2.2.1 t3.2.2.2.1 pend aOm aO lf f
      (Or.inr ⟨e1, Or.inr ⟨e2, Nat.le_of_eq e3⟩⟩) (by omega) (by omega) hacc (h8 ⟨e1, e2, e3⟩)
    rw [hq, e4]; simpa using hh

end Zlib.Proof.DeflateMain
