import Zlib.Proof.Gzread.DecompLoop

/-! # `gz_decomp`: the loop measure (standalone arithmetic) (`Zlib.Proof.GzreadDecompMeas`)

One iteration of `do { … gz_avail … inflate(strm, Z_NO_FLUSH) … } while (strm->avail_out && ret != Z_STREAM_END)`
either returns, or leaves the loop, or (`ret == Z_OK`) makes progress: by the progress clause of
`InflatePost` (`r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut`, with `availIn' ≤ availIn` and
`availOut' ≤ availOut`), after a `gz_avail` that either kept `avail_in` and the read budget or strictly
decreased the read budget. The measure is lexicographic in (read budget, `avail_out`, `avail_in`). -/

namespace Zlib.Proof.Gzread

def gzrDecompMeas (rb aout ain : Nat) : Nat := rb * 2 ^ 66 + aout * 2 ^ 33 + ain

/-- `inflate` returned `Z_OK` with progress, budget unchanged. -/
theorem gzr_decompMeas_inflate {rb aout ain aout' ain' : Nat} (hi : ain' ≤ ain) (ho : aout' ≤ aout)
    (hp : ain' < ain ∨ aout' < aout) :
    gzrDecompMeas rb aout' ain' < gzrDecompMeas rb aout ain := by
  unfold gzrDecompMeas; omega

/-- `gz_avail` read input: the budget strictly decreased (`avail_out` unchanged, `avail_in` bounded). -/
theorem gzr_decompMeas_read {rb rb' aout ain ain' : Nat} (hrb : rb' < rb)
    (hain' : ain' < 2 ^ 33) : gzrDecompMeas rb' aout ain' < gzrDecompMeas rb aout ain := by
  unfold gzrDecompMeas
  have : rb' * 2 ^ 66 + 2 ^ 66 ≤ rb * 2 ^ 66 := by
    have := Nat.mul_le_mul_right (2 ^ 66) (Nat.succ_le_of_lt hrb); rw [Nat.succ_mul] at this; omega
  omega

/-- `gz_avail` read nothing: budget and `avail_in` unchanged. -/
theorem gzr_decompMeas_keep {rb aout ain : Nat} : gzrDecompMeas rb aout ain ≤ gzrDecompMeas rb aout ain :=
  Nat.le_refl _

/-- Composition over one iteration: `gz_avail` (read or keep) then `inflate` with progress. -/
theorem gzr_decompMeas_iter {rb rb1 aout ain ain1 aout2 ain2 : Nat}
    (hav : rb1 < rb ∨ (rb1 = rb ∧ ain1 = ain)) (hain1 : ain1 < 2 ^ 33)
    (hi : ain2 ≤ ain1) (ho : aout2 ≤ aout) (hp : ain2 < ain1 ∨ aout2 < aout) :
    gzrDecompMeas rb1 aout2 ain2 < gzrDecompMeas rb aout ain := by
  have h1 := gzr_decompMeas_inflate (rb := rb1) hi ho hp
  rcases hav with h | ⟨rfl, rfl⟩
  · exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt (gzr_decompMeas_read h hain1))
  · exact h1

end Zlib.Proof.Gzread
