import Zlib.Proof.Gzread.Dc.InflStep2

/-! # `gz_decomp` (2): the output block after `inflate` (`Zlib.Proof.GzreadDcOut`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_readable_join {m : Mem} {b : BlockId} {o o1 : Int64} {k d : Nat}
    (ho : 0 ≤ o.toInt) (ho1 : o1.toInt = o.toInt + k)
    (h1 : k = 0 ∨ Readable m (.ptr b o) k) (h2 : Readable m (.ptr b o1) d) : Readable m (.ptr b o) (k + d) := by
  obtain ⟨b2, off2, blk, hp2, hb2, hin2, hby2⟩ := h2
  cases hp2
  simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hin2
  refine ⟨b, o, blk, rfl, hb2, ?_, fun i hi => ?_⟩
  · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq]; omega
  · by_cases hik : i < k
    · rcases h1 with h0 | ⟨b1, off1, blk1, hp1, hb1, _, hby1⟩
      · omega
      · cases hp1; rw [hb2] at hb1; cases hb1; exact hby1 i hik
    · obtain ⟨u, hu⟩ := hby2 (i - k) (by omega)
      refine ⟨u, ?_⟩
      have : o1.toInt.toNat + (i - k) = o.toInt.toNat + i := by omega
      rw [← this]; exact hu

/-- Output facts after `inflate` made output progress `aout' < aout`. -/
theorem gzd_out_progress {m m1 m' : Mem} {ob : BlockId} {ooff : Int64} {had aout aout' : Nat}
    (hent : 0 ≤ ooff.toInt ∧ ooff.toInt + had < 2 ^ 63) (hle : aout ≤ had) (hlt : aout' < aout)
    (hrd : had - aout = 0 ∨ Readable m1 (.ptr ob ooff) (had - aout))
    (hpor : PreservesOutsideRange m m1 ob ooff had)
    {nO' : Val}
    (hnO' : nO' = .ptr ob (Int64.ofInt ((Int64.ofInt (ooff.toInt + ((had - aout : Nat) : Int))).toInt +
      ((aout - aout' : Nat) : Int))))
    (hrd' : Readable m' (gzdOutPtr ob ooff (had - aout)) (aout - aout'))
    (hpor' : PreservesOutsideRange m1 m' ob (Int64.ofInt (ooff.toInt + ((had - aout : Nat) : Int))) aout)
    (hwr' : aout' = 0 ∨ Writable m' nO' aout') :
    nO' = gzdOutPtr ob ooff (had - aout') ∧ (had - aout' = 0 ∨ Readable m' (.ptr ob ooff) (had - aout')) ∧
      (aout' = 0 ∨ Writable m' (gzdOutPtr ob ooff (had - aout')) aout') ∧
      PreservesOutsideRange m m' ob ooff had := by
  have e1 : (Int64.ofInt (ooff.toInt + ((had - aout : Nat) : Int))).toInt = ooff.toInt + ((had - aout : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have eN : nO' = gzdOutPtr ob ooff (had - aout') := by
    rw [hnO', e1]; simp only [gzdOutPtr]; congr 2; omega
  refine ⟨eN, Or.inr ?_, by rw [← eN]; exact hwr', ?_⟩
  · have hk : had - aout' = (had - aout) + (aout - aout') := by omega
    rw [hk]
    refine gzd_readable_join hent.1 e1 ?_ hrd'
    rcases hrd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (hpor'.readable_outside h0 (Or.inl (by rw [e1]; omega)))
  · exact hpor.trans (hpor'.mono (by rw [e1]; omega) (by rw [e1]; omega))

end Zlib.Proof.GzreadDc
