import Zlib.Proof.Gzread.Rd.Loop.Loop38

/-! # `gz_read` loop, `COPY` arm: helper facts (slot after an effect, shrinking a preserved range, joining two
readable ranges) (`Zlib.Proof.GzreadRdLoop39`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_slotOK_of_osEff {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {bid : BlockId} (heff : OSLocalEffect m m' os os' mr mb a f) (hs : GzrdSlotOK m bid) (hnf : ¬ f bid)
    (hne : bid ≠ os.errnoBlk) (hstr : os.strerrorBlk ≠ some bid) : GzrdSlotOK m' bid := by
  obtain ⟨blk, hb, hrw, hk, hal, hin⟩ := hs
  by_cases ht : TouchesBlock mr bid ∨ mb bid
  · obtain ⟨blk', h1, ⟨hsz, hal', hp, hkd, hba⟩, _⟩ :=
      heff.2.2.2.2.2.1 bid blk hb hne ht hnf (fun h => absurd h hstr)
    refine ⟨blk', h1, hp.trans hrw, hkd.trans hk, ?_, ?_⟩
    · unfold Mem.isAligned at hal ⊢; rw [hba]; exact hal
    · unfold Mem.inBounds at hin ⊢; rw [hsz]; exact hin
  · have heq := heff.2.2.2.2.1 bid (by rw [hb]; rfl) (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) hnf hne
      (fun h => absurd h hstr)
    exact ⟨blk, heq.trans hb, hrw, hk, hal, hin⟩

theorem gzrd_preserves_shrink {m m' : Mem} {b : BlockId} {off off2 : Int64} {len len2 : Nat}
    (h : PreservesOutsideRange m m' b off2 len2) (h1 : off.toInt ≤ off2.toInt)
    (h2 : off2.toInt + len2 ≤ off.toInt + len) : PreservesOutsideRange m m' b off len := by
  refine ⟨h.1, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hbytes⟩ := h.2 blk hb
  exact ⟨blk', hb', fun i hi => hbytes i (by omega)⟩

theorem gzrd_readable_concat {m m' : Mem} {bb : BlockId} {boff boffC : Int64} {got k r : Nat}
    (hP : PreservesOutsideRange m m' bb boffC r) (hoff : boffC.toInt = boff.toInt + got)
    (hR1 : got = 0 ∨ Readable m (.ptr bb boff) got) (hR2 : k = 0 ∨ Readable m' (.ptr bb boffC) k)
    (hbS : (m.blocks bb).isSome = true) :
    got + k = 0 ∨ Readable m' (.ptr bb boff) (got + k) := by
  obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hbS
  obtain ⟨blk', hb', hbytes⟩ := hP.2 blk hb
  obtain ⟨blk'', hb'', hsz, _, _, _, _⟩ := hP.1 blk hb
  rw [hb'] at hb''; cases hb''
  rcases Nat.eq_zero_or_pos got with hg | hg
  · subst hg
    have he : boffC = boff := Int64.toInt_inj.mp (by omega)
    subst he
    rcases hR2 with h0 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by simpa using h2)
  rcases hR1 with h0 | ⟨b1, o1, blk1, hp1, hb1, hin1, hc1⟩
  · omega
  cases hp1
  rw [hb] at hb1; cases hb1
  have hin1' : 0 ≤ boff.toInt ∧ boff.toInt.toNat + got ≤ blk.size := by
    simpa [Mem.inBounds] using hin1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine Or.inr ⟨bb, boff, blk', rfl, hb', ?_, fun i hi => ?_⟩
    · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq]; rw [hsz]; omega
    · obtain ⟨u, hu⟩ := hc1 i (by omega)
      exact ⟨u, by rw [hbytes _ (Or.inl (by omega))]; exact hu⟩
  rcases hR2 with h0 | ⟨b2, o2, blk2, hp2, hb2, hin2, hc2⟩
  · omega
  cases hp2
  rw [hb'] at hb2; cases hb2
  have hin2' : 0 ≤ boffC.toInt ∧ boffC.toInt.toNat + k ≤ blk'.size := by
    simpa [Mem.inBounds] using hin2
  refine Or.inr ⟨bb, boff, blk', rfl, hb', ?_, fun i hi => ?_⟩
  · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq]; omega
  · by_cases hlt : i < got
    · obtain ⟨u, hu⟩ := hc1 i hlt
      exact ⟨u, by rw [hbytes _ (Or.inl (by omega))]; exact hu⟩
    · obtain ⟨u, hu⟩ := hc2 (i - got) (by omega)
      exact ⟨u, by rw [show boff.toInt.toNat + i = boffC.toInt.toNat + (i - got) by omega]; exact hu⟩

end Zlib.Proof.GzreadRd
