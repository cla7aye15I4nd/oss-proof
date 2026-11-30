import Zlib.Proof.Gzread.Rd.Loop.Loop39

/-! # `gz_read` loop, `COPY` arm: `GzrdLoadPostObl` (the `gz_load` post gives `GzrdAfterArm`)
(`Zlib.Proof.GzreadRdLoop40`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_load_post {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    GzrdLoadPostObl strict prog gEnv m0 os0 := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E gw1 got lenC boffC m1 os1 mR r hHR hmut hrR hle hpos hgz hB
    rv m' os' hpo
  obtain ⟨⟨gwL, bpL, lnL, hpL, hbL, hoL, rL, hv', gwL', hargsL, hhp, hrv, _, hread, hhvle, hrdL, hpresL, _, _, _, _,
    _, heofL, hbdL, hbudL, hfldL, hstrmL, hsomeL, PS⟩, PE, -⟩ := hpo.1
  obtain ⟨gwC, gw3, bpC, lnC, hbC, hoC, hargsC, hstC, P, -, -, -, -⟩ := hpo.2
  have eC := hargsC
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at eC
  obtain ⟨eC1, rfl, eC3, rfl, rfl⟩ := eC
  have eL := hargsL
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at eL
  obtain ⟨eL1, rfl, eL3, rfl⟩ := eL
  cases eC3
  cases eL3
  simp only [Val.ptr.injEq] at hhp
  obtain ⟨rfl, rfl⟩ := hhp
  have eu := GzStateInvBase.gzr_witness_unique hHR.1.2.1 hstC.2.1 (hgz.trans eC1) hHR.1.2.2.1
  subst eu
  have hgz1 : gw1.gzBid = gw.gzBid := hgz
  have hg3 : gw3.gzBid = gw.gzBid := P.1.2.2.1.trans hgz1
  have hgL : gwL.gzBid = gw.gzBid := eL1.symm
  have hgL' : gwL'.gzBid = gw.gzBid := PS.2.2.1.trans hgL
  obtain ⟨S, F1, b1, b2, hrel, hsum, hlenp, hoff, hrd, hpres, hwr, hd, hslot, hskip⟩ := hHR
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have hh0 : readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 := hB.1.1
  have hT0 := gzrd_tight_of_have0 S hrel hh0
  obtain ⟨x, hx⟩ := gzrd_pos_exists S.2.1
  obtain ⟨hPE1, hPE2, -⟩ := PE gw.gzBid (.ptr bb boffC) r bid 0 rfl
  obtain ⟨sblk, hsb, hsr, hsk, hsal, hsin⟩ := hslot
  have hbidgz : bid ≠ gw.gzBid := by
    obtain ⟨blk, h1, h2, _⟩ := S.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    rw [← hgz1]; exact (gzrd_ne_of_stack h1 hsb hsk (by rw [h2]; decide)).symm
  have hpos3 : readIntField? prog.tags m' (.ptr gw3.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" := by
    rw [hg3, hgz1]; unfold readIntField?; rw [hPE1 "pos" (by simp)]
  have hhave3 : readNatField? prog.tags m' (.ptr gw3.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" := by
    rw [hg3, hgz1]; unfold readNatField?; rw [hPE2 hbidgz]
  have hskip3 : readIntField? prog.tags m' (.ptr gw3.gzBid 0) "gz_state" "skip" = some 0 := by
    rw [hg3, ← hgL']; unfold readIntField?; rw [hfldL "skip" (by simp), hgL, ← hgz1]; exact hskip
  have hT3 : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m' gw3 := fun hi =>
    GzStateInvBase.tighten (hT0 hi) P.1.2.2.2.2.1 hpos3 hhave3
  obtain ⟨b', o', blk, hp, hbb, hrw, hin⟩ := hwr
  cases hp
  have hbS : (mR.blocks bb).isSome = true := by rw [hbb]; rfl
  have hbbne : bb ≠ bid := fun h => hd (Or.inr (Or.inr (Or.inr h)))
  have hPL := hpresL bb boffC rfl
  have hk_r : hv'.toNat ≤ r.toNat := hhvle
  have hr_len : r.toNat ≤ lenC.toNat := Nat.le_trans hle (Nat.min_le_left _ _)
  have hxr := hpos x (by rw [← hgz1]; exact hx)
  have FT := gzrd_frozenStep_mono (Y := fun b => b = bb ∨ b = bid) (fun b hb => by
      rcases hb with hb | ⟨_, hb⟩ | ⟨_, hb⟩
      · exact hb
      · exact Or.inr hb
      · simp only [PtrBlock, Option.some.injEq] at hb; exact Or.inl hb.symm)
    (gzrd_frozenStep_trans hown2 F1 P)
  obtain ⟨mr, mb, heffP, _⟩ := P.2
  have hd3 : ¬ (bb ∈ gw3.ownedList ∨ bb = os'.errnoBlk ∨ os'.strerrorBlk = some bb ∨ bb = bid) := by
    rintro (h | h | h | h)
    · by_cases h1 : bb ∈ gw1.ownedList
      · exact hd (Or.inl h1)
      · have := P.1.2.2.2.2.2.2.2.1 bb h h1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbS; cases hbS
    · exact hd (Or.inr (Or.inl (h.trans P.1.2.1)))
    · rcases P.1.2.2.2.2.2.2.2.2.2.1 bb h with h1 | h1
      · exact hd (Or.inr (Or.inr (Or.inl h1)))
      · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hbS; cases hbS
    · exact hbbne h
  obtain ⟨eblk, heb, _, _, _, hek⟩ := S.1.2.2.errnoValid
  have herr : bid ≠ os1.errnoBlk := fun he => by
    subst he; rw [hsb] at heb; cases heb; rw [hsk] at hek; cases hek
  have hstr : os1.strerrorBlk ≠ some bid := fun hb => by
    obtain ⟨_, _, _, blk2, h1, h2, _⟩ := S.2.2.2.2.1 bid hb
    rw [hsb] at h1; cases h1; rw [hsk] at h2; cases h2
  have hnown : bid ∉ gw1.ownedList := fun hm => by
    obtain ⟨blk2, h1, h2, _⟩ := S.2.1.owned_heap bid hm
    rw [hsb] at h1; cases h1; rw [hsk] at h2; cases h2
  obtain ⟨size, how, eof, a, _, hhow', _, ha, _, _, _, h1⟩ := gzrd_readFields S.2.1 S.2.2.1
  rw [hB.2.1] at hhow'; cases hhow'
  have ha0 : a = 0 := h1 rfl
  subst ha0
  have hr32 : @BitVec.toNat IntKind.u32.bits r = @BitVec.toNat 32 r := rfl
  have hv32 : @BitVec.toNat IntKind.u32.bits hv' = @BitVec.toNat 32 hv' := rfl
  have hk32 : @BitVec.toNat 32 hv' ≤ @BitVec.toNat 32 r := hhvle
  have hoffC : boff.toInt ≤ boffC.toInt := by rw [hoff]; omega
  refine ⟨rL, gw3, hv', hrv, gzrd_stepPre_of_post P.1, FT, fun rb h => ?_, fun h => hsomeL (b2 h), hT3,
    ⟨x, 0, hpos3.trans hx, hhave3.trans hh0, by omega, by omega, fun _ => by omega⟩, hsum,
    Nat.le_trans hk_r hr_len, hoff, gzrd_readable_concat hPL hoff hrd hrdL hbS,
    hpres.trans (gzrd_preserves_shrink hPL hoffC (by rw [hoff]; omega)), ?_, hd3,
    gzrd_slotOK_of_osEff heffP ⟨sblk, hsb, hsr, hsk, hsal, hsin⟩ (fun hf => hnown hf.1) herr hstr, hread,
    hskip3, hg3, fun _ => ⟨hbudL, fun he => ?_⟩⟩
  · obtain ⟨rb', h1, hle1⟩ := b1 rb h
    obtain ⟨rb'', h2, hle2⟩ := hbudL rb' h1
    exact ⟨rb'', h2, Nat.le_trans hle2 hle1⟩
  · obtain ⟨blk', hb', hsz, _, hperm, _⟩ := hPL.1 blk hbb
    refine ⟨bb, boffC, blk', rfl, hb', hperm.trans hrw, ?_⟩
    unfold Mem.inBounds at hin ⊢; rw [hsz]; exact hin
  · by_cases hk0 : hv'.toNat = 0
    · have hr0 : rL.toInt = 0 := by rw [he]; rfl
      obtain ⟨⟨eof', heof', hne'⟩, _⟩ := heofL hr0 hk0
      right; right
      have hz : gzrdReadPhase prog.tags m' gw.gzBid = 0 := by
        refine gzrdReadPhase_zero (Or.inr ⟨?_, ?_⟩)
        · rw [← hgL', heof']; exact fun hc => hne' (Option.some.inj hc)
        · have havR := ha
          rw [← hgL']; unfold readNatField? at havR ⊢; rw [hstrmL "avail_in" (by simp), hgL, ← hgz1]; exact havR
      rw [hz]
      rw [← gzrdReadPhase_congr (hmut.2.1 gw.gzBid (Ne.symm hbidgz)), ← hgz1]; exact gzrdReadPhase_pos hB.1
    · exact Or.inl hk0

end Zlib.Proof.GzreadRd
