import Zlib.Proof.Gzread.Dc.Exit1

/-! # `gz_decomp` (4): the exit state after `inflate` (any return value) (`Zlib.Proof.GzreadDcExit2`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_exitSt_inflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {aout : Nat} {r : BitVec 32} {m' : Mem} {os' : OSState}
    {a aout' : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hS : GzdState prog gEnv m0 os0 m os gw had ob ooff m1 os1 gw1 aout)
    (hav : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a)
    (hL : GzrInflatePostL prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
      (.int .i32 r) m' os')
    (hao' : readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some aout') :
    os' = os1 ∧ ∃ gw', GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m' os1 gw' aout' ∧
      readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "how" = some 2 := by
  obtain ⟨S1, F1, hao, hao0, hle, hno, hrd, hwr, hpor, hdj, hsz, hhow, hhave, hpos, hskip, hout, hin, hb1, hb2,
    hhead⟩ := hS
  have hg1 : gw1.gzBid = gw.gzBid := F1.1.2.2.1
  obtain ⟨sz, hsz0, hsz8⟩ := hE.2.1
  have hsz1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by
    rw [hg1, hsz]; exact hsz0
  have hhave1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 := by rw [hg1]; exact hhave
  have hno1 : readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "next_out" =
      some (gzdOutPtr ob ooff (had - aout)) := by rw [hg1]; exact hno
  rw [← hg1] at hL
  obtain ⟨hos, iw, iw', ⟨hstr, hstid, hwin⟩, hisi', hGS, hGF, hpre'⟩ :=
    gzd_stepPre_after_inflate h S1 hsz1 (by omega) hhave1 hno1 hdj hL
  obtain ⟨_, _, iwq', _, hisiq, FQ⟩ := gzd_stepPost_after_inflate h S1 hsz1 (by omega) hhave1 hno1 hdj hL
  have eq' : iwq' = iw' := InflateStateInv.gzr_witness_unique hisiq hisi'
  rw [eq'] at FQ
  rw [hg1] at hGS hGF
  obtain ⟨⟨⟨hpost, _⟩, _⟩, _⟩ := hL
  obtain ⟨_, _, sP, fl, r', hargs, hret, hcase⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, _⟩ := hargs
  subst hsP
  rcases hcase with ⟨hnull, _⟩ | ⟨sb, soff, iwA, iwB, nI, nI', nO, nO', aI, aI', aO, aO', hsp, hisiA, hisiB, _, _,
    _, _, _, _, _, hai, hno0, hao0', _, hai', hno', hao'', hle_in, hle_out, _, _, hout_eq, hout_lt, hprog, _, _, _,
    _, hfp, _, _⟩
  · cases hnull
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  rw [hg1] at hai hno0 hao0' hai' hao''
  rw [hav] at hai; cases hai
  rw [hao] at hao0'; cases hao0'
  rw [hao'] at hao''; cases hao''
  rw [hno] at hno0; cases hno0
  cases hret
  have eB : iwB = iw' := InflateStateInv.gzr_witness_unique hisiB hisi'
  subst eB
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  obtain ⟨_, _, oblk, hope, hoblk, _, hoin⟩ := hE.2.2.2.2.2.2.2.1
  simp only [Val.ptr.injEq] at hope
  obtain ⟨rfl, rfl⟩ := hope
  simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hoin
  have hent : 0 ≤ ooff.toInt ∧ ooff.toInt + had < 2 ^ 63 := by
    have := oblk.sizeLt; unfold ptrDiffLimit at this; omega
  -- the output block is not owned by the new witness
  obtain ⟨_, _, blk1, hp1, hblk1, _⟩ := id hwr
  simp only [gzdOutPtr, Val.ptr.injEq] at hp1
  obtain ⟨rfl, _⟩ := hp1
  have hob_iw' : ob ∉ iwB.ownedList := by
    intro hm
    simp only [InflateWitness.ownedList, List.mem_cons, Option.mem_toList] at hm
    rcases hm with hm | hm
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        rw [hstr]; simp [GzWitness.streamOwnedList, InflateWitness.ownedList, hm, hstid])))))))
    · rcases hwin with hw | ⟨_, wb, hw1, hwn, _⟩
      · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [hstr]; simp [GzWitness.streamOwnedList, InflateWitness.ownedList, ← hw, hm])))))))
      · rw [hw1] at hm; cases hm; rw [Option.isNone_iff_eq_none] at hwn; rw [hwn] at hblk1; cases hblk1
  have hgzne : ob ≠ gw1.gzBid := fun e => hdj (Or.inl e)
  -- output facts
  have OUT : readField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (gzdOutPtr ob ooff (had - aout')) ∧
      (had - aout' = 0 ∨ Readable m' (.ptr ob ooff) (had - aout')) ∧ PreservesOutsideRange m m' ob ooff had := by
    by_cases hlt : aout' < aout
    · obtain ⟨ob2, ooff2, hq1, hq2, hrd', hpor', hwr'⟩ := hout_lt hlt
      simp only [gzdOutPtr, Val.ptr.injEq] at hq1
      obtain ⟨rfl, rfl⟩ := hq1
      have hq2' : nO' = .ptr ob (Int64.ofInt ((Int64.ofInt (ooff.toInt + ((had - aout : Nat) : Int))).toInt +
          ((aout - aout' : Nat) : Int))) := by
        rw [hq2, show ((aout : Int) - (aout' : Int)) = ((aout - aout' : Nat) : Int) by omega]
      obtain ⟨eN, r2, w2, p2⟩ := gzd_out_progress hent hle hlt hrd hpor hq2' hrd' hpor' hwr'
      rw [hg1] at hno'
      exact ⟨by rw [hno', eN], r2, p2⟩
    · have heq : aout' = aout := by omega
      subst heq
      have hkb : m'.blocks ob = m1.blocks ob := hfp.1 ob (by rw [hblk1]; rfl) (by
        rintro (e | e | ⟨e, _⟩ | e)
        · exact hgzne e
        · exact hob_iw' e
        · omega
        · exact absurd e (gzd_ifhead_none (gzd_iw_head S1.2.1 S1.2.2.1 hsz1 (by omega) hisiA) ob))
      rw [hg1] at hno'
      refine ⟨by rw [hno', hout_eq rfl], ?_, gzd_por_congr hkb hpor⟩
      rcases hrd with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (gzd_readable_congr hkb h0)
  obtain ⟨O1, O2, O4⟩ := OUT
  have mem1 : "size" ≠ "strm" := by decide
  refine ⟨hos, { gw1 with stream? := some (.inl iwB) }, ⟨hpre', ?_, hao', by omega, O1, O2, O4, ?_,
    (gzd_readNat_congr (hGS "size" mem1)).trans hsz,
    (gzd_readNat_congr (hGF "have")).trans hhave, (gzd_readInt_congr (hGF "pos")).trans hpos,
    (gzd_readInt_congr (hGS "skip" (by decide))).trans hskip, hout, hin, hb1, hb2⟩,
    (gzd_readInt_congr (hGS "how" (by decide))).trans hhow⟩
  · exact gzd_stepPost_mono (fun b hb => by
      rcases hb with hb | hb
      · exact hb
      · simpa [PtrBlock, gzdOutPtr] using hb) (gzd_stepPost_trans hown F1 FQ)
  · rintro (e | e | e | e | e | e | e)
    · exact hdj (Or.inl e)
    · exact hdj (Or.inr (Or.inl e))
    · exact hdj (Or.inr (Or.inr (Or.inl e)))
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
    · exact hob_iw' e

end Zlib.Proof.GzreadDc
