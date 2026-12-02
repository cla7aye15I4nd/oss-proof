import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Slow.Body

/-!
# `deflate_slow`: the prologue `if (lookahead < MIN_LOOKAHEAD) { fill_window(s); … }`
(`Zlib.Proof.DeflateBlocksSlowS1`)

Proves `SlowS1VCS` from `slowLoopInvS` (lazy state allowed), following `fastS1VC_holdsS`, with
`DeflateSlowPre2` copies of the fill/exit helpers (no `match_available = 0` clause). The head bound
after `fill_window` is the M11 clause, carried as the named premise `FillWindowM11` on the
`fill_window` spec; `SlowLazyExtra` after the call comes from `slowLazyExtra_of_inv`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem slowBlockPost_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : dbA1_LevelPosPreO prog gEnv m0 os0 m os args)
    (hst : DeflateBlockStep prog gEnv m0 os0 m os args m1)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m1 os args rv m2 os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hpo, dbM3_hx⟩ := hpo
  refine ⟨?_, dbM3_hx.1, dbP1x_Y_step hst hpo dbM3_hx.2⟩
  rcases hst with ⟨_, flush, sb, soff, dw, nI, nI1, nO, nO1, aI, aI1, aO, aO1, hargs, hinv0, hinv1, haccS,
    hmsgS, s_ni, s_ai, s_no, s_ao, s_ni1, s_ai1, s_no1, s_ao1, haIS, haOS, hniS_eq, hniS_lt, hnoS_eq, hnoS_lt,
    hprogS, hfldS, hpresS, hsppS, heffS⟩
  subst hargs
  rcases hp with ⟨⟨hlibp, sPp, flp, strmPp, sbp, soffp, dwp, nIp, nOp, aIp, aOp, hargsp, hspp_, hstrmp, _, _,
      _, hinvp, _, _, _, _, _, _, _, hfreshp, _, hsberrp, r_nip, r_aip, r_nop, r_aop, _, hwrp, hdisjOp, hin_orp⟩, _⟩
  subst hspp_ hstrmp
  have ep : dwp.stBid = dw.stBid := by
    have := (List.cons.inj hargsp).1; injection this with e; exact e.symm
  have hdwp : dwp = dw := deflateWitness_eq_of_inv hinvp hinv0 ep
  subst dwp
  have hstrm0 := hinv0.1.2.2.2.2.2.2.2.1
  have es := hinvp.1.2.2.2.2.2.2.2.1.symm.trans hstrm0
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbp soffp
  have e1 : nIp = nI := Option.some.inj (r_nip.symm.trans s_ni)
  have e2 : aIp = aI := Option.some.inj (r_aip.symm.trans s_ai)
  have e3 : nOp = nO := Option.some.inj (r_nop.symm.trans s_no)
  have e4 : aOp = aO := Option.some.inj (r_aop.symm.trans s_ao)
  subst nIp aIp nOp aOp
  rcases hpo with ⟨⟨hos, hlib2, sP', fl', stP', sb', soff', dw', nI1', nI2, nO1', nO2, aI1', aI2, aO1', aO2,
      look2, mav2, pend2, r, hargs2, hsp2, hst2, hret, hr, hinv1', hinv2, hacc2, hmsg2, r_ni1, r_ai1, r_no1,
      r_ao1, r_ni2, r_ai2, r_no2, r_ao2, r_lk2, r_mav2, r_pd2, haI2, haO2, hni2_eq, hni2_lt, hno2_eq, hno2_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds2, hpres2, hfp2, hspp2, _, hslk2⟩, fz⟩
  subst hsp2 hst2
  subst os'
  have hA : dw.stBid = dw'.stBid ∧ flush = fl' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs2
    exact hargs2
  obtain ⟨hA1, hA2⟩ := hA
  subst fl'
  have hdw' : dw = dw' := deflateWitness_eq_of_inv hinv1 hinv1' hA1
  subst dw'
  have es' := hinv1.1.2.2.2.2.2.2.2.1.symm.trans hinv1'.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es'
  obtain ⟨es1', es2'⟩ := es'
  subst sb' soff'
  have f1 : nI1' = nI1 := Option.some.inj (r_ni1.symm.trans s_ni1)
  have f2 : aI1' = aI1 := Option.some.inj (r_ai1.symm.trans s_ai1)
  have f3 : nO1' = nO1 := Option.some.inj (r_no1.symm.trans s_no1)
  have f4 : aO1' = aO1 := Option.some.inj (r_ao1.symm.trans s_ao1)
  subst nI1' aI1' nO1' aO1'
  rcases fz with ⟨_, _, _, _, _, _, mr2, mb2, _, _, _, _, _, heff2, _⟩
  have heff2' := localEffect_tighten_gen heff2 hfp2
  -- the output buffer
  have hnO1blk : ∀ b, PtrBlock nO1 = some b → PtrBlock nO = some b := by
    intro b hb
    by_cases h10 : aO1 = aO
    · rw [hnoS_eq h10] at hb; exact hb
    · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoS_lt (by omega)
      rw [g2] at hb; rw [g1]; exact hb
  have hEN := dbE_errno_ne hlibp hfreshp hsberrp
  have hE1 : ErrnoReadable m os → ErrnoReadable m1 os := fun h0 => by
    by_cases h10 : aO1 = aO
    · exact dbE_errno_of_localEffect heffS (by
        rintro (h | h | ⟨h, _⟩)
        · exact hEN.1 h
        · exact hEN.2 h
        · omega) h0
    · obtain ⟨_, _, _, _, _, _, _, hE⟩ := hnoS_lt (by omega)
      exact hE h0
  have hE2 : ErrnoReadable m1 os → ErrnoReadable m2 os := fun h0 => by
    by_cases h21 : aO2 = aO1
    · exact dbE_errno_of_frame hfp2 (by
        rintro (h | h | ⟨h, _⟩)
        · exact hEN.1 h
        · exact hEN.2 h
        · omega) h0
    · obtain ⟨_, _, _, _, _, _, _, hE⟩ := hno2_lt (by omega)
      exact hE h0
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO ∧ PtrBlock nO = some b)
  have hs1 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO1 < aO ∧ PtrBlock nO = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have hs2 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO1 ∧ PtrBlock nO1 = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      exact hnO1blk b h2
  have heffAll : LocalEffect m m2 os os [] S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffS heff2' (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      hs1 hs2
  refine ⟨⟨rfl, hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nI2, nO, nO2,
    aI, aI2, aO, aO2, look2, mav2, pend2, r, rfl, rfl, rfl, hret, hr, hinv0, hinv2,
    fun h => hacc2 (haccS h), hmsg2.trans hmsgS, s_ni, s_ai, s_no, s_ao, r_ni2, r_ai2, r_no2, r_ao2,
    r_lk2, r_mav2, r_pd2, by omega, by omega,
    fun h => (hni2_eq (by omega)).trans (hniS_eq (by omega)), fun h => ?_,
    fun h => (hno2_eq (by omega)).trans (hnoS_eq (by omega)), fun h => ?_,
    hr13, hr1, hr2, hr23, hr0, fun h1 h2 => ?_, fun fld hm => (hflds2 fld hm).trans (hfldS fld hm),
    hpresS.trans hpres2,
    LocalEffect.to_framePreserved heffAll (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    stackPost_trans_bl hsppS hspp2 (fun b hb => ?_) (fun b hb => ?_),
    LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim), hslk2⟩,
    dw, sb, soff, nO, aO, aO2, [], S, rfl, hstrm0, s_no, s_ao, r_ao2, heffAll,
    fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) id⟩
  · -- input advance
    obtain ⟨⟨ib, ioff, iblk, hnIeq, hib, hiin, _⟩, hdisjI, hneIO⟩ := hin_orp.resolve_left (by omega)
    subst hnIeq
    have hib_n := hdisjI ib rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
    obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hiin
    have hlimI := iblk.sizeLt; rw [ptrDiffLimit_val] at hlimI
    have hnI1 : nI1 = .ptr ib (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))) := by
      by_cases h10 : aI1 = aI
      · rw [hniS_eq h10, h10, Int.sub_self, Int.add_zero, int64_ofInt_toInt_self]
      · obtain ⟨ib1, ioff1, g1, g2, _⟩ := hniS_lt (by omega)
        simp only [Val.ptr.injEq] at g1
        obtain ⟨rfl, rfl⟩ := g1
        exact g2
    have hRI : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))).toInt = ioff.toInt + ((aI : Int) - (aI1 : Int)) :=
      int64_ofInt_toInt (by omega) (by omega)
    by_cases h21 : aI2 = aI1
    · refine ⟨ib, ioff, rfl, by rw [hni2_eq h21, hnI1, h21], ?_⟩
      by_cases hz : aI2 = 0
      · exact Or.inl hz
      · right
        obtain ⟨ib1, ioff1, g1, g2, g3⟩ := hniS_lt (by omega)
        have hr1 := g3.resolve_left (by omega)
        rw [hni2_eq h21, h21]
        by_cases h20 : aO2 < aO1
        · obtain ⟨ob2, ooff2, k1, _, _, k4, _⟩ := hno2_lt h20
          by_cases hib_ob : ib = ob2
          · subst hib_ob
            obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwrp.resolve_left (by omega)
            subst hnOeq
            obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
            have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
            have hrelO : ib = ob ∧ ooff.toInt ≤ ooff2.toInt ∧ ooff2.toInt + aO1 ≤ ooff.toInt + aO := by
              by_cases h10 : aO1 = aO
              · have hk := (hnoS_eq h10).symm.trans k1; simp only [Val.ptr.injEq] at hk
                exact ⟨hk.1.symm, by rw [hk.2]; exact Int.le_refl _, by rw [hk.2, h10]; exact Int.le_refl _⟩
              · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoS_lt (by omega)
                simp only [Val.ptr.injEq] at g1; obtain ⟨rfl, rfl⟩ := g1
                have hk := g2.symm.trans k1; simp only [Val.ptr.injEq] at hk
                have htiO : (Int64.ofInt (ooff.toInt + ((aO : Int) - (aO1 : Int)))).toInt = ooff.toInt + ((aO : Int) - (aO1 : Int)) :=
                  int64_ofInt_toInt (by omega) (by omega)
                exact ⟨hk.1.symm, by rw [← hk.2, htiO]; omega, by rw [← hk.2, htiO]; omega⟩
            obtain ⟨rfl, hloO, hhiO⟩ := hrelO
            have hsep1 : SeparatedSlices nI1 aI1 (.ptr ib ooff2) aO1 := by
              rw [hnI1]
              exact separatedSlices_subranges' hneIO (by rw [hRI]; omega) (by rw [hRI]; omega) hloO hhiO
            rw [hnI1] at hr1 hsep1 ⊢
            exact readable_of_preservesOutsideRange hr1 k4 (fun h => absurd rfl h) hsep1
          · refine readable_congr_dr (fun b hb => ?_) hr1
            rw [hnI1] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
            have hs1' : (m1.blocks ib).isSome = true := by
              rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [hnI1] at hp1
              simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
            refine hfp2.1 ib hs1' ?_
            rintro (h | h | ⟨_, h⟩)
            · exact hib_n.2 h
            · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with h | h | h | h | h
              · exact hib_n.1.1 h
              · exact hib_n.1.2.1 h
              · exact hib_n.1.2.2.1 h
              · exact hib_n.1.2.2.2.1 h
              · exact hib_n.1.2.2.2.2 h
            · rw [k1] at h; simp only [PtrBlock, Option.some.injEq] at h; exact hib_ob h.symm
        · refine readable_congr_dr (fun b hb => ?_) hr1
          rw [hnI1] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
          have hs1' : (m1.blocks ib).isSome = true := by
            rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [hnI1] at hp1
            simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
          refine hfp2.1 ib hs1' ?_
          rintro (h | h | ⟨hlt', _⟩)
          · exact hib_n.2 h
          · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h | h
            · exact hib_n.1.1 h
            · exact hib_n.1.2.1 h
            · exact hib_n.1.2.2.1 h
            · exact hib_n.1.2.2.2.1 h
            · exact hib_n.1.2.2.2.2 h
          · exact h20 hlt'
    · obtain ⟨ib2, ioff2, g1, g2, g3⟩ := hni2_lt (by omega)
      rw [hnI1] at g1
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ib, ioff, rfl, ?_, g3⟩
      rw [g2, hRI]
      congr 2
      omega
  · -- output advance
    obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwrp.resolve_left (by omega)
    subst hnOeq
    have hob_n := (hdisjOp.resolve_left (by omega)) ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
    have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
    have hob_isS : (m.blocks ob).isSome = true := by simp [hob]
    have hm1ob_of : aO1 = aO → m1.blocks ob = m.blocks ob := fun h10 =>
      heffS.2.2.1 ob hob_isS (touchesBlock_nil _) (by
        rintro (h | h | ⟨h, _⟩)
        · exact hob_n.2 h
        · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h
          · exact hob_n.1.1 h
          · exact hob_n.1.2.1 h
          · exact hob_n.1.2.2.1 h
          · exact hob_n.1.2.2.2.1 h
          · exact hob_n.1.2.2.2.2 h
        · omega) id
    have hm2ob_of : aO2 = aO1 → (m1.blocks ob).isSome = true → m2.blocks ob = m1.blocks ob := fun h21 hs =>
      hfp2.1 ob hs (by
        rintro (h | h | ⟨h, _⟩)
        · exact hob_n.2 h
        · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h
          · exact hob_n.1.1 h
          · exact hob_n.1.2.1 h
          · exact hob_n.1.2.2.1 h
          · exact hob_n.1.2.2.2.1 h
          · exact hob_n.1.2.2.2.2 h
        · omega)
    have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO →
        (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d :=
      fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
    by_cases h10 : aO1 = aO
    · have hnO1' : nO1 = .ptr ob ooff := hnoS_eq h10
      subst hnO1'
      obtain ⟨ob2, ooff2, g1, g2, g3, g4, g5⟩ := hno2_lt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ob, ooff, rfl, by rw [g2, h10], by rw [h10] at g3; exact g3, ?_, g5.1, fun h0 => hE2 (hE1 h0)⟩
      exact (PreservesOutsideRange.of_blocks_eq (hm1ob_of h10)).trans (h10 ▸ g4)
    · obtain ⟨ob1, ooff1, g1, g2, g3, g4, g5⟩ := hnoS_lt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      by_cases h21 : aO2 = aO1
      · have hs1' : (m1.blocks ob).isSome = true := by
          obtain ⟨blk1, hb1, _⟩ := g4.1 oblk hob; simp [hb1]
        have hm2ob := hm2ob_of h21 hs1'
        refine ⟨ob, ooff, rfl, by rw [hno2_eq h21, g2, h21], ?_, ?_, ?_, fun h0 => hE2 (hE1 h0)⟩
        · rw [h21]; exact readable_congr_dr (fun b hb => by cases hb; exact hm2ob) g3
        · exact g4.trans (PreservesOutsideRange.of_blocks_eq hm2ob)
        · rcases g5.1 with h0 | hw
          · exact Or.inl (by omega)
          · right; rw [hno2_eq h21, h21]
            exact writable_congr_dr (fun b hb => by rw [g2] at hb; cases hb; exact hm2ob) hw
      · obtain ⟨ob2, ooff2, k1, k2, k3, k4, k5⟩ := hno2_lt (by omega)
        rw [g2] at k1
        simp only [Val.ptr.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rw [g2] at k3
        have hR1 := hRO ((aO : Int) - (aO1 : Int)) (by omega) (by omega)
        refine ⟨ob, ooff, rfl, ?_, ?_, ?_, k5.1, fun h0 => hE2 (hE1 h0)⟩
        · rw [k2, hR1]; congr 2; omega
        · have hr1 : Readable m2 (.ptr ob ooff) (aO - aO1) :=
            readable_of_pres_bl g3 k4 (by rw [hR1]; omega)
          have k3' : Readable m2 (.ptr ob (Int64.ofInt (ooff.toInt + ((aO - aO1 : Nat) : Int)))) (aO1 - aO2) := by
            rw [show ((aO - aO1 : Nat) : Int) = (aO : Int) - (aO1 : Int) by omega]; exact k3
          have := readable_concat_bl hr1 k3'
          rwa [show aO - aO1 + (aO1 - aO2) = aO - aO2 by omega] at this
        · exact g4.trans (pres_widen_bl k4 (by rw [hR1]; omega) (by rw [hR1]; omega))
  · -- emit tuple
    have hp2 := htup h1 h2
    dsimp only at hp2 ⊢
    obtain ⟨c1, c2, c3⟩ := hp2
    rcases hprogS with hlt1 | ⟨hteq, haeq⟩
    · obtain ⟨d1, d2⟩ := tuple5Lt_first hlt1
      refine ⟨by rcases c1 with c | ⟨c, c'⟩ <;> omega,
        fun h0 => ⟨Or.inr (tuple5Le_lt_trans (c2 h0).1 hlt1), fun _ _ _ => tuple5Le_lt_trans (c2 h0).1 hlt1⟩,
        fun heq hr13' => c3 (by omega) hr13'⟩
    · rw [hteq] at c1 c2
      subst aO1
      exact ⟨c1, c2, c3⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      exact hnO1blk _ h2


theorem slowBlockPostComposes_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mE m m1 : Mem} {osE : OSState} {args : List Val}
    (hc : BlockPostComposes prog gEnv m0 os0 mE osE args m)
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m osE args)
    (hst : DeflateBlockStep prog gEnv m0 os0 m osE args m1) :
    BlockPostComposes prog gEnv m0 os0 mE osE args m1 :=
  fun _ _ _ h => hc _ _ _ (slowBlockPost_of_step hp.1 hst h)

theorem slow_fill_step_and_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hfw : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os) :
    DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m1 ∧
    DeflateSlowPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrm
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases hfw with ⟨⟨⟨_, _, hlib1, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, _, hinvc, haccf, r_nif, r_aif, r_nif', r_aif', r_lkf, r_lkf', haI_le, haI_sum, hni_eq,
      hni_lt, hzs, hint, hdiff, _, hpres, hfp, hspp, ⟨hnhl, -⟩⟩, dw4, sb4, soff4, hargs4, hstrm4, hwin4, heff⟩,
    stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, _, hflds5⟩
  subst hspf hstrmf
  have ef : dw.stBid = dwf.stBid := by
    have := (List.cons.inj hargsf).1; injection this
  have hdwf : dw = dwf := deflateWitness_eq_of_core hinv.1 hwin.1 ef
  subst dwf
  have hstrmE := hinv.1.2.2.2.2.2.2.2.1
  have es := hstrmE.symm.trans hwin.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbf sofff
  have e4 : dw.stBid = dw4.stBid := by
    have := (List.cons.inj hargs4).1; injection this
  have hdw4 : dw = dw4 := deflateWitness_eq_of_core hinv.1 hwin4.1 e4
  subst dw4
  have es4 := hstrmE.symm.trans hstrm4
  simp only [Option.some.injEq, Val.ptr.injEq] at es4
  obtain ⟨es41, es42⟩ := es4
  subst sb4 soff4
  have e5 : dw.stBid = stB5 := by
    have := (List.cons.inj hargs5).1; injection this
  subst stB5
  have enI : nIf = nI := Option.some.inj (r_nif.symm.trans r_ni)
  have eaI : aIf = aI := Option.some.inj (r_aif.symm.trans r_ai)
  subst nIf aIf
  have hN : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readNatField?; rw [hint fld hm]
  have hI : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hint fld hm]
  have hinvS1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw :=
    hinvc lvl hlvl (by omega) (Or.inl hx.1)
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have key : deflateEmitTuple prog.tags m1 dw aIf' flush.toInt =
      deflateEmitTuple prog.tags m dw aI flush.toInt := by
    unfold deflateEmitTuple
    simp only [hN "match_available" (by simp), hN "sym_next" (by simp), hN "pending" (by simp),
      hI "level" (by simp), hI "status" (by simp), hI "wrap" (by simp), hI "last_flush" (by simp),
      r_lkf, r_lkf', hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  have hS : ∀ b, (b = sb ∨ b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS : FramePreserved m m1 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfp.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfp.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  have ao1 : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
    unfold readNatField? at r_ao ⊢; rw [hzs "avail_out" (by simp)]; exact r_ao
  have no1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (hzs "next_out" (by simp)).trans r_no
  refine ⟨⟨hlib1, flush, sb, soff, dw, nI, nIf', nO, nO, aI, aIf', aO, aO, rfl, hinv, hinvS1, haccf,
    hzs "msg" (by simp), r_ni, r_ai, r_no, r_ao, r_nif', r_aif', no1, ao1, haI_le, Nat.le_refl _,
    hni_eq, hni_lt, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), Or.inr ⟨key, rfl⟩,
    fun fld hm => hint fld ?_, hpres,
    ⟨hspp.1, fun b blk hb hk =>
      ⟨fun hn => (hspp.2 b blk hb hk).1 (fun h => hn (Or.inl h)), (hspp.2 b blk hb hk).2⟩⟩,
    localEffect_tighten_gen heff hfpS⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  -- `DeflateSlowPre2` at `m1`
  have hwr2 : aO = 0 ∨ Writable m1 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    have hob1 : m1.blocks ob = m.blocks ob := hfpS.1 ob (by simp [hob]) (by
      rintro (h | h | ⟨h, _⟩)
      · exact hob_n (Or.inr h)
      · exact hob_n (Or.inl h)
      · omega)
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob1.trans hob, hoperm, hoin⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨sblk', hsblk', hsz', hal', hperm', _, hbase'⟩ := hpres.1 sblk hsblk
  have hrd : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := hint
  obtain ⟨⟨ti, hti'⟩, ⟨to_, hto'⟩, _, ⟨dt, hdt'⟩⟩ : StreamAccumulatorsInit prog.tags m1 (.ptr sb soff) := by
    refine haccf ⟨hti, hto, hinv.1.2.2.2.2.2.2.1, ?_⟩
    rcases hlvl_or with ⟨l, hl, hl0⟩ | hdt
    · rw [hl] at hlvl; cases hlvl; omega
    · exact hdt
  refine ⟨⟨⟨hlib1, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nIf', nO, aIf', aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk', rfl, hsblk', hperm'.trans hsperm, ?_, ?_⟩, hinvS1,
      ?_, ⟨ti, hti'⟩, ⟨to_, hto'⟩, Or.inr ⟨dt, hdt'⟩, (hrd "pending_out" (by simp)).trans hpo,
      (hN "pending" (by simp)).trans hpend, hsb, hfresh, hm0sb, hsberr, r_nif', r_aif', no1, ao1, haO,
      hwr2, hdisj, ?_⟩,
    .ptr dw.stBid 0, flush, lvl, rfl, (hI "level" (by simp)).trans hlvl, hlvl0⟩, dw.stBid, flush, rfl, ?_,
    hM22.of_fields (hI "level" (by simp)) (hI "strategy" (by simp))⟩
  · simp only [Mem.inBounds, hsz'] at hsin ⊢; exact hsin
  · simp only [Mem.isAligned, hbase'] at hsal ⊢; exact hsal
  · obtain ⟨st, h1, h2⟩ := hstatus
    exact ⟨st, (hI "status" (by simp)).trans h1, h2⟩
  · by_cases hz : aIf' = 0
    · exact Or.inl hz
    · right
      rcases hin_or with h0 | ⟨hrd0, hdI, hne⟩
      · omega
      · by_cases hle : aIf' = aI
        · rw [hni_eq hle, hle]
          refine ⟨?_, hdI, hne⟩
          rcases hrd0 with ⟨ib, ioff, iblk, rfl, hib, hiin, hiby⟩
          have hib_n := hdI ib rfl
          have hib1 : m1.blocks ib = m.blocks ib := hfpS.1 ib (by simp [hib]) (by
            rintro (h | h | ⟨h, _⟩)
            · exact hib_n (Or.inr h)
            · exact hib_n (Or.inl h)
            · omega)
          exact ⟨ib, ioff, iblk, rfl, hib1.trans hib, hiin, hiby⟩
        · obtain ⟨ib, ioff, g1, g2, g3⟩ := hni_lt (by omega)
          subst g1
          refine ⟨g3.resolve_left hz, fun b hb => ?_, ?_⟩
          · rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
            exact hdI _ rfl
          · rw [g2]
            obtain ⟨_, _, iblk, hpi, _, hiin, _⟩ := hrd0
            simp only [Val.ptr.injEq] at hpi; obtain ⟨rfl, rfl⟩ := hpi
            obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hiin
            have hlimI := iblk.sizeLt; rw [ptrDiffLimit_val] at hlimI
            have hti : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aIf' : Int)))).toInt =
                ioff.toInt + ((aI : Int) - (aIf' : Int)) :=
              int64_ofInt_toInt (by omega) (by omega)
            exact (by
              cases hnOv : nO with
              | ptr ob oo =>
                rw [hnOv] at hne
                exact separatedSlices_subranges' hne (by rw [hti]; omega) (by rw [hti]; omega) (Int.le_refl _) (Int.le_refl _)
              | _ => simp [SeparatedSlices])
  · -- `DeflateBlockLoopExtra` at `m1`
    have hse := hflds5 "sym_end" (by simp)
    have hseN : ∀ x, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_end" = some x →
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some x := by
      intro x h; unfold readNatField? at h ⊢; rw [← hse]; exact h
    obtain ⟨⟨lf, hlf, hlf2⟩, hx2, hx3, hx4, hx5⟩ := hx
    have hpN : ∀ fld, fld ∈ (["prev_length", "match_length"] : List String) →
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hm => by
      unfold readNatField?; rw [hflds5 fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> simp)]
    refine ⟨⟨lf, (hI "last_flush" (by simp)).trans hlf, hlf2⟩, fun sn se h1 h2 => ?_,
      fun ss bs sn se h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hI "bi_valid" (by simp)).symm.trans hb),
      fun sn ss bs ma pl st lf' h1 h2 h3 h4 h5 h7 h8 => ?_⟩
    rotate_left 2
    · rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
      obtain ⟨str1, bks1, k1, k2, k3⟩ := hdiff ssS bsS q5 q1
      have e1 : str1 = ss := Option.some.inj (k1.symm.trans h2)
      have e2 : bks1 = bs := Option.some.inj (k2.symm.trans h3)
      subst e1 e2
      obtain ⟨x0, xle, x5, x6, x7, x8, x9, x10⟩ := hx5 sn ssS bsS ma pl st lf'
        ((hN "sym_next" (by simp)).symm.trans h1) q5 q1 ((hI "match_available" (by simp)).symm.trans h4)
        ((hpN "prev_length" (by simp)).symm.trans h5)
        ((hI "status" (by simp)).symm.trans h7) ((hI "last_flush" (by simp)).symm.trans h8)
      exact ⟨x0, by omega, fun h => by have := x5 h; omega, fun h => by have := x6 h; omega, x7, x8,
        fun q1 q2 ml hm => x9 q1 q2 ml ((hpN "match_length" (by simp)).symm.trans hm), x10⟩
    · exact hx2 sn se ((hN "sym_next" (by simp)).symm.trans h1) (hseN se h2)
    · -- `strstart - block_start` is preserved
      rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
      obtain ⟨str1, bks1, k1, k2, k3⟩ := hdiff ssS bsS q5 q1
      have e1 : str1 = ss := Option.some.inj (k1.symm.trans h1)
      have e2 : bks1 = bs := Option.some.inj (k2.symm.trans h2)
      subst e1 e2
      obtain ⟨ma, hm, hm0, hm1, this⟩ := hx3 ssS bsS sn se q5 q1 ((hN "sym_next" (by simp)).symm.trans h3) (hseN se h4)
      exact ⟨ma, (hI "match_available" (by simp)).trans hm, hm0, hm1, by omega⟩

theorem slow_block_fill_needMore_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look1 : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hfw : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os)
    (hp1 : DeflateSlowPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look1)
    (hlt : look1 < 262) (hfl : flush.toInt = 0) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m1 os := by
  suffices hY : dbN1_FrozenBlockPostOld prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m1 os ∧
      dbP1x_Y prog m [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m1 from
    ⟨hY.1, fun h => absurd h (by decide), hY.2⟩
  rcases hp with ⟨⟨⟨_, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      _, hinv, _, _, _, _, _, hpend, _, _, _, _, r_ni, r_ai, r_no, r_ao, _, _, _, _⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrm
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, q4m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c7m, _⟩
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases hfw with ⟨⟨⟨_, _, hlib1, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, _, hinvc, haccf, r_nif, r_aif, r_nif', r_aif', r_lkf, r_lkf', haI_le, haI_sum, hni_eq,
      hni_lt, hzs, hint, _, _, hpres, hfp, hspp, ⟨hnhl, -⟩⟩, dw4, sb4, soff4, hargs4, hstrm4, hwin4, heff⟩,
    stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
  subst hspf hstrmf
  have ef : dw.stBid = dwf.stBid := by
    have := (List.cons.inj hargsf).1; injection this
  have hdwf : dw = dwf := deflateWitness_eq_of_core hinv.1 hwin.1 ef
  subst dwf
  have hstrmE := hinv.1.2.2.2.2.2.2.2.1
  have es := hstrmE.symm.trans hwin.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbf sofff
  have e4 : dw.stBid = dw4.stBid := by
    have := (List.cons.inj hargs4).1; injection this
  have hdw4 : dw = dw4 := deflateWitness_eq_of_core hinv.1 hwin4.1 e4
  subst dw4
  have es4 := hstrmE.symm.trans hstrm4
  simp only [Option.some.injEq, Val.ptr.injEq] at es4
  obtain ⟨es41, es42⟩ := es4
  subst sb4 soff4
  have e5 : dw.stBid = stB5 := by
    have := (List.cons.inj hargs5).1; injection this
  subst stB5
  have es5 := hstrmE.symm.trans hstrm5
  simp only [Option.some.injEq, Val.ptr.injEq] at es5
  obtain ⟨es51, es52⟩ := es5
  subst sb5 soff5
  have el5 : look5 = look1 := Option.some.inj (hlk5.symm.trans hlk1)
  have elf : lkf' = look1 := Option.some.inj (r_lkf'.symm.trans hlk1)
  have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
  have enI : nIf = nI := Option.some.inj (r_nif.symm.trans r_ni)
  have eaI : aIf = aI := Option.some.inj (r_aif.symm.trans r_ai)
  subst look5 lkf' aI5 nIf aIf
  have hai0 : aIf' = 0 := hprog.resolve_left (by omega)
  have hN : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readNatField?; rw [hint fld hm]
  have hI : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hint fld hm]
  have hinvS1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw :=
    hinvc lvl hlvl (by omega) (Or.inl hx.1)
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have key : deflateEmitTuple prog.tags m1 dw aIf' flush.toInt = deflateEmitTuple prog.tags m dw aI flush.toInt := by
    unfold deflateEmitTuple
    simp only [hN "match_available" (by simp), hN "sym_next" (by simp), hN "pending" (by simp),
      hI "level" (by simp), hI "status" (by simp), hI "wrap" (by simp), hI "last_flush" (by simp),
      r_lkf, hlk1, hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  have hS : ∀ b, (b = sb ∨ b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have ao1 : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
    unfold readNatField? at r_ao ⊢; rw [hzs "avail_out" (by simp)]; exact r_ao
  refine ⟨⟨⟨rfl, hlib1, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nIf', nO, nO, aI, aIf', aO, aO,
    look1, maS.toNat, 0, 0, rfl, rfl, rfl, rfl, Or.inl (by decide), hinv, hinvS1, haccf, hzs "msg" (by simp),
    r_ni, r_ai, r_no, r_ao, r_nif', r_aif', (hzs "next_out" (by simp)).trans r_no, ao1,
    hlk1, by rw [hN "match_available" (by simp)]; exact readNatField?_of_readIntField?_nonneg q4m (by omega),
    by rw [hN "pending" (by simp)]; exact hpend, haI_le, Nat.le_refl _, hni_eq, hni_lt, fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inr ⟨hai0, hfl⟩,
    fun _ _ => ?_, fun fld hm => hint fld ?_, hpres, ?_, ?_, hnhl, dbD1_slack_of_spre2 hp1 dw rfl⟩,
    dw, sb, soff, nO, aO, aO, _, _, rfl, hstrmE, r_no, r_ao, ao1, heff, ?_⟩, ?_⟩
  · dsimp only
    rw [key]
    exact ⟨Or.inr ⟨rfl, Nat.le_refl _⟩, fun _ => ⟨Or.inl rfl, fun h => absurd h (Nat.lt_irrefl _)⟩,
      fun _ h => absurd h (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨fun b hs hna => hfp.1 b hs (fun h => hna (hS b h)),
      fun b blk h0 h1 hna => hfp.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  · exact ⟨hspp.1, fun b blk hb hk =>
      ⟨fun hn => (hspp.2 b blk hb hk).1 (fun h => hn (Or.inl h)), (hspp.2 b blk hb hk).2⟩⟩
  · rintro b (⟨r, hr, hrb⟩ | h)
    · simp only [List.mem_singleton] at hr
      subst hr
      exact Or.inl hrb.symm
    · exact hS b (Or.inr h)
  · exact dbP1x_Y_mk hinvS1.1.2.2.2.2.2.2.2.1 (fun h => absurd h (by decide))
      (fun _ _ _ _ hp _ => Option.some.inj (hp.symm.trans (by rw [hN "pending" (by simp)]; exact hpend)))
      (ao1.trans r_ao.symm)


theorem slow_hwOk_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h259 : 259 ≤ look) : HWOk prog.tags m stBid := by
  rcases hp with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  have el := Option.some.inj (q7.symm.trans hlk)
  exact ⟨ssS, hwS, q5, q15, by omega⟩

theorem dbN3_hor_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h262 : 262 ≤ look) : dbN3_Hor prog.tags m stBid := by
  rcases hp with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  intro ss ws hs hws
  have el := Option.some.inj (q7.symm.trans hlk)
  have e1' := Option.some.inj (q5.symm.trans hs)
  have e2' := Option.some.inj (w4.symm.trans hws)
  omega

theorem slow_fillWindowPre_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlt : look < 262) :
    FillWindowPre prog gEnv m0 os0 m os [.ptr stBid 0] := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, _, hti, _, _, _, _, hsb, _, _, _, r_ni, r_ai, _, _, _, _, _, hin_or⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  exact ⟨hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, nI, aI, look, rfl, rfl, rfl, htc,
    hinv.toWindowInv, hti, hsb, hlk, hlt, r_ni, r_ai,
    hin_or.imp id (fun ⟨h1, h2, _⟩ => ⟨h1, fun b hb hc => h2 b hb (hc.elim Or.inr Or.inl)⟩)⟩


/-- M11 carried by `fill_window` (to become part of its strong post): from a state whose
invariant witness satisfies the head clause, the head clause holds after the call. -/
def FillWindowM11 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (stBid : BlockId) (m1 : Mem) (os1 : OSState),
    FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os1 →
    (∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      M11HeadClause prog.tags m dw) →
    (∀ lv, readIntField? prog.tags m1 (.ptr stBid 0) "internal_state" "level" = some lv → lv ≠ 0) →
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      M11HeadClause prog.tags m1 dw

/-- (A2) `FillWindowM11` discharged from the merged invariant's `DeflateHeadHorizon` (`level ≠ 0`). -/
theorem dbA2_fillWindowM11_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    FillWindowM11 prog gEnv m0 os0 := by
  intro m os stBid m1 os1 _ _ hlv sb soff dw hst hinv1
  subst hst
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, lvS, _, _, _, _, _, r5, _⟩
  exact dbA2_fhb_of_inv hinv1 r5 (hlv _ r5)

def slowS1ThenS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match slowBodyAt 0 prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem slowS1_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowBodyAt 0 prog gEnv m0 os0 insInv insMeas =
      .ifStmt (.binary .lt ((CExpr.var "s").arrow "lookahead") (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))))
        (slowS1ThenS prog gEnv m0 os0 insInv insMeas) none := rfl

theorem slowS1VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hfw : FillWindowM11 prog gEnv m0 os0) :
    SlowS1VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hB hR
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hos, hstk, hregs, hbfx, stBid', flush', hl1', hl2', hpre, hcomp, hk, hty, hext⟩ := id hinv
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  have hs_r : s1.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : s1.regs.lookup "flush" = some (.int .i32 flush, .int .i32) :=
    (hregs "flush" (by decide)).trans hl2
  -- the lookahead at the loop head
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinvS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨look, hlk⟩ : ∃ look, readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    rcases hinvS.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    exact ⟨lkS, q7⟩
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl hlk
  obtain ⟨r, stk, m, os⟩ := s1
  rw [slowS1_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  refine vcExprR_minLookahead_flS ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32, u32_262_flS]
  by_cases hz : look < 262
  · rw [cmpOrd_lt_true (by omega)]
    refine vcBranch_one_fb ?_
    have hthen : slowS1ThenS prog gEnv m0 os0 insInv insMeas =
        .block [.expr ((CExpr.var "fill_window").call [CExpr.var "s"]),
          .ifStmt (.logAnd (.binary .lt ((CExpr.var "s").arrow "lookahead") (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))))
              (.binary .eq (CExpr.var "flush") (.lit 0)))
            (.block [.returnStmt (some (CExpr.var "need_more"))]) none,
          .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := rfl
    have hsym_fw : ffw.spec.sym = "fill_window" := ffw.sym_eq
    have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "fill_window" =
        some ffw.spec.toCallContract := by
      dsimp only [deflateBlocksSpecEnv]
      rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide), ← hsym_fw,
        Zlib.Proof.SpecEnv.insert_self]; rfl
    have hreg_fw : r.lookup "fill_window" = none := by
      have := hregs "fill_window" (by decide); simp only at this; rw [this, hr0]; rfl
    have hstk_fw : stk.lookup "fill_window" = none := by
      have : stk = s0.stack := hstk; rw [this, hs0]; rfl
    rw [hthen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk,
      vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base hreg_fw hstk_fw (by decide) (by decide) h.prog_fnProtos_fill_window ?_
    dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
    refine ⟨hsym_fw, ffw.retTy_eq.symm, by rw [ffw.paramTys_eq], ffw.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m ffw.spec.paramTys ffw.spec.variadic
        [(.ptr dw.stBid 0, huffSPtrTy.decay)] = some [.ptr dw.stBid 0] := by
      rw [ffw.paramTys_eq, ffw.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
    rw [hco]; dsimp only; rw [ffw.pre_eq]
    refine ⟨slow_fillWindowPre_of_pre2 hpre hlk (by omega), ?_⟩
    intro rv m1 os1 hpo
    rw [ffw.post_eq] at hpo
    have hrv : rv = .void := hpo.1.1.1
    have hos1 : os1 = os := hpo.1.1.2.1
    subst hrv; subst os1
    obtain ⟨hstep, hpre1⟩ := slow_fill_step_and_pre2 hpre hpo
    have hext1 : ∀ sb' soff' dw', dw'.stBid = dw.stBid →
        DeflateStateInv prog.tags gEnv m1 (.ptr sb' soff') dw' →
        SlowLazyExtra prog.tags m1 dw' ∧ FastHeadBound prog.tags m1 dw' := fun sb' soff' dw' hst' hinv' =>
      ⟨slowLazyExtra_of_inv hinv', hfw m os dw.stBid m1 os hpo
        (fun sb2 soff2 dw2 hst2 hinv2 => (hext sb2 soff2 dw2 hst2 hinv2).2)
        (fun lv hl => by
          obtain ⟨⟨_, sPL, flL, lvL, hargsL, hlvL, hlvL0⟩, _⟩ := hpre1
          have eL := (List.cons.inj hargsL).1
          subst eL
          have := Option.some.inj (hlvL.symm.trans hl); omega) sb' soff' dw' hst' hinv'⟩
    have hos0 : os = s0.os := hos
    have hcomp1 := slowBlockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep)
    have hpo' := hpo
    rcases hpo' with ⟨⟨⟨_, _, _, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, hwin', _, _, _, r_aif, _, r_aif', r_lkf, r_lkf', _, haI_sum, _, _, _, _, _, _, _, _,
      _, _⟩, _⟩, stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
    subst hspf hstrmf
    have ef : dw.stBid = dwf.stBid := by
      have := (List.cons.inj hargsf).1; injection this
    have hstrm_m := hwin.1.2.2.2.2.2.2.2.1
    have hstrm_m1 := hwin'.1.2.2.2.2.2.2.2.1
    rw [← ef] at hstrm_m hstrm_m1 r_lkf r_lkf'
    have e5 : dw.stBid = stB5 := by
      have := (List.cons.inj hargs5).1; injection this
    subst stB5
    have es5 := hstrm5.symm.trans hstrm_m
    simp only [Option.some.injEq, Val.ptr.injEq] at es5
    obtain ⟨es51, es52⟩ := es5
    subst sb5 soff5
    have el5 : look5 = lkf' := Option.some.inj (hlk5.symm.trans r_lkf')
    have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
    have elk : lkf = look := Option.some.inj (r_lkf.symm.trans hlk)
    subst el5 ea5 elk
    have hmeas0 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os } = lkf + aIf :=
      blockLoopMeas_eq hs_r hlk hstrm_m r_aif
    have hmeas1 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m1, os := os } = n := by
      rw [blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m1, os := os }) hs_r r_lkf' hstrm_m1 r_aif', hk, hmeas0]; omega
    obtain ⟨hlk1_32, hlk1_rf⟩ :=
      readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl r_lkf'
    have hstk0 : stk = [] := hstk.trans hs0
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
    refine vcExprR_minLookahead_flS ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl _ hlk1_32, u32_262_flS]
    -- the `need_more` return
    have hret : flush.toInt = 0 → look5 < 262 → ∀ K' : ContPost, K'.onReturn = K.onReturn →
        vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          K' { regs := r, stack := stk, mem := m1, os := os } (.block [.returnStmt (some (CExpr.var "need_more"))]) := by
      intro hf0 hle K' hK'
      have hreg_nm : r.lookup "need_more" = none := by
        have := hregs "need_more" (by decide); simp only at this; rw [this, hr0]; rfl
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hreg_nm (by rw [hstk0]; rfl) (by decide) enumConst_need_more ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
      · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      simp only [hstk0, SymState.exitFn_of_stack_nil]
      rw [hos0, hK']
      exact hR _ _ _ (hcomp _ _ _ (hos0 ▸ slow_block_fill_needMore_post hpre hpo hpre1 r_lkf' (by omega) hf0))
    -- the rest: `if (s->lookahead == 0) break;` and the fall-through
    have hrest : ¬ (flush.toInt = 0 ∧ look5 < 262) →
        vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          { normal := fun s' => K.normal (s'.exitBlock r.length stk.length),
            onBreak := fun s' => K.onBreak (s'.exitBlock r.length stk.length),
            onContinue := fun s' => K.onContinue (s'.exitBlock r.length stk.length), onReturn := K.onReturn,
            onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length stk.length) }
          { regs := r, stack := stk, mem := m1, os := os }
          [.ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := by
      intro hnot
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [u32_rt_bl _ hlk1_32, u32_zero_bl]
      by_cases hz1 : look5 = 0
      · rw [cmpOrd_eq_true (by omega)]
        refine vcBranch_one_fb ?_
        rw [vcStmtGen_breakStmt_mk]
        show K.onBreak (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        have hf0 : flush.toInt ≠ 0 := fun hf => hnot ⟨hf, by omega⟩
        exact hB _ rfl rfl ⟨hos, hstk, hregs, dw.stBid, flush, sbf, sofff, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          by rw [r_lkf', hz1], hstrm_m1, by rw [r_aif', hprog.resolve_left (by omega)], hf0, hext1, hbfx⟩
      · rw [cmpOrd_eq_false (by omega)]
        refine vcBranch_zero_fb ?_
        show K.normal (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          ⟨look5, r_lkf', by omega, dbN3_hor_of_extra (hwOkExtra_of_fill hpo)⟩, hmeas1, hwOk_of_fill hpo r_lkf' (by omega), hty, hext1⟩
    by_cases hle5 : look5 < 262
    · rw [cmpOrd_lt_true (by omega)]
      refine vcBranch_one_fb ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [i32_rt_bl, i32_zero_bl]
      by_cases hf0 : valIntNum .i32 flush = 0
      · rw [cmpOrd_eq_true hf0]
        exact vcBranch_one_fb (vcBranch_one_fb (hret hf0 hle5 _ rfl))
      · rw [cmpOrd_eq_false hf0]
        exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hf0 hc.1)))
    · rw [cmpOrd_lt_false (by omega)]
      exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hle5 hc.2)))
  · rw [cmpOrd_lt_false (by omega)]
    refine vcBranch_zero_fb ?_
    exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hpre, hcomp, ⟨look, hlk, by omega, dbN3_hor_of_pre2 hpre hlk (by omega)⟩, hk.symm, slow_hwOk_of_pre hpre hlk (by omega), hty, hext⟩




/-- `deflate_slow` with the prologue proved; remaining: M11 (entry and through `fill_window`),
the arms, the tail. -/
noncomputable def deflateSlowSpec_closedS4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (htail : SlowTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS3 h userExt insInv insMeas hH
    (slowS1VC_of h userExt _ _ _ _ insInv insMeas hfw) hA htail

end Zlib.Proof
