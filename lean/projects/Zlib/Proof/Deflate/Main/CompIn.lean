import Zlib.Proof.Deflate.Main.Trl.Comp

/-!
# `deflate()` — composing the accumulated post with an input-consuming step (`Zlib.Proof.DeflateMainCompIn`)

`DMStepIn`: `DMStep` (`DeflateMainTrlComp`) with the input cursor allowed to advance, as a block function does.
`dm_compose_in`: `dmt_compose` for such a step (the input arithmetic additionally needs the input to be readable at
`m3`, which `DeflatePre` states).
-/

namespace Zlib.Proof.DeflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

/-- The relational content of a step `mm → m'` (input may be consumed). -/
def DMStepIn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mm m' : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (dw : DeflateWitness) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m' os ∧
  DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
  (StreamAccumulatorsInit prog.tags mm (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
  readField? prog.tags m' (.ptr sb soff) "z_stream_s" "msg" = readField? prog.tags mm (.ptr sb soff) "z_stream_s" "msg" ∧
  (∃ nI nI' aI aI',
    readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nI' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' ∧
    aI' ≤ aI ∧ (aI' = aI → nI' = nI) ∧
    (aI' < aI → ∃ ib ioff, nI = .ptr ib ioff ∧
      nI' = .ptr ib (Int64.ofInt (ioff.toInt + (aI - aI'))) ∧ (aI' = 0 ∨ Readable m' nI' aI'))) ∧
  readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" =
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzhead" ∧
  (∀ w, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
    ∃ w', readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) ∧
  (∀ b blk, mm.blocks b = some blk → blk.perm = .ro → m'.blocks b = some blk) ∧
  ∃ nO nO' aO aO',
    readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nO' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧
    aO' ≤ aO ∧ (aO' = aO → nO' = nO) ∧
    (aO' < aO → ∃ ob ooff, nO = .ptr ob ooff ∧
      nO' = .ptr ob (Int64.ofInt (ooff.toInt + (aO - aO'))) ∧
      Readable m' nO (aO - aO') ∧ PreservesOutsideRange mm m' ob ooff aO ∧
      (aO' = 0 ∨ Writable m' nO' aO')) ∧
    PreservesOutsideRange mm m' sb soff 112 ∧
    StackPostPreserved mm m' (fun b => b = sb ∨ (aO' < aO ∧ PtrBlock nO = some b)) ∧
    LocalEffect mm m' os os [] (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b))
      (fun _ => False) (fun _ => False) ∧
    DeflateRestSlack prog.tags m' dw ∧
    (ErrnoReadable mm os → ErrnoReadable m' os)

theorem DMStepIn.errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} (h : DMStepIn prog gEnv m0 os0 mm m' os sb soff dw) :
    ErrnoReadable mm os → ErrnoReadable m' os := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h.2.2.2.2.2.2.2.2.2.2.2

theorem dm_compose_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (r : BitVec IntKind.i32.bits)
    (hpo : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hwr3 : ∀ nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO ≠ 0 ∧ Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hin3 : ∀ nI aI nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aI = 0 ∨ (Readable m3 nI aI ∧ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
        SeparatedSlices nI aI nO aO))
    (hrd3 : ∀ nI aI, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI → aI = 0 ∨ Readable m3 nI aI)
    (hst : DMStepIn prog gEnv m0 os0 mm m' os sb soff dw)
    (hR : ∀ aI aI' aO aO' wrap0 hd0,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 →
      DMRetClauses prog m3 m' flush r dw aI aI' aO aO' wrap0 hd0) :
    FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 r) m' os := by
  rcases hpo with ⟨⟨_, _, sp, fl, r0, hargs, _, hor⟩, sp2, mr, mb, _, hle, _, _⟩
  cases hargs
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI, nI1, nO, nO1, aI, aI1, aO, aO1, wrap0, hd0, e, hinvA, hinvB,
    hacc, hwrap, hgz, hgz1, hwr1, s_ni, s_ai, s_no, s_ao, s_ni1, s_ai1, s_no1, s_ao1, haI1, haO1, hniEq, hniLt,
    hnoEq, hnoLt, _, _, _, _, hmsg, hpres1, hfp1, hspp1, _, _⟩
  · cases hbad
  cases e
  have e2 := deflateStateInv_unique_de hinv3 hinvA
  subst e2
  obtain ⟨hlib', hinv', hacc', hmsg', ⟨nI1', nI2, aI1', aI2, t_ni1, t_ai1, t_ni2, t_ai2, haI2, hiEq2, hiLt2⟩, hgz', hwrap', hro', nO1', nO2, aO1', aO2, t_no1, t_ao1, t_no2,
    t_ao2, haO2, hnoEq2, hnoLt2, hpres2, hspp2, heff2, hslk2, _⟩ := hst
  have f1 : nO1 = nO1' := Option.some.inj (s_no1.symm.trans t_no1)
  have f2 : aO1 = aO1' := Option.some.inj (s_ao1.symm.trans t_ao1)
  subst f1 f2
  have f3 : nI1 = nI1' := Option.some.inj (s_ni1.symm.trans t_ni1)
  have f4 : aI1 = aI1' := Option.some.inj (s_ai1.symm.trans t_ai1)
  subst f3 f4
  obtain ⟨c22, c23, c24, c25⟩ := hR aI aI2 aO aO2 wrap0 hd0 s_ai s_ao t_ai2 t_ao2 hwrap hgz
  -- the output buffer
  obtain ⟨haO0, ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩, hdisjO⟩ := hwr3 nO aO s_no s_ao
  subst hnOeq
  have hob_n := hdisjO ob rfl
  have hobO : ob ∉ dw.ownedList := fun h => hob_n (Or.inl h)
  have hobS : ob ≠ sb := fun h => hob_n (Or.inr h)
  obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
  have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
  have hnO1blk : ∀ b, PtrBlock nO1 = some b → b = ob := by
    intro b hb
    by_cases h10 : aO1 = aO
    · rw [hnoEq h10] at hb; simp only [PtrBlock, Option.some.injEq] at hb; exact hb.symm
    · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoLt (by omega)
      rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb
      simp only [Val.ptr.injEq] at g1
      rw [← hb]; exact g1.1.symm
  have hob_isS : (m3.blocks ob).isSome = true := by simp [hob]
  have hm1ob_of : aO1 = aO → mm.blocks ob = m3.blocks ob := fun h10 =>
    hfp1.1 ob hob_isS (by
      rintro (h | h | ⟨h, _⟩)
      · exact hobS h
      · exact hobO h
      · omega)
  have hm2ob_of : aO2 = aO1 → (mm.blocks ob).isSome = true → m'.blocks ob = mm.blocks ob := fun h21 hs =>
    heff2.2.2.1 ob hs (touchesBlock_nil _) (by
      rintro (h | h | ⟨h, _⟩)
      · exact hobS h
      · exact hobO h
      · omega) id
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO ∧ PtrBlock (.ptr ob ooff) = some b)
  have hs1 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO1 < aO ∧ PtrBlock (.ptr ob ooff) = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have hs2 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO1 ∧ PtrBlock nO1 = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rw [hnO1blk b h2]; rfl
  have heff1' := localEffect_tighten_gen hle hfp1
  have heffAll : LocalEffect m3 m' os os [] S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heff1' heff2 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      hs1 hs2
  refine ⟨⟨rfl, hlib', .ptr sb soff, flush, r, rfl, rfl, Or.inr ⟨sb, soff, dw, nI, nI2, .ptr ob ooff, nO2, aI, aI2,
    aO, aO2, wrap0, hd0, rfl, hinv3, hinv', fun h => hacc' (hacc h), hwrap, hgz, hgz'.trans hgz1,
    fun hw => ?_, s_ni, s_ai, s_no, s_ao, t_ni2, t_ai2, t_no2, t_ao2, by omega, by omega, fun h => (hiEq2 (by omega)).trans (hniEq (by omega)),
    fun h => ?_,
    fun h => (hnoEq2 (by omega)).trans (hnoEq (by omega)), fun h => ?_, c22, c23, c24, c25,
    fun msg0 h0 hok0 => ?_, hpres1.trans hpres2,
    LocalEffect.to_framePreserved heffAll (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    stackPost_trans_bl hspp1 hspp2 (fun b hb => ?_) (fun b hb => ?_),
    LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim), hslk2⟩⟩,
    .ptr sb soff, [], S, rfl, heffAll, fun h => Val.noConfusion h, ?_⟩
  · obtain ⟨w1, hw1, hw1n⟩ := hwr1 hw
    exact hwrap' w1 hw1 hw1n
  · -- input advance
    rcases Nat.lt_or_ge aI2 aI1 with h21 | h21
    · obtain ⟨ib', ioff', k1, k2, k3⟩ := hiLt2 h21
      by_cases e10 : aI1 = aI
      · rw [hniEq e10] at k1
        exact ⟨ib', ioff', k1, by rw [k2, e10], k3⟩
      · obtain ⟨ib, ioff, g1, g2, _⟩ := hniLt (by omega)
        rw [g2] at k1
        simp only [Val.ptr.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rcases hrd3 nI aI s_ni s_ai with h0 | ⟨b0, o0, blk0, hp0, _, hin0, _⟩
        · omega
        rw [g1] at hp0; simp only [Val.ptr.injEq] at hp0; obtain ⟨rfl, rfl⟩ := hp0
        obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hin0
        have hlimI := blk0.sizeLt; rw [ptrDiffLimit_val] at hlimI
        have hR1 : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))).toInt = ioff.toInt + ((aI : Int) - (aI1 : Int)) :=
          int64_ofInt_toInt (by omega) (by omega)
        refine ⟨ib, ioff, g1, k2.trans ?_, k3⟩
        rw [hR1]; congr 2; omega
    have e21 : aI2 = aI1 := by omega
    rw [hiEq2 e21, e21]
    have h : aI1 < aI := by omega
    obtain ⟨ib, ioff, g1, g2, g3⟩ := hniLt h
    refine ⟨ib, ioff, g1, g2, ?_⟩
    rcases g3 with h0 | hr1
    · exact Or.inl h0
    · by_cases hz : aI1 = 0
      · exact Or.inl hz
      · right
        rcases hin3 nI aI (.ptr ob ooff) aO s_ni s_ai s_no s_ao with h0 | ⟨hrdI3, hdI, hsepIO⟩
        · omega
        have hib_n := hdI ib (by rw [g1]; rfl)
        by_cases h20 : aO2 < aO1
        · obtain ⟨ob2, ooff2, k1, _, _, k4, _⟩ := hnoLt2 h20
          by_cases hib_ob : ib = ob2
          · subst hib_ob
            have hrelO : ib = ob ∧ ooff.toInt ≤ ooff2.toInt ∧ ooff2.toInt + aO1 ≤ ooff.toInt + aO := by
              by_cases h10 : aO1 = aO
              · have hk := (hnoEq h10).symm.trans k1; simp only [Val.ptr.injEq] at hk
                exact ⟨hk.1.symm, by rw [hk.2]; exact Int.le_refl _, by rw [hk.2, h10]; exact Int.le_refl _⟩
              · obtain ⟨ob1, ooff1, q1, q2, _⟩ := hnoLt (by omega)
                simp only [Val.ptr.injEq] at q1; obtain ⟨rfl, rfl⟩ := q1
                have hk := q2.symm.trans k1; simp only [Val.ptr.injEq] at hk
                have htiO : (Int64.ofInt (ooff.toInt + ((aO : Int) - (aO1 : Int)))).toInt = ooff.toInt + ((aO : Int) - (aO1 : Int)) :=
                  int64_ofInt_toInt (by omega) (by omega)
                exact ⟨hk.1.symm, by rw [← hk.2, htiO]; omega, by rw [← hk.2, htiO]; omega⟩
            obtain ⟨rfl, hloO, hhiO⟩ := hrelO
            obtain ⟨_, _, iblk, hpI, _, hiin, _⟩ := hrdI3
            rw [g1] at hpI; simp only [Val.ptr.injEq] at hpI; obtain ⟨rfl, rfl⟩ := hpI
            obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hiin
            have hlimI := iblk.sizeLt; rw [ptrDiffLimit_val] at hlimI
            have htiI : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))).toInt = ioff.toInt + ((aI : Int) - (aI1 : Int)) :=
              int64_ofInt_toInt (by omega) (by omega)
            rw [g1] at hsepIO
            have hsep1 : SeparatedSlices nI1 aI1 (.ptr ib ooff2) aO1 := by
              rw [g2]
              exact separatedSlices_subranges' hsepIO (by rw [htiI]; omega) (by rw [htiI]; omega) hloO hhiO
            rw [g2] at hr1 hsep1 ⊢
            exact readable_of_preservesOutsideRange hr1 k4 (fun h => absurd rfl h) hsep1
          · refine readable_congr_dr (fun b hb => ?_) hr1
            rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
            have hs1' : (mm.blocks ib).isSome = true := by
              rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [g2] at hp1
              simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
            refine heff2.2.2.1 ib hs1' (touchesBlock_nil _) ?_ id
            rintro (h' | h' | ⟨_, h'⟩)
            · exact hib_n (Or.inr h')
            · exact hib_n (Or.inl h')
            · rw [k1] at h'; simp only [PtrBlock, Option.some.injEq] at h'; exact hib_ob h'.symm
        · refine readable_congr_dr (fun b hb => ?_) hr1
          rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
          have hs1' : (mm.blocks ib).isSome = true := by
            rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [g2] at hp1
            simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
          refine heff2.2.2.1 ib hs1' (touchesBlock_nil _) ?_ id
          rintro (h' | h' | ⟨hlt', _⟩)
          · exact hib_n (Or.inr h')
          · exact hib_n (Or.inl h')
          · exact h20 hlt'
  · -- output advance
    have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO →
        (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d :=
      fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
    by_cases h10 : aO1 = aO
    · have hnO1' : nO1 = .ptr ob ooff := hnoEq h10
      subst hnO1'
      obtain ⟨ob2, ooff2, g1, g2, g3, g4, g5⟩ := hnoLt2 (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ob, ooff, rfl, by rw [g2, h10], by rw [h10] at g3; exact g3, ?_, g5⟩
      exact (PreservesOutsideRange.of_blocks_eq (hm1ob_of h10)).trans (h10 ▸ g4)
    · obtain ⟨ob1, ooff1, g1, g2, g3, g4, g5⟩ := hnoLt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      by_cases h21 : aO2 = aO1
      · have hs1' : (mm.blocks ob).isSome = true := by
          obtain ⟨blk1, hb1, _⟩ := g4.1 oblk hob; simp [hb1]
        have hm2ob := hm2ob_of h21 hs1'
        refine ⟨ob, ooff, rfl, by rw [hnoEq2 h21, g2, h21], ?_, ?_, ?_⟩
        · rw [h21]; exact readable_congr_dr (fun b hb => by cases hb; exact hm2ob) g3
        · exact g4.trans (PreservesOutsideRange.of_blocks_eq hm2ob)
        · rcases g5 with h0 | hw
          · exact Or.inl (by omega)
          · right; rw [hnoEq2 h21, h21]
            exact writable_congr_dr (fun b hb => by rw [g2] at hb; cases hb; exact hm2ob) hw
      · obtain ⟨ob2, ooff2, k1, k2, k3, k4, k5⟩ := hnoLt2 (by omega)
        rw [g2] at k1
        simp only [Val.ptr.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rw [g2] at k3
        have hR1 := hRO ((aO : Int) - (aO1 : Int)) (by omega) (by omega)
        refine ⟨ob, ooff, rfl, ?_, ?_, ?_, k5⟩
        · rw [k2, hR1]; congr 2; omega
        · have hr1 : Readable m' (.ptr ob ooff) (aO - aO1) :=
            readable_of_pres_bl g3 k4 (by rw [hR1]; omega)
          have k3' : Readable m' (.ptr ob (Int64.ofInt (ooff.toInt + ((aO - aO1 : Nat) : Int)))) (aO1 - aO2) := by
            rw [show ((aO - aO1 : Nat) : Int) = (aO : Int) - (aO1 : Int) by omega]; exact k3
          have := readable_concat_bl hr1 k3'
          rwa [show aO - aO1 + (aO1 - aO2) = aO - aO2 by omega] at this
        · exact g4.trans (pres_widen_bl k4 (by rw [hR1]; omega) (by rw [hR1]; omega))
  · -- msg
    obtain ⟨msg', hm1, hok1⟩ := hmsg msg0 h0 hok0
    refine ⟨msg', hmsg'.trans hm1, ?_⟩
    rcases hok1 with h | ⟨mb', mblk', rfl, hmb, hk, hp, hcs⟩
    · exact Or.inl h
    · have hmb' := hro' mb' mblk' hmb hp
      refine Or.inr ⟨mb', mblk', rfl, hmb', hk, hp, ?_⟩
      obtain ⟨b2, off2, len2, e7, hs⟩ := hcs
      injection e7 with e7 e8; subst e7 e8
      exact ⟨_, _, len2, rfl, by unfold Mem.strlenAt at hs ⊢; rw [hmb', ← hmb]; exact hs⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hnO1blk _ h2]; rfl
  · intro sb2 soff2 dw2 nextOut availOut availOut' hp2 hi2 hno2 hao2 hao2' b hb
    injection hp2 with e1 e2; subst e1 e2
    have e3 := deflateStateInv_unique_de hinv3 hi2; subst e3
    have eN : nextOut = .ptr ob ooff := by rw [s_no] at hno2; exact (Option.some.inj hno2).symm
    have eA : availOut = aO := by rw [s_ao] at hao2; exact (Option.some.inj hao2).symm
    have eA' : availOut' = aO2 := by rw [t_ao2] at hao2'; exact (Option.some.inj hao2').symm
    subst eN eA eA'
    rcases hb with ht | hS
    · exact absurd ht (touchesBlock_nil b)
    · exact hS


end Zlib.Proof.DeflateMain
