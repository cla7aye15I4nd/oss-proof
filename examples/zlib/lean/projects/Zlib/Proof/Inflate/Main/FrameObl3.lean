import Zlib.Proof.Inflate.Main.FrameObl2

/-!
# `Zlib.Proof.InflateMainFrameObl3` — `post_drop` of `FrozenInflatePostLG`
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifo_por2 {m1 m2 m1' m2' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h0 : m2.blocks b = m1.blocks b) (h1 : m2'.blocks b = m1'.blocks b)
    (h : PreservesOutsideRange m1 m1' b off len) : PreservesOutsideRange m2 m2' b off len := by
  obtain ⟨hm, hr⟩ := h
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · rw [h0] at hb; obtain ⟨blk', hb', hrest⟩ := hm blk hb; exact ⟨blk', h1.trans hb', hrest⟩
  · rw [h0] at hb; obtain ⟨blk', hb', hrest⟩ := hr blk hb; exact ⟨blk', h1.trans hb', hrest⟩

theorem ifo_cs1 {m1 m2 : Mem} {b : BlockId} {off : Int64} (hE : m2.blocks b = m1.blocks b)
    (h : CString m1 (.ptr b off)) : CString m2 (.ptr b off) := by
  obtain ⟨b', off', len, hp, hl⟩ := h
  cases hp
  exact ⟨b, off, len, rfl, strlenAt_congr_block hE hl⟩

theorem ifo_rd1 {m1 m2 : Mem} {p : Val} {n : Nat}
    (hE : ∀ b o, p = .ptr b o → m2.blocks b = m1.blocks b) (h : Readable m1 p n) : Readable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (hE b off hp).trans hb, hin, hby⟩

theorem ifo_wr1 {m1 m2 : Mem} {p : Val} {n : Nat}
    (hE : ∀ b o, p = .ptr b o → m2.blocks b = m1.blocks b) (h : Writable m1 p n) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  exact ⟨b, off, blk, hp, (hE b off hp).trans hb, hperm, hin⟩

/-- `InflateStateInv` from the extended memory back to the clean one. -/
theorem ifo_inv_clean {tags : TypeEnv} {gEnv : Env} {m_clean m : Mem} {bs : List BlockId}
    {sb : BlockId} {soff : Int64} {iw : InflateWitness}
    (hslot : StackSlotExt bs m_clean m) (hsb : sb ∉ bs)
    (h : InflateStateInv tags gEnv m (.ptr sb soff) iw) :
    InflateStateInv tags gEnv m_clean (.ptr sb soff) iw := by
  have hns : ∀ b blk, m.blocks b = some blk → blk.kind ≠ .stack → b ∉ bs := by
    intro b blk hb hk hm
    obtain ⟨blk', hb', hk'⟩ := hslot.is_stack b hm
    rw [hb] at hb'; cases hb'; exact hk hk'
  have E : m_clean.blocks sb = m.blocks sb := (hslot.agree sb hsb).symm
  refine InflateStateInv.congr_blocks rfl (fun b hb => ?_)
    ⟨readField?_congr_block _ E, readField?_congr_block _ E, readField?_congr_block _ E,
      readField?_congr_block _ E⟩ (fun b blk hb hk _ => ?_) h
  · obtain ⟨blk, hblk, hk, _⟩ := h.owned_heap b hb
    exact (hslot.agree b (hns b blk hblk (by rw [hk]; decide))).symm
  · exact (hslot.agree b (hns b blk hb (by rw [hk]; decide))).symm

theorem ifo_isNone {m_clean m : Mem} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m) {b : BlockId}
    (h : (m.blocks b).isNone = true) : (m_clean.blocks b).isNone = true := by
  by_cases hm : b ∈ bs
  · rw [hslot.abs_clean b hm]; rfl
  · rw [← hslot.agree b hm]; exact h

theorem ifpm_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args →
      FrozenInflatePostLG prog gEnv m0 os0 m os args rv m_after os' →
      FrozenInflatePostLG prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  intro m_clean m mA os os' args rv bs h1 h2 h3 h4 h5 hpre hpost
  have hslot : StackSlotExt bs m_clean m := ⟨h1, h2, h3, h4, h5⟩
  have hstk := (ifpm_post_stack bs h1 h2 h3 h4 h5 hpre hpost).2.1
  have hs : ∀ b, (m_clean.blocks b).isSome = true → m.blocks b = m_clean.blocks b := by
    intro b hb; refine h3 b (fun hm => ?_); rw [h2 b hm] at hb; cases hb
  have hnb : ∀ b, (m_clean.blocks b).isSome = true → b ∉ bs := by
    intro b hb hm; rw [h2 b hm] at hb; cases hb
  have hD : ∀ b, b ∉ bs → (dropBlks mA bs).blocks b = mA.blocks b :=
    fun b hb => dropBlks_blocks_not_mem mA bs hb
  have hnsA : ∀ b blk, mA.blocks b = some blk → blk.kind ≠ .stack → b ∉ bs := by
    intro b blk hb hk hm
    obtain ⟨blk0, hb0, hk0⟩ := h5 b hm
    rw [hstk b hm blk0 hb0 hk0] at hb; cases hb; exact hk hk0
  have hlibC := hpre.1
  obtain ⟨⟨⟨hos, hlibA, sp, fl, r, hargs, hret, hor⟩, sp2, mr, mb, al, hsp2, heff, hnull, hall, hErr⟩, hmsg⟩ := hpost
  subst hargs
  simp only [List.head?_cons, Option.some.injEq] at hsp2
  subst hsp2
  -- header-block facts for a pointer stream
  have hHdr : ∀ sb soff, sp = .ptr sb soff → ∃ iw0, InflateStateInv prog.tags gEnv m_clean (.ptr sb soff) iw0 ∧
      (m_clean.blocks sb).isSome = true ∧
      ∀ st, st = iw0.stBid → ∀ h b,
        readField? prog.tags m (.ptr st 0) "inflate_state" "head" = some h → IfHeadBlk prog.tags m h b →
        readField? prog.tags m_clean (.ptr st 0) "inflate_state" "head" = some h ∧
          IfHeadBlk prog.tags m_clean h b := by
    intro sb soff hsp
    subst hsp
    obtain ⟨iw0, _, _, hinv0, hsbS, _, _, _, hhdr, _⟩ := ifo_pre hpre hs
    refine ⟨iw0, hinv0, hsbS, fun st hst h b hh hb => ?_⟩
    subst hst
    have hstS : (m_clean.blocks iw0.stBid).isSome = true := by
      obtain ⟨stblk, hstb, _⟩ := hinv0.1; rw [hstb]; rfl
    have hh' := (readField?_congr_block _ (hs _ hstS)).symm.trans hh
    exact ⟨hh', (hhdr h b hh' hb).1⟩
  refine ⟨⟨⟨hos, hslot.drop_libGlobalsOk hlibC hlibA, sp, fl, r, rfl, hret, ?_⟩, sp, mr, mb, al, rfl,
    heff.post_drop hslot (fun _ _ h => h), hnull, ?_, fun h0 => by
      have hnot : os.errnoBlk ∉ bs := fun hm => by
        obtain ⟨eb, heb, _⟩ := h0; rw [h2 _ hm] at heb; cases heb
      have hA := hErr (h0.congr (h3 _ hnot))
      rw [hos] at hA ⊢
      exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)⟩, ?_⟩
  rotate_left
  · -- the touched / allocated clause
    intro sb soff iw nO aO aO' hp hinvC hnoC haoC haoD
    obtain ⟨iw0, hinv0, hsbS, hhd⟩ := hHdr sb soff hp
    subst hp
    have hsbE := hs sb hsbS
    have hsbN := hnb sb hsbS
    obtain ⟨t1, t2⟩ := hall sb soff iw nO aO aO' rfl (hslot.inflateStateInv hsbS hinvC)
      ((readField?_congr_block _ hsbE).trans hnoC) ((readNatField?_congr_block _ hsbE).trans haoC)
      ((readNatField?_congr_block _ (hD sb hsbN)).symm.trans haoD)
    have est : iw.stBid = iw0.stBid := by
      have a := hinvC.2.2.1; have b := hinv0.2.2.1
      rw [b] at a
      exact (Val.ptr.inj (Option.some.inj a)).1.symm
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rcases t1 b hb with e | e | e | ⟨h, hh, hhb⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hhd _ est h b hh hhb⟩))
    · obtain ⟨a1, a2, a3, a4, a5, iw', hi, hw⟩ := t2 b hb
      exact ⟨ifo_isNone hslot a1, a2, a3, a4, a5, iw', hslot.drop_inflateStateInv hstk hsbN hi, hw⟩
  · -- `msg` freshness
    intro sb soff msg' hh h0
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain ⟨iw0, _, hsbS, _⟩ := hHdr sb soff hh
    subst hh
    have hsbE := hs sb hsbS
    rcases hmsg sb soff msg' rfl ((readField?_congr_block _ (hD sb (hnb sb hsbS))).symm.trans h0) with
      e1 | ⟨b, blk, e, hn, hb, hk, hp, hcs⟩
    · exact Or.inl ((readField?_congr_block _ hsbE).symm.trans e1)
    · have hbN : b ∉ bs := fun hm => by
        obtain ⟨b0, hb0, _⟩ := hslot.is_stack b hm
        rw [hb0] at hn; cases hn
      have hDb := hD b hbN
      refine Or.inr ⟨b, blk, e, ifo_isNone hslot hn, hDb.trans hb, hk, hp, ?_⟩
      obtain ⟨b1, off1, len, hp1, hlen⟩ := hcs
      exact ⟨b1, off1, len, hp1, by cases hp1; cases e; rw [strlenAt_of_blocks_eq hDb]; exact hlen⟩
  · -- the main disjunction
    rcases hor with ⟨hnul, hr, hmu⟩ | ⟨sb, soff, iw, iw', nI, nI', nO, nO', aI, aI', aO, aO', hsp,
      hinv, hinv', ⟨ti, hti⟩, ⟨to_, hto⟩, hacc, hhd, hst, hwin, c10, c11, c12, c13, c14, c15, c16, c17,
      c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩
    · exact Or.inl ⟨hnul, hr, hslot.drop_memBlocksUnchanged hmu⟩
    obtain ⟨iw0, hinv0, hsbS, hhdG⟩ := hHdr sb soff hsp
    subst hsp
    obtain ⟨_, nO0, aO0, _, _, hno0, hao0, hout, _, nI0, aI0, hni0, hai0, hin⟩ := ifo_pre hpre hs
    have hsbE := hs sb hsbS
    have hsbN := hnb sb hsbS
    have hDsb := hD sb hsbN
    have e1 : nO = nO0 := by
      rw [readField?_congr_block _ hsbE, hno0] at c12; exact (Option.some.inj c12).symm
    have e2 : aO = aO0 := by
      rw [readNatField?_congr_block _ hsbE, hao0] at c13; exact (Option.some.inj c13).symm
    have e3 : nI = nI0 := by
      rw [readField?_congr_block _ hsbE, hni0] at c10; exact (Option.some.inj c10).symm
    have e4 : aI = aI0 := by
      rw [readNatField?_congr_block _ hsbE, hai0] at c11; exact (Option.some.inj c11).symm
    have est : iw.stBid = iw0.stBid := by
      have a := hinv.2.2.1; have b := hinv0.2.2.1
      rw [readField?_congr_block _ hsbE, b] at a
      exact (Val.ptr.inj (Option.some.inj a)).1.symm
    have hstS : (m_clean.blocks iw.stBid).isSome = true := by
      rw [est]; obtain ⟨stblk, hstb, _⟩ := hinv0.1; rw [hstb]; rfl
    have hstN' : iw'.stBid ∉ bs := by rw [hst]; exact hnb _ hstS
    have hhd2 := hhdG iw.stBid est
    refine Or.inr ⟨sb, soff, iw, iw', nI, nI', nO, nO', aI, aI', aO, aO', rfl,
      ifo_inv_clean hslot hsbN hinv, hslot.drop_inflateStateInv hstk hsbN hinv',
      ⟨ti, (readNatField?_congr_block _ hDsb).trans hti⟩, ⟨to_, (readNatField?_congr_block _ hDsb).trans hto⟩,
      fun ha => StreamAccumulatorsInit.congr_block hDsb (hacc (StreamAccumulatorsInit.congr_block hsbE ha)),
      (readField?_congr_block _ (hD _ hstN')).trans (hhd.trans (readField?_congr_block _ (hs _ hstS))),
      hst, ?_,
      (readField?_congr_block _ hsbE).symm.trans c10, (readNatField?_congr_block _ hsbE).symm.trans c11,
      (readField?_congr_block _ hsbE).symm.trans c12, (readNatField?_congr_block _ hsbE).symm.trans c13,
      (readField?_congr_block _ hDsb).trans c14, (readNatField?_congr_block _ hDsb).trans c15,
      (readField?_congr_block _ hDsb).trans c16, (readNatField?_congr_block _ hDsb).trans c17,
      c18, c19, c20, ?_, c22, ?_, c24, c25, ?_, ?_, ifo_por2 hsbE.symm hDsb c28, ?_, ?_, ?_⟩
    · rcases hwin with hw | ⟨hlt, hn, wb, hw, hwn, hrest⟩
      · exact Or.inl hw
      · exact Or.inr ⟨hlt, hn, wb, hw, ifo_isNone hslot hwn, hrest⟩
    · intro hlt
      obtain ⟨ib, ioff, a1, a2, a3⟩ := c21 hlt
      have hibS := hin (by omega) ib ioff (e3 ▸ a1)
      refine ⟨ib, ioff, a1, a2, a3.imp id (ifo_rd1 (fun b o hp => ?_))⟩
      rw [a2] at hp; cases hp; exact hD _ (hnb _ hibS)
    · intro hlt
      obtain ⟨ob, ooff, a1, a2, a3, a4, a5⟩ := c23 hlt
      have hobS := hout (by omega) ob ooff (e1 ▸ a1)
      have hobN := hnb _ hobS
      refine ⟨ob, ooff, a1, a2, ifo_rd1 (fun b o hp => ?_) a3, ifo_por2 (hs _ hobS).symm (hD _ hobN) a4,
        a5.imp id (ifo_wr1 (fun b o hp => ?_))⟩
      · rw [a1] at hp; cases hp; exact hD _ hobN
      · rw [a2] at hp; cases hp; exact hD _ hobN
    · intro hm hb hr
      exact c26 ((readNatField?_congr_block _ (hs _ hstS)).trans hm)
        ((readNatField?_congr_block _ (hs _ hstS)).trans hb) hr
    · intro msg0 h0 h1
      obtain ⟨msg', f1, f2⟩ := c27 msg0 ((readField?_congr_block _ hsbE).trans h0) (h1.imp id (by
        rintro ⟨mb0, mblk0, g1, g2, g3, g4, g5⟩
        subst g1
        exact ⟨mb0, mblk0, rfl, (hs mb0 (by rw [g2]; rfl)).trans g2, g3, g4,
          ifo_cs1 (hs mb0 (by rw [g2]; rfl)) g5⟩))
      refine ⟨msg', (readField?_congr_block _ hDsb).trans f1, f2.imp id ?_⟩
      rintro ⟨mb', mblk', g1, g2, g3, g4, g5⟩
      have hmbN := hnsA mb' mblk' g2 (by rw [g3]; decide)
      subst g1
      exact ⟨mb', mblk', rfl, (hD _ hmbN).trans g2, g3, g4, ifo_cs1 (hD _ hmbN) g5⟩
    · have halw : ∀ b, (b = sb ∨ b ∈ iw'.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b) ∨
          (∃ h, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m h b)) →
          (b = sb ∨ b ∈ iw'.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b) ∨
          (∃ h, readField? prog.tags m_clean (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m_clean h b)) := by
        rintro b (e | e | e | ⟨h, hh, hhb⟩)
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr ⟨h, hhd2 h b hh hhb⟩))
      refine ⟨fun b hsm hna => ?_, fun b blk hn hsm hna => ?_⟩
      · have hnot := hnb b hsm
        rw [hD b hnot, c29.1 b (by rw [hs b hsm]; exact hsm) (fun ha => hna (halw b ha)), hs b hsm]
      · by_cases hm : b ∈ bs
        · rw [dropBlks_blocks_mem mA bs hm] at hsm; cases hsm
        · rw [hD b hm] at hsm
          exact c29.2 b blk (by rw [h3 b hm]; exact hn) hsm (fun ha => hna (halw b ha))
    · have halw : ∀ b, (b = sb ∨ (aO' < aO ∧ PtrBlock nO = some b) ∨
          (∃ h, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m h b)) →
          (b = sb ∨ (aO' < aO ∧ PtrBlock nO = some b) ∨
          (∃ h, readField? prog.tags m_clean (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m_clean h b)) := by
        rintro b (e | e | ⟨h, hh, hhb⟩)
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ⟨h, hhd2 h b hh hhb⟩)
      refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans h1 c30.1, fun b blk hb hk => ?_⟩
      have hnot := hnb b (by rw [hb]; rfl)
      obtain ⟨t1, blk', t2, t3⟩ := c30.2 b blk ((hs b (by rw [hb]; rfl)).trans hb) hk
      rw [hD b hnot]
      exact ⟨fun hn => t1 (fun ha => hn (halw b ha)), blk', t2, t3⟩
    · refine ⟨fun b blk hb hk => ?_, fun ha hw => ?_⟩
      · by_cases hm : b ∈ bs
        · rw [dropBlks_blocks_mem mA bs hm] at hb; cases hb
        · rw [hD b hm] at hb
          rcases c31.1 b blk hb hk with h | h
          · exact Or.inl (by rw [← h3 b hm]; exact h)
          · exact Or.inr h
      · rw [readNatField?_congr_block _ (hD _ hstN')]
        exact c31.2 ha (by rw [readNatField?_congr_block _ (hs _ hstS)]; exact hw)

end Zlib.Proof.InflateMain
