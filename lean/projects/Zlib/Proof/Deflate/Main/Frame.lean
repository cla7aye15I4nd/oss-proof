import Zlib.Proof.Deflate.Main.Spec
import Zlib.Proof.Deflate.Api.Base
import Zlib.Proof.Deflate.Init.EndSafe

/-!
# `deflate()` — framing obligations (`Zlib.Proof.DeflateMainFrame`)

`frozenDeflatePost_ext` (the `ext` field of `DeflateMainFrame`): `FrozenDeflatePost` is invariant under
replacing the final memory by one with the same blocks.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem dm_readable_congr {m1 m2 : Mem} {p : Val} {n : Nat} (hb : ∀ b, m2.blocks b = m1.blocks b)
    (h : Readable m1 p n) : Readable m2 p n := by
  obtain ⟨b, off, blk, rfl, hbl, hin, hc⟩ := h
  exact ⟨b, off, blk, rfl, (hb b).trans hbl, hin, hc⟩

theorem dm_writable_congr {m1 m2 : Mem} {p : Val} {n : Nat} (hb : ∀ b, m2.blocks b = m1.blocks b)
    (h : Writable m1 p n) : Writable m2 p n := by
  obtain ⟨b, off, blk, rfl, hbl, hp, hin⟩ := h
  exact ⟨b, off, blk, rfl, (hb b).trans hbl, hp, hin⟩

theorem dm_cstring_congr {m1 m2 : Mem} {p : Val} (hb : ∀ b, m2.blocks b = m1.blocks b)
    (h : CString m1 p) : CString m2 p := by
  obtain ⟨b, off, len, rfl, hs⟩ := h
  refine ⟨b, off, len, rfl, ?_⟩
  unfold Mem.strlenAt at hs ⊢; rw [hb]; exact hs

theorem dm_tuple_congr {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {a : Nat} {f : Int}
    (h : m2.blocks dw.stBid = m1.blocks dw.stBid) :
    deflateEmitTuple tags m2 dw a f = deflateEmitTuple tags m1 dw a f := by
  unfold deflateEmitTuple
  simp only [readNatField?_congr_block tags h, readIntField?_congr_block tags h]

section Slot

variable {bs : List BlockId} {mc m : Mem}

theorem dm_blk (hslot : StackSlotExt bs mc m) {b : BlockId} (h : ∃ blk, mc.blocks b = some blk) :
    m.blocks b = mc.blocks b := by
  obtain ⟨blk, hb⟩ := h; exact (hslot.blocks_eq_of_some hb).trans hb.symm

theorem dm_readable_slot (hslot : StackSlotExt bs mc m) {p : Val} {n : Nat} (h : Readable mc p n) :
    Readable m p n := by
  obtain ⟨b, off, blk, rfl, hbl, hin, hc⟩ := h
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hbl, hin, hc⟩

theorem dm_writable_slot (hslot : StackSlotExt bs mc m) {p : Val} {n : Nat} (h : Writable mc p n) :
    Writable m p n := by
  obtain ⟨b, off, blk, rfl, hbl, hp, hin⟩ := h
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hbl, hp, hin⟩

theorem dm_strlen_blk {mm : Mem} {b : BlockId} {off : Int64} {n : Nat} (h : mm.strlenAt b off = some n) :
    ∃ blk, mm.blocks b = some blk := by
  unfold Mem.strlenAt at h
  cases hb : mm.blocks b with
  | none => simp [hb] at h
  | some blk => exact ⟨blk, rfl⟩

theorem dm_strlen_slot (hslot : StackSlotExt bs mc m) {b : BlockId} {off : Int64} {n : Nat}
    (h : mc.strlenAt b off = some n) : m.strlenAt b off = some n := by
  have he := dm_blk hslot (dm_strlen_blk h)
  unfold Mem.strlenAt at h ⊢; rw [he]; exact h

theorem dm_optcstring_slot (hslot : StackSlotExt bs mc m) {p : Val} (h : OptCString mc p) : OptCString m p := by
  rcases h with rfl | ⟨b, off, len, rfl, hs⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, off, len, rfl, dm_strlen_slot hslot hs⟩

theorem dm_typedcell_slot {tags : TypeEnv} (hslot : StackSlotExt bs mc m) {p : Val} {ty : CTy}
    (h : TypedCell tags mc p ty) : TypedCell tags m p ty := by
  obtain ⟨b, off, blk, rfl, hbl, h1, h2, h3⟩ := h
  exact ⟨b, off, blk, rfl, hslot.blocks_eq_of_some hbl, h1, h2, h3⟩

end Slot
/-- `mono` field of `DeflateMainFrame`. -/
theorem dm_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args) :
    DeflatePre prog gEnv m0 os0 m os args := by
  obtain ⟨hlib, sp, fl, rfl, hst⟩ := hpre
  refine ⟨hslot.libGlobalsOk hlib, sp, fl, rfl, hst.imp id ?_⟩
  rintro ⟨sb, soff, dw, nI, nO, aI, aO, owned, hd, rfl, htc, hinv, ⟨ti, hti⟩, ⟨to_, hto⟩, ⟨dt, hdt⟩, hown,
    hgz, hphase, hsbo, hfr, hm0, hne, hni, hai, hno, hao, hrdi, hwro, hpb⟩
  obtain ⟨_, _, sblk, hpt, hsb, _⟩ := htc; cases hpt
  have hS := dm_blk hslot ⟨sblk, hsb⟩
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  have hT := dm_blk hslot ⟨stblk, hstb⟩
  refine ⟨sb, soff, dw, nI, nO, aI, aO, owned, hd, rfl, dm_typedcell_slot hslot ⟨sb, soff, sblk, rfl, hsb, ‹_›⟩,
    DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv,
    ⟨ti, (readNatField?_congr_block _ hS).trans hti⟩, ⟨to_, (readNatField?_congr_block _ hS).trans hto⟩,
    ⟨dt, (readIntField?_congr_block _ hS).trans hdt⟩, hown, (readField?_congr_block _ hT).trans hgz, ?_,
    hsbo, hfr, hm0, hne, (readField?_congr_block _ hS).trans hni, (readNatField?_congr_block _ hS).trans hai,
    (readField?_congr_block _ hS).trans hno, (readNatField?_congr_block _ hS).trans hao,
    hrdi.imp id (fun ⟨a, b⟩ => ⟨dm_readable_slot hslot a, b⟩),
    hwro.imp id (fun ⟨a, b⟩ => ⟨dm_writable_slot hslot a, b⟩), hpb.1, hpb.2.congr_block hT⟩
  · rcases hphase with ⟨status, hs, hstatus⟩ | ⟨hhr, hgzc⟩
    · exact Or.inl ⟨status, (readIntField?_congr_block _ hT).trans hs, hstatus⟩
    · apply Or.inr
      have hHeq : hd = .null ∨ ∃ hb hoff, hd = .ptr hb hoff ∧ m.blocks hb = m_clean.blocks hb := by
        rcases hhr with rfl | ⟨⟨hb, hoff, hblk, rfl, hbb, _⟩, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, hoff, rfl, dm_blk hslot ⟨hblk, hbb⟩⟩
      constructor
      · rcases hhr with h0 | ⟨htc', hdj, ⟨v1, h1⟩, ⟨v2, h2⟩, ⟨v3, h3⟩, ⟨v4, h4⟩, ⟨ep, elen, h5, h6, h7⟩,
          ⟨np, h8, h9, h10⟩, ⟨cp, h11, h12, h13⟩⟩
        · exact Or.inl h0
        rcases hHeq with rfl | ⟨hb, hoff, rfl, hH⟩
        · exact Or.inl rfl
        refine Or.inr ⟨dm_typedcell_slot hslot htc', hdj, ⟨v1, (readField?_congr_block _ hH).trans h1⟩,
          ⟨v2, (readField?_congr_block _ hH).trans h2⟩, ⟨v3, (readField?_congr_block _ hH).trans h3⟩,
          ⟨v4, (readField?_congr_block _ hH).trans h4⟩,
          ⟨ep, elen, (readField?_congr_block _ hH).trans h5, fun hne => (readNatField?_congr_block _ hH).trans (h6 hne),
            h7.imp id (fun ⟨a, b⟩ => ⟨dm_readable_slot hslot a, b⟩)⟩,
          ⟨np, (readField?_congr_block _ hH).trans h8, dm_optcstring_slot hslot h9, h10⟩,
          ⟨cp, (readField?_congr_block _ hH).trans h11, dm_optcstring_slot hslot h12, h13⟩⟩
      · rcases hgzc with h0 | ⟨hd1, hd2, hd3⟩
        · exact Or.inl h0
        rcases hHeq with rfl | ⟨hb, hoff, rfl, hH⟩
        · exact Or.inl rfl
        have hDJ : ∀ p, HeaderDisjoint prog.tags m_clean (.ptr hb hoff) p → HeaderDisjoint prog.tags m (.ptr hb hoff) p := by
          rintro p ⟨a, b, c, d⟩
          exact ⟨a, fun ep h => b ep ((readField?_congr_block _ hH).symm.trans h),
            fun np h => c np ((readField?_congr_block _ hH).symm.trans h),
            fun cp h => d cp ((readField?_congr_block _ hH).symm.trans h)⟩
        -- name / comment strings exist in `m_clean`
        obtain ⟨_, _, _, _, _, _, _, ⟨np0, hnp0, hnc0, _⟩, ⟨cp0, hcp0, hcc0, _⟩⟩ :=
          (hhr.resolve_left (by intro h; cases h))
        refine Or.inr ⟨hDJ _ hd1, hd2.imp id (hDJ _), fun status gzidx hs hg => ?_⟩
        obtain ⟨e1, e2, e3, e4, e5⟩ := hd3 status gzidx ((readIntField?_congr_block _ hT).symm.trans hs)
          ((readNatField?_congr_block _ hT).symm.trans hg)
        refine ⟨fun h69 elen he => e1 h69 elen ((readNatField?_congr_block _ hH).symm.trans he),
          fun h73 np nb noff nlen hnp hpt hsl => ?_, fun h91 cp cb coff clen hcp hpt hsl => ?_,
          fun h69 he => e4 h69 ((readField?_congr_block _ hH).symm.trans he),
          fun h73 he => e5 h73 ((readField?_congr_block _ hH).symm.trans he)⟩
        · have hnp' := (readField?_congr_block _ hH).symm.trans hnp
          rw [hnp0] at hnp'; injection hnp' with hnp'; subst hnp' hpt
          rcases hnc0 with hbad | ⟨b1, o1, l1, he, hs1⟩
          · cases hbad
          injection he with e1' e2'; subst e1' e2'
          have hEq := dm_blk hslot (dm_strlen_blk hs1)
          exact e2 h73 _ nb noff nlen hnp0 rfl (by unfold Mem.strlenAt at hsl ⊢; rw [← hEq]; exact hsl)
        · have hcp' := (readField?_congr_block _ hH).symm.trans hcp
          rw [hcp0] at hcp'; injection hcp' with hcp'; subst hcp' hpt
          rcases hcc0 with hbad | ⟨b1, o1, l1, he, hs1⟩
          · cases hbad
          injection he with e1' e2'; subst e1' e2'
          have hEq := dm_blk hslot (dm_strlen_blk hs1)
          exact e3 h91 _ cb coff clen hcp0 rfl (by unfold Mem.strlenAt at hsl ⊢; rw [← hEq]; exact hsl)


theorem dm_spp_drop {m_clean m m_after : Mem} {bs : List BlockId} {ms : BlockSet}
    (hslot : StackSlotExt bs m_clean m) (hstk' : StackPostPreserved m m_after ms) :
    StackPostPreserved m_clean (dropBlks m_after bs) ms :=
  ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hstk'.1), fun b blk hb hk =>
    let hb_not := hslot.not_mem_of_some hb
    let hh := hstk'.2 b blk ((hslot.agree b hb_not).trans hb) hk
    ⟨fun hn => (dropBlks_blocks_not_mem _ _ hb_not).trans (hh.1 hn),
      let ⟨blk', h1, h2⟩ := hh.2; ⟨blk', (dropBlks_blocks_not_mem _ _ hb_not).trans h1, h2⟩⟩⟩

/-- `mono` for the extra record of `DeflatePreW`. -/
theorem dm_xmono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hx : DMExtra prog gEnv m0 m_clean args) : DMExtra prog gEnv m0 m args := by
  refine ⟨hx.zerr, fun sb soff flush dw ha hi sn se ss bs' lvl bv h1 h2 h3 h4 h5 h6 => ?_,
    fun sb soff flush dw ha hi lf hlf => ?_, fun sb soff flush dw ha hi hp0 => ?_,
    fun sb soff flush dw ha hi lvl mt hl hm hc => ?_⟩
  rotate_left
  rotate_left
  rotate_left
  · subst ha
    obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
    injection hargs with e1 _
    rcases hst with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, htc, hinv0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
    have hdw : dw = dw0 := deflateStateInv_unique_de hi (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0)
    subst hdw
    obtain ⟨stblk, hstb, _⟩ := hinv0.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
    obtain ⟨hdblk, hhdb, _⟩ := hinv0.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
    have hT := dm_blk hslot ⟨stblk, hstb⟩
    have hH := dm_blk hslot ⟨hdblk, hhdb⟩
    exact dmM11_congr hT hH (hx.m11 sb soff flush dw rfl hinv0 lvl mt ((readIntField?_congr_block _ hT).symm.trans hl)
      ((readNatField?_congr_block _ hT).symm.trans hm) hc)
  rotate_right
  · subst ha
    obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
    injection hargs with e1 _
    rcases hst with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, htc, hinv0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
    have hdw : dw = dw0 := deflateStateInv_unique_de hi (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0)
    subst hdw
    obtain ⟨stblk, hstb, _⟩ := hinv0.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
    have hT := dm_blk hslot ⟨stblk, hstb⟩
    exact (readField?_congr_block _ hT).trans
      (hx.pendOut sb soff flush dw rfl hinv0 ((readNatField?_congr_block _ hT).symm.trans hp0))
  rotate_left
  · subst ha
    obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
    injection hargs with e1 _
    rcases hst with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, htc, hinv0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
    have hdw : dw = dw0 := deflateStateInv_unique_de hi (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0)
    subst hdw
    obtain ⟨stblk, hstb, _⟩ := hinv0.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
    have hT := dm_blk hslot ⟨stblk, hstb⟩
    exact hx.lastFlushRange sb soff flush dw rfl hinv0 lf ((readIntField?_congr_block _ hT).symm.trans hlf)
  subst ha
  obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  rcases hst with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, htc, hinv0, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
  have hdw : dw = dw0 := deflateStateInv_unique_de hi (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0)
  subst hdw
  obtain ⟨stblk, hstb, _⟩ := hinv0.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  have hT := dm_blk hslot ⟨stblk, hstb⟩
  exact hx.st sb soff flush dw rfl hinv0 sn se ss bs' lvl bv
    ((readNatField?_congr_block _ hT).symm.trans h1) ((readNatField?_congr_block _ hT).symm.trans h2)
    ((readNatField?_congr_block _ hT).symm.trans h3) ((readIntField?_congr_block _ hT).symm.trans h4)
    ((readIntField?_congr_block _ hT).symm.trans h5) ((readIntField?_congr_block _ hT).symm.trans h6)

end Zlib.Proof
