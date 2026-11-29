import Zlib.Proof.DeflateMainSpec
import Zlib.Proof.DeflateApiBase
import Zlib.Proof.DeflateInitEndSafe

/-!
# `deflate()` — framing obligations (`Zlib.Proof.DeflateMainFrame`)

`frozenDeflatePost_ext` (the `ext` field of `DeflateMainFrame`): `FrozenDeflatePost` is invariant under
replacing the final memory by one with the same blocks.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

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

theorem frozenDeflatePost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflatePost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflatePost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hos, hlib, strm, flush, r, hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strm, flush, r, hargs, hret, ?_⟩,
    strm1, mr, mb, hhd, heff.post_ext hle hblks, hnull, fun sb soff dw nO aO aO' hp hinv hno hao hao' =>
      hfoot sb soff dw nO aO aO' hp hinv hno hao (by subst hp; rw [← readNatField?_congr_block _ (hblks sb)]; exact hao')⟩
  rcases hor with ⟨h1, h2, hmu⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, rfl, hinv, hinv',
    hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, hpor, hfp, hspp, hnhl⟩
  · exact Or.inl ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩
  have hS := hblks sb
  have hT := hblks dw.stBid
  refine Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, rfl, hinv,
    Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv',
    fun ha => StreamAccumulatorsInit.congr_block hS (hacc ha), hwrap, hgz,
    (readField?_congr_block _ hT).trans hgz',
    fun hw => (hwr' hw).imp fun w ⟨a, b⟩ => ⟨(readIntField?_congr_block _ hT).trans a, b⟩,
    hni, hai, hno, hao, (readField?_congr_block _ hS).trans hni', (readNatField?_congr_block _ hS).trans hai',
    (readField?_congr_block _ hS).trans hno', (readNatField?_congr_block _ hS).trans hao', hle1, hle2, h19,
    fun hl => (h20 hl).imp fun ib ⟨ioff, a, b, c⟩ => ⟨ioff, a, b, c.imp id (dm_readable_congr hblks)⟩,
    h21,
    fun hl => (h22 hl).imp fun ob ⟨ooff, a, b, c, d, e⟩ =>
      ⟨ooff, a, b, dm_readable_congr hblks c, PreservesOutsideRange.congr_blocks_right hblks d,
        e.imp id (dm_writable_congr hblks)⟩,
    h23, h24, ?_, h26, ?_,
    PreservesOutsideRange.congr_blocks_right hblks hpor, FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hspp, NoHeapLeak.congr_blocks_right hblks hnhl.1,
    hnhl.2.congr_block (hblks _)⟩
  · rw [dm_tuple_congr hT]; exact h25
  · intro msg0 hm hok
    obtain ⟨msg', hm', hok'⟩ := h27 msg0 hm hok
    refine ⟨msg', (readField?_congr_block _ hS).trans hm', hok'.imp id ?_⟩
    rintro ⟨mb', mblk', e, hb', hk, hp, hc⟩
    exact ⟨mb', mblk', e, (hblks mb').trans hb', hk, hp, dm_cstring_congr hblks hc⟩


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

/-- `heff` field of `DeflateMainFrame`. -/
theorem dm_heff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflatePost prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  obtain ⟨⟨_, _, strm, flush, r, hargs, _, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩ := hpo
  obtain ⟨_, sp, fl, rfl, hst⟩ := hpre
  injection hargs with e1 _; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  refine ⟨mr, mb, _, _, heff, fun x hx => ?_⟩
  rcases hst with rfl | ⟨sb, soff, dw, nI, nO, aI, aO, owned, hd, rfl, htc, hinv, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hno, hao, _, hwro, _⟩
  · obtain ⟨h1, h2⟩ := hnull rfl
    exact ⟨by rw [h1]; intro ht; rcases ht with ⟨_, h, _⟩; simp at h, h2 x⟩
  obtain ⟨_, _, sblk, hpt, hsb, _⟩ := htc; cases hpt
  have hsbm := dm_blk hslot ⟨sblk, hsb⟩
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, _, _, _, aO', _, _, hpt', _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hao', _⟩
  · cases hbad
  injection hpt' with e1 e2; subst e1 e2
  have hf := hfoot sb soff dw nO aO aO' rfl (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv)
    ((readField?_congr_block _ hsbm).trans hno) ((readNatField?_congr_block _ hsbm).trans hao) hao'
  have hnx : ∀ b, b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b) → x ≠ b := by
    rintro b (rfl | hb | ⟨hlt, hpb⟩) rfl
    · exact hslot.not_mem_of_some hsb hx
    · obtain ⟨blk, hblk, _⟩ := hinv.owned_heap x hb; exact hslot.not_mem_of_some hblk hx
    · rcases hwro with h0 | ⟨⟨b2, off2, blk2, rfl, hb2, _⟩, _⟩
      · omega
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hb2 hx
  exact ⟨fun ht => hnx x (hf x (Or.inl ht)) rfl, fun hm => hnx x (hf x (Or.inr hm)) rfl⟩


/-- `mono` field of `DeflateMainFrame`. -/
theorem dm_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args) :
    DeflatePre prog gEnv m0 os0 m os args := by
  obtain ⟨hlib, sp, fl, rfl, hst⟩ := hpre
  refine ⟨hslot.libGlobalsOk hlib, sp, fl, rfl, hst.imp id ?_⟩
  rintro ⟨sb, soff, dw, nI, nO, aI, aO, owned, hd, rfl, htc, hinv, ⟨ti, hti⟩, ⟨to_, hto⟩, ⟨dt, hdt⟩, hown,
    hgz, hhr, hgzc, hsbo, hfr, hm0, hne, hni, hai, hno, hao, hrdi, hwro, hpb⟩
  obtain ⟨_, _, sblk, hpt, hsb, _⟩ := htc; cases hpt
  have hS := dm_blk hslot ⟨sblk, hsb⟩
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  have hT := dm_blk hslot ⟨stblk, hstb⟩
  have hHeq : hd = .null ∨ ∃ hb hoff, hd = .ptr hb hoff ∧ m.blocks hb = m_clean.blocks hb := by
    rcases hhr with rfl | ⟨⟨hb, hoff, hblk, rfl, hbb, _⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, hoff, rfl, dm_blk hslot ⟨hblk, hbb⟩⟩
  refine ⟨sb, soff, dw, nI, nO, aI, aO, owned, hd, rfl, dm_typedcell_slot hslot ⟨sb, soff, sblk, rfl, hsb, ‹_›⟩,
    DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv,
    ⟨ti, (readNatField?_congr_block _ hS).trans hti⟩, ⟨to_, (readNatField?_congr_block _ hS).trans hto⟩,
    ⟨dt, (readIntField?_congr_block _ hS).trans hdt⟩, hown, (readField?_congr_block _ hT).trans hgz, ?_, ?_,
    hsbo, hfr, hm0, hne, (readField?_congr_block _ hS).trans hni, (readNatField?_congr_block _ hS).trans hai,
    (readField?_congr_block _ hS).trans hno, (readNatField?_congr_block _ hS).trans hao,
    hrdi.imp id (fun ⟨a, b⟩ => ⟨dm_readable_slot hslot a, b⟩),
    hwro.imp id (fun ⟨a, b⟩ => ⟨dm_writable_slot hslot a, b⟩), hpb.1, hpb.2.congr_block hT⟩
  · rcases hhr with h0 | ⟨htc', hdj, ⟨v1, h1⟩, ⟨v2, h2⟩, ⟨v3, h3⟩, ⟨v4, h4⟩, ⟨ep, elen, h5, h6, h7⟩,
      ⟨np, h8, h9, h10⟩, ⟨cp, h11, h12, h13⟩⟩
    · exact Or.inl h0
    rcases hHeq with rfl | ⟨hb, hoff, rfl, hH⟩
    · exact Or.inl rfl
    refine Or.inr ⟨dm_typedcell_slot hslot htc', hdj, ⟨v1, (readField?_congr_block _ hH).trans h1⟩,
      ⟨v2, (readField?_congr_block _ hH).trans h2⟩, ⟨v3, (readField?_congr_block _ hH).trans h3⟩,
      ⟨v4, (readField?_congr_block _ hH).trans h4⟩,
      ⟨ep, elen, (readField?_congr_block _ hH).trans h5, (readNatField?_congr_block _ hH).trans h6,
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
    obtain ⟨e1, e2, e3⟩ := hd3 status gzidx ((readIntField?_congr_block _ hT).symm.trans hs)
      ((readNatField?_congr_block _ hT).symm.trans hg)
    refine ⟨fun h69 elen he => e1 h69 elen ((readNatField?_congr_block _ hH).symm.trans he),
      fun h73 np nb noff nlen hnp hpt hsl => ?_, fun h91 cp cb coff clen hcp hpt hsl => ?_⟩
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

/-- `drop` field of `DeflateMainFrame`. -/
theorem dm_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflatePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflatePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨hlib_c, sp, fl, rfl, hst⟩ := hpre
  obtain ⟨⟨hos, hlib_a, strm, flush, r, hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩ := hpo
  injection hargs with e1 e2; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
  have hdrop : ∀ b, b ∉ bs → (dropBlks m_after bs).blocks b = m_after.blocks b :=
    fun b hb => dropBlks_blocks_not_mem m_after bs hb
  rcases hst with rfl | ⟨sb, soff, dw0, nI0, nO0, aI0, aO0, owned, hd, rfl, htc, hinv0, _, _, _, _, _, _, _,
      _, _, _, _, hni0, hai0, hno0, hao0, hrdi, hwro, _⟩
  · -- `strm = NULL`
    rcases hor with ⟨_, h2, hmu⟩ | ⟨sb', _, _, _, _, _, _, _, _, _, _, _, _, hbad, _⟩
    · refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, _, flush, r, congrArg (List.cons _) e2, hret, Or.inl ⟨rfl, h2, ?_⟩⟩,
        _, mr, mb, rfl, heff_d, hnull, fun _ _ _ _ _ _ hp => by cases hp⟩
      refine ⟨Nat.le_trans hslot.next_le (by rw [dropBlks_nextBlock]; exact hmu.1), fun b => ?_⟩
      by_cases hb : b ∈ bs
      · rw [dropBlks_blocks_mem _ _ hb, hslot.abs_clean b hb]
      · rw [hdrop b hb, hmu.2 b, hslot.agree b hb]
    · cases hbad
  obtain ⟨_, _, sblk, hpt, hsb, _⟩ := htc; cases hpt
  have hsbn := hslot.not_mem_of_some hsb
  have hS : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsbn
  have hSd := hdrop sb hsbn
  have hinvm := DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0
  have hnot_own : ∀ b ∈ dw0.ownedList, b ∉ bs := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap b hb; exact hslot.not_mem_of_some hblk
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, hpt, hinv, hinv',
    hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, hpor, hfp, hspp, hnhl⟩
  · cases hbad
  injection hpt with e1 e2; subst e1 e2
  have hdw : dw = dw0 := deflateStateInv_unique_de hinv hinvm
  subst hdw
  have hT : m.blocks dw.stBid = m_clean.blocks dw.stBid :=
    hslot.agree _ (hnot_own _ (by simp [DeflateWitness.ownedList]))
  have hTd := hdrop dw.stBid (hnot_own _ (by simp [DeflateWitness.ownedList]))
  have hfoot' := hfoot sb soff dw nO aO aO' rfl hinv hno hao hao'
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, _, flush, r, congrArg (List.cons _) e2, hret, Or.inr ⟨sb, soff, dw, nI, nI',
    nO, nO', aI, aI', aO, aO', wrap0, hd0, rfl, hinv0,
    Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk hsbn hinv',
    fun ha => StreamAccumulatorsInit.congr_block hSd (hacc (StreamAccumulatorsInit.congr_block hS ha)),
    (readIntField?_congr_block _ hT).symm.trans hwrap, (readField?_congr_block _ hT).symm.trans hgz,
    (readField?_congr_block _ hTd).trans hgz',
    fun hw => (hwr' hw).imp fun w ⟨a, b⟩ => ⟨(readIntField?_congr_block _ hTd).trans a, b⟩,
    (readField?_congr_block _ hS).symm.trans hni, (readNatField?_congr_block _ hS).symm.trans hai,
    (readField?_congr_block _ hS).symm.trans hno, (readNatField?_congr_block _ hS).symm.trans hao,
    (readField?_congr_block _ hSd).trans hni', (readNatField?_congr_block _ hSd).trans hai',
    (readField?_congr_block _ hSd).trans hno', (readNatField?_congr_block _ hSd).trans hao',
    hle1, hle2, h19, ?_, h21, ?_, h23, h24, ?_, ?_, ?_,
    hslot.drop_preservesOutsideRange hsbn hpor,
    LocalEffect.to_framePreserved heff_d (fun b _ hna => ⟨fun ht => hna (hfoot' b (Or.inl ht)),
      fun hm => hna (hfoot' b (Or.inr hm)), id⟩) (fun _ _ _ h => h.elim),
    dm_spp_drop hslot hspp,
    hslot.drop_noHeapLeak hnhl.1, hnhl.2.congr_block hTd⟩⟩, _, mr, mb, rfl, heff_d, hnull, ?_⟩
  · intro hl
    obtain ⟨ib, ioff, a, b, c⟩ := h20 hl
    refine ⟨ib, ioff, a, b, c.imp id fun hr => ?_⟩
    have eI : nI = nI0 := Option.some.inj ((hni.symm.trans (readField?_congr_block _ hS)).trans hni0)
    have eA : aI = aI0 := Option.some.inj ((hai.symm.trans (readNatField?_congr_block _ hS)).trans hai0)
    subst eI eA
    rcases hrdi with h0 | ⟨⟨b0, o0, blk0, hp0, hb0, _⟩, _⟩
    · omega
    rw [a] at hp0; injection hp0 with e3 _; subst e3
    obtain ⟨b5, o5, blk5, hp5, hb5, hin5, hc5⟩ := hr
    rw [b] at hp5; injection hp5 with e5 e6; subst e5 e6
    exact ⟨_, _, blk5, b, (hdrop _ (hslot.not_mem_of_some hb0)).trans hb5, hin5, hc5⟩
  · intro hl
    obtain ⟨ob, ooff, a, b, c, d, e⟩ := h22 hl
    have eO : nO = nO0 := Option.some.inj ((hno.symm.trans (readField?_congr_block _ hS)).trans hno0)
    have eA : aO = aO0 := Option.some.inj ((hao.symm.trans (readNatField?_congr_block _ hS)).trans hao0)
    subst eO eA
    have hob : ob ∉ bs := by
      rcases hwro with h0 | ⟨⟨b0, o0, blk0, hp0, hb0, _⟩, _⟩
      · omega
      rw [a] at hp0; injection hp0 with e3 _; subst e3; exact hslot.not_mem_of_some hb0
    refine ⟨ob, ooff, a, b, ?_, hslot.drop_preservesOutsideRange hob d, e.imp id fun hw => ?_⟩
    · obtain ⟨b5, o5, blk5, hp5, hb5, hin5, hc5⟩ := c
      rw [a] at hp5; injection hp5 with e5 e6; subst e5 e6
      exact ⟨_, _, blk5, a, (hdrop _ hob).trans hb5, hin5, hc5⟩
    · obtain ⟨b5, o5, blk5, hp5, hb5, hp6, hin5⟩ := hw
      rw [b] at hp5; injection hp5 with e5 e6; subst e5 e6
      exact ⟨_, _, blk5, b, (hdrop _ hob).trans hb5, hp6, hin5⟩
  · rw [dm_tuple_congr hTd, ← dm_tuple_congr (m2 := m) (m1 := m_clean) hT]; exact h25
  · intro a b c d e f g
    exact h26 a b c d e f (g.imp id fun hs => by rwa [readIntField?_congr_block _ hT])
  · intro msg0 hm hok
    have hm' := (readField?_congr_block _ hS).trans hm
    have hok' : msg0 = .null ∨ ∃ mb0 mblk0, msg0 = .ptr mb0 0 ∧ m.blocks mb0 = some mblk0 ∧
        mblk0.kind = .global ∧ mblk0.perm = .ro ∧ CString m msg0 := by
      rcases hok with h0 | ⟨mb0, mblk0, e, hb, hk, hp, ⟨b1, o1, l1, e1, hs1⟩⟩
      · exact Or.inl h0
      · exact Or.inr ⟨mb0, mblk0, e, hslot.blocks_eq_of_some hb, hk, hp, b1, o1, l1, e1, dm_strlen_slot hslot hs1⟩
    obtain ⟨msg', hmsg', hok2⟩ := h27 msg0 hm' hok'
    refine ⟨msg', (readField?_congr_block _ hSd).trans hmsg', hok2.imp id ?_⟩
    rintro ⟨mb', mblk', e, hb', hk, hp, ⟨b1, o1, l1, e1, hs1⟩⟩
    have hmbn : mb' ∉ bs := by
      intro hmem
      obtain ⟨sblk2, hsb2, hsk2⟩ := hslot.is_stack mb' hmem
      have := hstk mb' hmem sblk2 hsb2 hsk2
      rw [this] at hb'; cases hb'; rw [hsk2] at hk; cases hk
    refine ⟨mb', mblk', e, (hdrop _ hmbn).trans hb', hk, hp, b1, o1, l1, e1, ?_⟩
    rw [e] at e1; injection e1 with e2 e3; subst e2 e3
    unfold Mem.strlenAt at hs1 ⊢; rw [hdrop _ hmbn]; exact hs1
  · intro sb2 soff2 dw2 nO2 aO2 aO2' hp2 hinv2 hno2 hao2 hao2' b hb
    injection hp2 with e1 e2; subst e1 e2
    exact hfoot sb soff dw2 nO2 aO2 aO2' rfl (DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv2)
      ((readField?_congr_block _ hS).trans hno2) ((readNatField?_congr_block _ hS).trans hao2)
      ((readNatField?_congr_block _ hSd).symm.trans hao2') b hb


/-- `DeflateMainFrame` is proved. -/
theorem dm_frame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : DeflateMainFrame prog gEnv m0 os0 :=
  ⟨dm_heff, frozenDeflatePost_ext, dm_mono, dm_drop⟩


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
