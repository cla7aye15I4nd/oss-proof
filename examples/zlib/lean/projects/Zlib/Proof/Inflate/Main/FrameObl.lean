import Zlib.Proof.Inflate.Main.PreMono

/-!
# `Zlib.Proof.InflateMainFrameObl` — the `post_ext` framing obligation of `FrozenInflatePostLG`
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

theorem ifo_rd {m1 m2 : Mem} {p : Val} {n : Nat} (hE : ∀ b, m2.blocks b = m1.blocks b)
    (h : Readable m1 p n) : Readable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (hE b).trans hb, hin, hby⟩

theorem ifo_wr {m1 m2 : Mem} {p : Val} {n : Nat} (hE : ∀ b, m2.blocks b = m1.blocks b)
    (h : Writable m1 p n) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  exact ⟨b, off, blk, hp, (hE b).trans hb, hperm, hin⟩

theorem ifo_cs {m1 m2 : Mem} {p : Val} (hE : ∀ b, m2.blocks b = m1.blocks b)
    (h : CString m1 p) : CString m2 p := by
  obtain ⟨b, off, len, hp, hl⟩ := h
  exact ⟨b, off, len, hp, strlenAt_congr_block (hE b) hl⟩

theorem ifo_por {m m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hE : ∀ b, m2.blocks b = m1.blocks b) (h : PreservesOutsideRange m m1 b off len) :
    PreservesOutsideRange m m2 b off len := by
  obtain ⟨hm, hr⟩ := h
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · obtain ⟨blk', hb', hrest⟩ := hm blk hb; exact ⟨blk', (hE b).trans hb', hrest⟩
  · obtain ⟨blk', hb', hrest⟩ := hr blk hb; exact ⟨blk', (hE b).trans hb', hrest⟩

theorem ifpm_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ m0' os0' args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      FrozenInflatePostLG prog gEnv m0 os0 m0' os0' args rv m1 os' →
      FrozenInflatePostLG prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  intro m os args rv m1 m2 os' hle hE ⟨⟨⟨hos, hlib, sp, fl, r, hargs, hret, hor⟩,
    sp2, mr, mb, al, hsp2, heff, hnull, hall, hErr⟩, hmsg⟩
  have Rf : ∀ b off st fld, readField? prog.tags m2 (.ptr b off) st fld =
      readField? prog.tags m1 (.ptr b off) st fld := fun _ _ _ _ => readField?_congr_block _ (hE _)
  have Rn : ∀ b off st fld, readNatField? prog.tags m2 (.ptr b off) st fld =
      readNatField? prog.tags m1 (.ptr b off) st fld := fun _ _ _ _ => readNatField?_congr_block _ (hE _)
  refine ⟨⟨⟨hos, LibGlobalsOk.congr_blocks hE hlib, sp, fl, r, hargs, hret, ?_⟩,
    sp2, mr, mb, al, hsp2, heff.post_ext hle hE, hnull, ?_, fun h0 => (hErr h0).congr (hE _)⟩, ?_⟩
  · rcases hor with ⟨h1, h2, hmu⟩ | ⟨sb, soff, iw, iw', nI, nI', nO, nO', aI, aI', aO, aO', rfl,
      hinv, hinv', ⟨ti, hti⟩, ⟨to_, hto⟩, hacc, hhd, hst, hwin, c10, c11, c12, c13, c14, c15, c16, c17,
      c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩
    · exact Or.inl ⟨h1, h2, ⟨Nat.le_trans hmu.1 hle, fun b => (hE b).trans (hmu.2 b)⟩⟩
    refine Or.inr ⟨sb, soff, iw, iw', nI, nI', nO, nO', aI, aI', aO, aO', rfl, hinv,
      InflateStateInv.congr_all_blocks hE hinv', ⟨ti, (Rn _ _ _ _).trans hti⟩,
      ⟨to_, (Rn _ _ _ _).trans hto⟩,
      fun ha => StreamAccumulatorsInit.congr_block (hE sb) (hacc ha), (Rf _ _ _ _).trans hhd, hst, hwin,
      c10, c11, c12, c13, (Rf _ _ _ _).trans c14, (Rn _ _ _ _).trans c15, (Rf _ _ _ _).trans c16,
      (Rn _ _ _ _).trans c17, c18, c19, c20, ?_, c22, ?_, c24, c25, c26, ?_, ifo_por hE c28, ?_, ?_, ?_⟩
    · intro hlt
      obtain ⟨ib, ioff, h1, h2, h3⟩ := c21 hlt
      exact ⟨ib, ioff, h1, h2, h3.imp id (ifo_rd hE)⟩
    · intro hlt
      obtain ⟨ob, ooff, h1, h2, h3, h4, h5⟩ := c23 hlt
      exact ⟨ob, ooff, h1, h2, ifo_rd hE h3, ifo_por hE h4, h5.imp id (ifo_wr hE)⟩
    · intro msg0 h0 h1
      obtain ⟨msg', h2, h3⟩ := c27 msg0 h0 h1
      refine ⟨msg', (Rf _ _ _ _).trans h2, h3.imp id ?_⟩
      rintro ⟨mb', mblk', e1, e2, e3, e4, e5⟩
      exact ⟨mb', mblk', e1, (hE mb').trans e2, e3, e4, ifo_cs hE e5⟩
    · exact ⟨fun b hs hna => (hE b).trans (c29.1 b hs hna),
        fun b blk hn hs hna => c29.2 b blk hn ((hE b).symm.trans hs) hna⟩
    · refine ⟨Nat.le_trans c30.1 hle, fun b blk hb hk => ?_⟩
      obtain ⟨h1, blk', h2, h3⟩ := c30.2 b blk hb hk
      exact ⟨fun hn => (hE b).trans (h1 hn), blk', (hE b).trans h2, h3⟩
    · exact ⟨fun b blk hb hk => c31.1 b blk ((hE b).symm.trans hb) hk,
        fun ha hw => by rw [readNatField?_congr_block _ (hE _)]; exact c31.2 ha hw⟩
  · intro sb soff iw nO aO aO' h1 h2 h3 h4 h5
    obtain ⟨t1, t2⟩ := hall sb soff iw nO aO aO' h1 h2 h3 h4 (by subst h1; rw [← Rn]; exact h5)
    refine ⟨t1, fun b hb => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, iw', hi, hw⟩ := t2 b hb
    subst h1
    exact ⟨a1, a2, a3, a4, a5, iw', InflateStateInv.congr_all_blocks hE hi, hw⟩
  · intro sb soff msg' hh h0
    rcases hmsg sb soff msg' hh ((Rf _ _ _ _).symm.trans h0) with h1 | ⟨mb', mblk', e1, e2, e3, e4, e5, e6⟩
    · exact Or.inl h1
    · exact Or.inr ⟨mb', mblk', e1, e2, (hE mb').trans e3, e4, e5, ifo_cs hE e6⟩

end Zlib.Proof.InflateMain
