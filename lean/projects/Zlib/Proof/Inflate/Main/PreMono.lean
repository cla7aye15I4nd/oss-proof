import Zlib.Proof.Inflate.Main.CtxMk
import Zlib.Proof.Inflate.Main.LoopHead

/-!
# `Zlib.Proof.InflateMainPreMono` — the `pre_mono` framing obligation of `InflatePreG`

`InflatePreG` is preserved by adding fresh stack blocks (all blocks of the clean memory unchanged).
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifpm_rd {m1 m2 : Mem} {p : Val} {n : Nat} (h : Readable m1 p n)
    (hs : ∀ b, (m1.blocks b).isSome = true → m2.blocks b = m1.blocks b) : Readable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, (hs b (by rw [hb]; rfl)).trans hb, hin, hby⟩

private theorem ifpm_wr {m1 m2 : Mem} {p : Val} {n : Nat} (h : Writable m1 p n)
    (hs : ∀ b, (m1.blocks b).isSome = true → m2.blocks b = m1.blocks b) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := h
  exact ⟨b, off, blk, hp, (hs b (by rw [hb]; rfl)).trans hb, hperm, hin⟩

theorem ifpm_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId)
    (_h1 : m_clean.nextBlock ≤ m.nextBlock)
    (h2 : ∀ b ∈ bs, m_clean.blocks b = none)
    (h3 : ∀ b, b ∉ bs → m.blocks b = m_clean.blocks b)
    (_h4 : ∀ b ∈ bs, b < m.nextBlock)
    (_h5 : ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack)
    (hpre : InflatePreG prog gEnv m0 os0 m_clean os args) : InflatePreG prog gEnv m0 os0 m os args := by
  have hs : ∀ b, (m_clean.blocks b).isSome = true → m.blocks b = m_clean.blocks b := by
    intro b hb
    refine h3 b (fun hm => ?_)
    rw [h2 b hm] at hb; cases hb
  obtain ⟨hlib, sp, fl, hargs, hcase⟩ := hpre
  refine ⟨libGlobalsOk_of_regSlotExt bs h2 h3 hlib, sp, fl, hargs, ?_⟩
  rcases hcase with h0 | ⟨sb, soff, iw, nextIn, nextOut, availIn, availOut, rfl, htc, hinv, hti, hto,
    hsbno, hfresh, hsbm0, hsberr, hnin, hain, hnout, haout, hinb, houtb, hio, hout0, hheadAll, hheadLast⟩
  · exact Or.inl h0
  have hsbS : (m_clean.blocks sb).isSome = true := by
    rcases htc with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj; rw [hsb0]; rfl
  have hsb : m.blocks sb = m_clean.blocks sb := hs sb hsbS
  have Fs : ∀ fld, readField? prog.tags m (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m_clean (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb
  have hinv' : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw := by
    refine InflateStateInv.congr_blocks rfl (fun b hb' => ?_) ⟨Fs _, Fs _, Fs _, Fs _⟩
      (fun b blk hb' _ _ => hs b (by rw [hb']; rfl)) hinv
    obtain ⟨blk, hblk, _⟩ := hinv.owned_heap b hb'
    exact hs b (by rw [hblk]; rfl)
  have hstS : (m_clean.blocks iw.stBid).isSome = true := by
    obtain ⟨stblk, hstb, _⟩ := hinv.1; rw [hstb]; rfl
  have Ss : ∀ fld, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld =
      readField? prog.tags m_clean (.ptr iw.stBid 0) "inflate_state" fld := fun _ =>
    readField?_congr_block _ (hs _ hstS)
  have SNs : ∀ fld, readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" fld =
      readNatField? prog.tags m_clean (.ptr iw.stBid 0) "inflate_state" fld := fun _ =>
    readNatField?_congr_block _ (hs _ hstS)
  refine Or.inr ⟨sb, soff, iw, nextIn, nextOut, availIn, availOut, rfl,
    Zlib.Proof.Infback.TypedCell.congr_block hsb htc, hinv', ?_, ?_, hsbno, hfresh, hsbm0, hsberr,
    (Fs _).trans hnin, (readNatField?_congr_block _ hsb).trans hain, (Fs _).trans hnout,
    (readNatField?_congr_block _ hsb).trans haout, ?_, ?_, hio, ?_, ?_, ?_⟩
  · obtain ⟨ti, h⟩ := hti; exact ⟨ti, (readNatField?_congr_block _ hsb).trans h⟩
  · obtain ⟨to_, h⟩ := hto; exact ⟨to_, (readNatField?_congr_block _ hsb).trans h⟩
  · rcases hinb with h | ⟨hr, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨ifpm_rd hr hs, hd⟩
  · rcases houtb with h | ⟨hw, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨ifpm_wr hw hs, hd⟩
  · intro hn hz ws hws
    rcases hout0 hn hz ws ((SNs _).symm.trans hws) with h | h
    · exact Or.inl h
    · exact Or.inr (ifpm_rd h hs)
  · intro hd hhd
    have hc := hheadAll hd ((Ss _).symm.trans hhd)
    have hblk := ifc_headBlks hc
    refine IfHeadContract.congr hc (fun b hb => ?_) (fun hnn fl len elen hmd hfl hfb hln hel => ?_)
    · obtain ⟨⟨blk, hb0, _⟩, _⟩ := hblk b hb
      exact hs b (by rw [hb0]; rfl)
    · rcases hc with hn | ⟨_, _, _, _, hx⟩
      · exact absurd hn hnn
      · refine hx fl len elen ((SNs _).symm.trans hmd) ((Ss _).symm.trans hfl) hfb
          ((SNs _).symm.trans hln) ?_
        cases hh : hd with
        | ptr hb ho =>
          rw [hh] at hel hblk
          have hhb := (hblk hb (Or.inl rfl)).1
          obtain ⟨blk, hb0, _⟩ := hhb
          rw [← readNatField?_congr_block _ (hs hb (by rw [hb0]; rfl))]; exact hel
        | _ => rw [hh] at hel; simp [readNatField?, readField?] at hel
  · intro hmd
    unfold readIntField?
    rw [Ss]
    exact hheadLast ((SNs _).symm.trans hmd)

end Zlib.Proof.InflateMain
