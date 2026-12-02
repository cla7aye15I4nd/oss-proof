import Zlib.Proof.Deflate.Stored.Tail.Seg

/-!
# `deflate_stored` tail: `DsTailSt` across a write into the `internal_state` block
(`Zlib.Proof.DeflateStoredTailW`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_tailSt_stwrite {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m m' : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec 32} {lo hi : Nat}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush) (hmut : MemMutRange m m' stBid lo hi)
    (hinv' : ∀ (dw : DeflateWitness) sb soff, stBid = dw.stBid →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw)
    (hfix : ∀ fld, fld ∈ dsTailFixed →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) :
    DsTailSt prog gEnv m0 os0 mE m' os stBid flush := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have hown : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have heq : ∀ x, x ≠ dw.stBid → m'.blocks x = m.blocks x := hmut.2.1
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (e ▸ hown)
  have hsbE := heq sb hsbne
  obtain ⟨sblk, hsblk, hsk, hsp, _, _⟩ := hinv.1.2.1
  have hz : ∀ fld, readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have hzN : ∀ fld, readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld => by unfold readNatField?; rw [hz]
  -- blocks outside the owned set are untouched
  have hnot : ∀ b, b ∉ dw.ownedList → m'.blocks b = m.blocks b := fun b hb => heq b (fun e => hb (e ▸ hown))
  have hinblk : ∀ b, PtrBlock nInE = some b → aInE ≠ 0 → m'.blocks b = m.blocks b := by
    intro b hb hne
    rcases hinE with h0 | ⟨hd, _⟩
    · exact absurd h0 hne
    · exact hnot b (fun hm => hd b hb (Or.inl hm))
  have houtblk : 0 < aOE → ∀ b, PtrBlock nOE = some b → m'.blocks b = m.blocks b :=
    fun hpos b hb => hnot b (fun hm => (ds_or0 hdisjO hpos) b hb (Or.inl hm))
  have hblkI : ∀ b, PtrBlock nIn = some b → PtrBlock nInE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aIn aInE with h1 | h1
    · obtain ⟨ib, ioff, f1, f2, _⟩ := hnil h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnie (by omega)]; exact hb
  have hblkO : ∀ b, PtrBlock nOut = some b → PtrBlock nOE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with h1 | h1
    · obtain ⟨ob, ooff, f1, f2, _, _⟩ := hnol h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnoe (by omega)]; exact hb
  -- footprint
  have hle' : ∃ mr mb, LocalEffect mE m' os os mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) := by
    obtain ⟨mr, mb, hle, hsub⟩ := hleE
    have ht := hle.trans (LocalEffect.of_memMutRange (os := os) hmut (by rw [hsblk]; rfl))
    have hf : (fun b => False ∨ (False ∧ (mE.blocks b).isSome = true)) = fun _ => False :=
      funext fun _ => propext ⟨fun h => by simp at h, fun h => h.elim⟩
    rw [hf] at ht
    refine ⟨mr ++ [(dw.stBid, lo, hi)], mb, LocalEffect.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_ ht, ?_⟩
    · rintro b (h | h | ⟨_, h⟩)
      · exact h
      · exact h.elim
      · exact h.elim
    · rintro b (⟨h, _⟩ | h) <;> exact h.elim
    · intro b h
      rcases h with ⟨r, hr, hrb⟩ | h
      · rcases List.mem_append.mp hr with hr | hr
        · exact hsub b (Or.inl ⟨r, hr, hrb⟩)
        · simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact Or.inr (Or.inl hown)
      · exact hsub b (Or.inr h)
  refine ⟨ds_lib_memMut hlib hmut ⟨sblk, hsblk, hsp⟩, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, rfl,
    hpreE, hstrmE, rniE, raiE, rnoE, raoE, ds_typedCell_congr hsbE htc, hinv' dw sb soff rfl hinv,
    (hz _).trans rni, (hzN _).trans rai, (hz _).trans rno, (hzN _).trans rao, haIle, haOle, hnie,
    fun h1 => ?_, ?_, hnoe, fun h1 => ?_, ?_, fun fld hf => (hfix fld hf).trans (hfz fld hf),
    fun hA => (hacc hA).congr_block hsbE, (hz _).trans hmsg, hpor.trans (ds_por_of_eq hsbE), ?_, ?_, ?_,
    hsbo, hdisjO, hinE, hle',
    ds_errno_congr hErrE (fun _ => heq _ (Ne.symm (ds_errno_ne_owned hlib hinv hown)))⟩
  · obtain ⟨ib, ioff, f1, f2, f3⟩ := hnil h1
    exact ⟨ib, ioff, f1, f2, readable_congr_block (hinblk ib (by rw [f1]; rfl) (by omega)) f3⟩
  · rcases hrdi with h0 | hr
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    right
    obtain ⟨b, off, blk, rfl, hb, hrest⟩ := hr
    exact readable_congr_block (hinblk b (hblkI b rfl) (by omega)) ⟨b, off, blk, rfl, hb, hrest⟩
  · obtain ⟨ob, ooff, f1, f2, f3, f4⟩ := hnol h1
    have hb := houtblk (by omega) ob (by rw [f1]; rfl)
    exact ⟨ob, ooff, f1, f2, by rw [f1] at f3 ⊢; exact readable_congr_block hb f3, f4.trans (ds_por_of_eq hb)⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      · exact Or.inr (writable_congr_dr (fun b hb => houtblk (by omega) b (hblkO b hb)) hw)
  · refine ⟨fun b hs hna => ?_, fun b blk h0 h1 hna => ?_⟩
    · have hb : b ≠ dw.stBid := fun e => hna (Or.inr (Or.inl (e ▸ hown)))
      rw [heq b hb]; exact hfr.1 b hs hna
    · have hb : b ≠ dw.stBid := fun e => hna (Or.inr (Or.inl (e ▸ hown)))
      rw [heq b hb] at h1; exact hfr.2 b blk h0 h1 hna
  · refine ⟨Nat.le_trans hstk.1 hmut.1, fun b blk hb hk => ?_⟩
    obtain ⟨h1, blk', hb', hk'⟩ := hstk.2 b blk hb hk
    by_cases hbs : b = dw.stBid
    · subst hbs; rw [hsblk] at hb'; cases hb'; rw [hsk] at hk'; cases hk'
    · rw [heq b hbs]; exact ⟨h1, blk', hb', hk'⟩
  · intro b blk hb hk
    by_cases hbs : b = dw.stBid
    · subst hbs
      exact hnl _ sblk hsblk hsk
    · rw [heq b hbs] at hb; exact hnl b blk hb hk

end Zlib.Proof
