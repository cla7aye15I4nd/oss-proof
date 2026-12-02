import Zlib.Proof.Deflate.Stored.SlideD

/-!
# `deflate_stored` C1 slide end: frame lemmas for `DsTailSlideBEndOk` (`Zlib.Proof.DeflateStoredSlideE`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `DsTailSt` across a state write, a window write and a state write (the stored slide). Was: across a write into the window followed by a write into the `internal_state` block. -/
theorem ds_tailSt_three {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m mA m1 m2 : Mem} {os : OSState}
    {stBid winBid : BlockId} {flush : BitVec 32} {lo0 hi0 lo1 hi1 lo2 hi2 : Nat}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hwinR : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hmutS0 : MemMutRange m mA stBid lo0 hi0) (hmutW : MemMutRange mA m1 winBid lo1 hi1) (hmutS : MemMutRange m1 m2 stBid lo2 hi2)
    (hinv' : ∀ (dw : DeflateWitness) sb soff, stBid = dw.stBid →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hfix : ∀ fld, fld ∈ dsTailFixed →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) :
    DsTailSt prog gEnv m0 os0 mE m2 os stBid flush := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  obtain ⟨_, _, wblk, _, hwin0, hwb, _, _, _, _, _⟩ := ds_inv_win2 hinv
  have ew := Option.some.inj (hwin0.symm.trans hwinR)
  simp only [Val.ptr.injEq, and_true] at ew
  subst ew
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hown : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hownW : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have heq : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → m2.blocks x = m.blocks x :=
    fun x h1 h2 => (hmutS.2.1 x h1).trans ((hmutW.2.1 x h2).trans (hmutS0.2.1 x h1))
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (e ▸ hown)
  have hsbneW : sb ≠ dw.winBid := fun e => hsbo (e ▸ hownW)
  have hsbE := heq sb hsbne hsbneW
  obtain ⟨sblk, hsblk, hsk, hsp, _, _⟩ := hinv.1.2.1
  obtain ⟨sblkA, hsblkA, hmA, _⟩ := hmutS0.2.2 sblk hsblk
  have hsblk1 : m1.blocks dw.stBid = some sblkA := (hmutW.2.1 _ hSW).trans hsblkA
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    hwin', ⟨wb0, hwb0, hwk, hwp, _, _⟩, _⟩
  have ewb : wb0 = wblk := Option.some.inj (hwb0.symm.trans hwb)
  subst wb0
  have hwbA : mA.blocks dw.winBid = some wblk := (hmutS0.2.1 _ (fun e => hSW e.symm)).trans hwb
  have hspA : sblkA.perm = .rw := hmA.2.2.1.trans hsp
  have hskA : sblkA.kind = .heap := hmA.2.2.2.1.trans hsk
  have hz : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have hzN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld => by unfold readNatField?; rw [hz]
  have hnot : ∀ b, b ∉ dw.ownedList → m2.blocks b = m.blocks b :=
    fun b hb => heq b (fun e => hb (e ▸ hown)) (fun e => hb (e ▸ hownW))
  have hinblk : ∀ b, PtrBlock nInE = some b → aInE ≠ 0 → m2.blocks b = m.blocks b := by
    intro b hb hne
    rcases hinE with h0 | ⟨hd, _⟩
    · exact absurd h0 hne
    · exact hnot b (fun hm => hd b hb (Or.inl hm))
  have houtblk : 0 < aOE → ∀ b, PtrBlock nOE = some b → m2.blocks b = m.blocks b :=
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
  have hle' := ds_le_step (ds_le_step (ds_le_step hleE hmutS0 (by rw [hsblk]; rfl) (Or.inr (Or.inl hown)))
    hmutW (by rw [hwbA]; rfl) (Or.inr (Or.inl hownW))) hmutS (by rw [hsblk1]; rfl) (Or.inr (Or.inl hown))
  refine ⟨ds_lib_memMut (ds_lib_memMut (ds_lib_memMut hlib hmutS0 ⟨sblk, hsblk, hsp⟩) hmutW ⟨wblk, hwbA, hwp⟩)
      hmutS ⟨sblkA, hsblk1, hspA⟩, dw, sb, soff,
    nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, rfl,
    hpreE, hstrmE, rniE, raiE, rnoE, raoE, ds_typedCell_congr hsbE htc, hinv' dw sb soff rfl hinv,
    (hz _).trans rni, (hzN _).trans rai, (hz _).trans rno, (hzN _).trans rao, haIle, haOle, hnie,
    fun h1 => ?_, ?_, hnoe, fun h1 => ?_, ?_, fun fld hf => (hfix fld hf).trans (hfz fld hf),
    fun hA => (hacc hA).congr_block hsbE, (hz _).trans hmsg, hpor.trans (ds_por_of_eq hsbE),
    ds_fr_step (ds_fr_step (ds_fr_step hfr hmutS0.2.1 (Or.inr (Or.inl hown))) hmutW.2.1 (Or.inr (Or.inl hownW)))
      hmutS.2.1 (Or.inr (Or.inl hown)),
    ds_stk_step (ds_stk_step (ds_stk_step hstk hmutS0 hsblk hsk) hmutW hwbA hwk) hmutS hsblk1 hskA,
    ds_nhl_step (ds_nhl_step (ds_nhl_step hnl hmutS0 hsblk hsk) hmutW hwbA hwk) hmutS hsblk1 hskA,
    hsbo, hdisjO, hinE, hle',
    ds_errno_congr hErrE (fun _ => heq _ (Ne.symm (ds_errno_ne_owned hlib hinv hown))
      (Ne.symm (ds_errno_ne_owned hlib hinv hownW)))⟩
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

end Zlib.Proof
