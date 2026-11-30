import Zlib.Proof.Deflate.Stored.EmitA

/-!
# `deflate_stored` final block: `DsTailSt` across a step inside the owned blocks (`Zlib.Proof.DeflateStoredEmitB`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `DsTailSt` across a step whose footprint lies in the owned blocks (e.g. `_tr_stored_block`). -/
theorem ds_tailSt_own {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m m1 : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec 32}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hstep : ∀ (dw : DeflateWitness) sb soff, stBid = dw.stBid →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw ∧
      (∃ mr mb, LocalEffect m m1 os os mr mb (fun _ => False) (fun _ => False)) ∧
      (∀ b, b ∉ dw.ownedList → (m.blocks b).isSome = true → m1.blocks b = m.blocks b))
    (hfix : ∀ fld, fld ∈ dsTailFixed →
      readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) :
    DsTailSt prog gEnv m0 os0 mE m1 os stBid flush := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  obtain ⟨hinv1, ⟨mr1, mb1, hle1⟩, hkeep⟩ := hstep dw sb soff rfl hinv
  have hsbS : (m.blocks sb).isSome = true := by
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsbE : m1.blocks sb = m.blocks sb := hkeep sb hsbo hsbS
  have hz : ∀ fld, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have hzN : ∀ fld, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld => by unfold readNatField?; rw [hz]
  have hinblk : ∀ b, PtrBlock nInE = some b → aInE ≠ 0 → (m.blocks b).isSome = true → m1.blocks b = m.blocks b := by
    intro b hb hne hs
    rcases hinE with h0 | ⟨hd, _⟩
    · exact absurd h0 hne
    · exact hkeep b (fun hm => hd b hb (Or.inl hm)) hs
  have houtblk : 0 < aOE → ∀ b, PtrBlock nOE = some b → (m.blocks b).isSome = true → m1.blocks b = m.blocks b :=
    fun hpos b hb hs => hkeep b (fun hm => (ds_or0 hdisjO hpos) b hb (Or.inl hm)) hs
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
  have hsoff : 0 ≤ soff.toInt := by
    obtain ⟨_, _, blkT, hpT, _, _, hinT, _⟩ := htc
    cases hpT
    exact (inBounds_iff.mp hinT).1
  obtain ⟨mr, mb, hle0, hsub⟩ := hleE
  have hfoot : PreservesOutsideRange mE m1 sb soff 112 ∧
      FramePreserved mE m1 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
      StackPostPreserved mE m1 (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
      NoHeapLeak mE m1 (fun _ => False) ∧
      ∃ mr mb, LocalEffect mE m1 os os mr mb (fun _ => False) (fun _ => False) ∧
        (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) := by
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · have c5 : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
        ds_canon_of_sub hle0 (fun b h => (hsub b h).elim Or.inl
          (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hpor
      have cr : DsCanon m m1 os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
        ds_canon hle1 (fun x hs _ h2 => hkeep x (fun hm => h2 (Or.inl hm)) hs) (ds_por_of_eq hsbE)
      exact ds_foot (ds_canon_trans c5 cr) hinv1 hsoff hsbo (fun hh => (ds_or0 hdisjO (by omega)) sb hh (Or.inr rfl)) hlt
    · have c5 : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList) :=
        ds_canon_of_sub hle0 (fun b h => (hsub b h).elim Or.inl
          (fun h' => Or.inr (h'.elim id (fun hp => absurd hp.1 (by omega))))) hpor
      have cr : DsCanon m m1 os sb soff (fun b => b ∈ dw.ownedList) :=
        ds_canon hle1 (fun x hs _ h2 => hkeep x h2 hs) (ds_por_of_eq hsbE)
      exact ds_foot_own (ds_canon_trans c5 cr) hinv1 hsoff hsbo
  refine ⟨hlib1, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, rfl,
    hpreE, hstrmE, rniE, raiE, rnoE, raoE, ds_typedCell_congr hsbE htc, hinv1,
    (hz _).trans rni, (hzN _).trans rai, (hz _).trans rno, (hzN _).trans rao, haIle, haOle, hnie,
    fun h1 => ?_, ?_, hnoe, fun h1 => ?_, ?_, fun fld hf => (hfix fld hf).trans (hfz fld hf),
    fun hA => (hacc hA).congr_block hsbE, (hz _).trans hmsg, hfoot.1, hfoot.2.1, hfoot.2.2.1, hfoot.2.2.2.1,
    hsbo, hdisjO, hinE, hfoot.2.2.2.2,
    ds_errno_congr hErrE (fun hs => hkeep _ (fun hm => ds_errno_ne_owned hlib hinv hm rfl) hs)⟩
  · obtain ⟨ib, ioff, f1, f2, f3⟩ := hnil h1
    have hs : (m.blocks ib).isSome = true := by
      rw [f3]
      obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, nIE, nOE', aIE, aOE', hargsE, hspE, hstrmPE, _, _, _, hinvE, _,
        _, _, _, _, _, _, _, _, _, r_niE, r_aiE, _, _, _, _, _, hin_orE, _, _⟩, _⟩, _⟩ := hpreE
      subst hstrmPE hspE
      have eE : dwE.stBid = dw.stBid := by
        have := (List.cons.inj hargsE).1
        simp only [Val.ptr.injEq, and_true] at this
        exact this.symm
      have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eE]; exact hstrmE))
      simp only [Val.ptr.injEq] at esE
      obtain ⟨esE1, esE2⟩ := esE
      subst sbE soffE
      have ee1 := Option.some.inj (r_niE.symm.trans rniE)
      have ee2 := Option.some.inj (r_aiE.symm.trans raiE)
      subst nIE aIE
      rcases hin_orE with hE0 | ⟨hrdE, _⟩
      · omega
      obtain ⟨_, _, blkE, hpE, hbE, _⟩ := hrdE
      rw [f1] at hpE; simp only [Val.ptr.injEq] at hpE; obtain ⟨rfl, rfl⟩ := hpE
      rw [hbE]; rfl
    exact ⟨ib, ioff, f1, f2, (hinblk ib (by rw [f1]; rfl) (by omega) hs).trans f3⟩
  · rcases hrdi with h0 | hr
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    right
    obtain ⟨b, off, blk, rfl, hb, hrest⟩ := hr
    exact readable_congr_block (hinblk b (hblkI b rfl) (by omega) (by rw [hb]; rfl)) ⟨b, off, blk, rfl, hb, hrest⟩
  · obtain ⟨ob, ooff, f1, f2, f3, f4⟩ := hnol h1
    have hs : (m.blocks ob).isSome = true := by
      obtain ⟨_, _, blkO, hpO, hbO, _⟩ := f3
      rw [f1] at hpO; simp only [Val.ptr.injEq] at hpO; obtain ⟨rfl, rfl⟩ := hpO; rw [hbO]; rfl
    have hb := houtblk (by omega) ob (by rw [f1]; rfl) hs
    exact ⟨ob, ooff, f1, f2, by rw [f1] at f3 ⊢; exact readable_congr_block hb f3, f4.trans (ds_por_of_eq hb)⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      refine Or.inr (writable_congr_dr (fun b hb => houtblk (by omega) b (hblkO b hb) ?_) hw)
      obtain ⟨_, _, blkW, hpW, hbW, _⟩ := hw
      rw [hpW] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb; rw [hbW]; rfl

end Zlib.Proof
