import Zlib.Proof.Inflate.Main.FrameObl

/-!
# `Zlib.Proof.InflateMainFrameObl2` — `post_stack` of `FrozenInflatePostLG`

Every block the post's mutation sets name exists in the clean memory (from `InflatePreG` there), so
the caller's stack blocks `bs` are never mutated.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- Facts of `InflatePreG` at the clean memory for a pointer stream. -/
theorem ifo_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m_clean m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec 32}
    (hpre : InflatePreG prog gEnv m0 os0 m_clean os [.ptr sb soff, .int .i32 flush])
    (hs : ∀ b, (m_clean.blocks b).isSome = true → m.blocks b = m_clean.blocks b) :
    ∃ iw0 nO0 aO0, InflateStateInv prog.tags gEnv m_clean (.ptr sb soff) iw0 ∧
      (m_clean.blocks sb).isSome = true ∧
      readField? prog.tags m_clean (.ptr sb soff) "z_stream_s" "next_out" = some nO0 ∧
      readNatField? prog.tags m_clean (.ptr sb soff) "z_stream_s" "avail_out" = some aO0 ∧
      (0 < aO0 → ∀ b o, nO0 = .ptr b o → (m_clean.blocks b).isSome = true) ∧
      (∀ h b, readField? prog.tags m_clean (.ptr iw0.stBid 0) "inflate_state" "head" = some h →
        IfHeadBlk prog.tags m h b → IfHeadBlk prog.tags m_clean h b ∧ (m_clean.blocks b).isSome = true) ∧
      ∃ nI0 aI0, readField? prog.tags m_clean (.ptr sb soff) "z_stream_s" "next_in" = some nI0 ∧
        readNatField? prog.tags m_clean (.ptr sb soff) "z_stream_s" "avail_in" = some aI0 ∧
        (0 < aI0 → ∀ b o, nI0 = .ptr b o → (m_clean.blocks b).isSome = true) := by
  obtain ⟨_, sp, fl, hargs, hcase⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, _⟩ := hargs
  rcases hcase with h0 | ⟨sb', soff', iw, nextIn, nextOut, availIn, availOut, hpt, htc, hinv, _, _,
    _, _, _, _, hnin, hain, hnout, haout, hinb, houtb, _, _, hheadAll, _⟩
  · cases h0
  cases hpt
  have hsbS : (m_clean.blocks sb).isSome = true := by
    rcases htc with ⟨_, _, sblk0, hinj, hsb0, _⟩; cases hinj; rw [hsb0]; rfl
  refine ⟨iw, nextOut, availOut, hinv, hsbS, hnout, haout, fun hpos b o he => ?_, fun h b hh hb => ?_,
    nextIn, availIn, hnin, hain, fun hpos b o he => ?_⟩
  rotate_right
  · rcases hinb with h0 | ⟨⟨b', o', blk, hp, hb, _⟩, _⟩
    · omega
    · rw [he] at hp; cases hp; rw [hb]; rfl
  · rcases houtb with h0 | ⟨⟨b', o', blk, hp, hb, _⟩, _⟩
    · omega
    · rw [he] at hp; cases hp; rw [hb]; rfl
  · have hc := hheadAll h hh
    have hblk := ifc_headBlks hc
    have hb' : IfHeadBlk prog.tags m_clean h b := by
      rcases hb with hb | ⟨f, hf, p, hrd, hp⟩
      · exact Or.inl hb
      · refine Or.inr ⟨f, hf, p, ?_, hp⟩
        cases hh' : h with
        | ptr hb0 ho =>
          rw [hh'] at hrd
          obtain ⟨⟨blk, hb1, _⟩, _⟩ := hblk hb0 (Or.inl (by rw [hh']; rfl))
          rw [← readField?_congr_block _ (hs hb0 (by rw [hb1]; rfl))]; exact hrd
        | _ => rw [hh'] at hrd; simp [readField?] at hrd
    obtain ⟨⟨blk, hb1, _⟩, _⟩ := hblk b hb'
    exact ⟨hb', by rw [hb1]; rfl⟩

theorem ifpm_post_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      InflatePreG prog gEnv m0 os0 m_clean os args →
      FrozenInflatePostLG prog gEnv m0 os0 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  intro m_clean m m' os os' args rv bs _ h2 h3 _ _ hpre ⟨⟨⟨_, _, sp, fl, r, hargs, _, hor⟩, _⟩, _⟩
  have hs : ∀ b, (m_clean.blocks b).isSome = true → m.blocks b = m_clean.blocks b := by
    intro b hb; refine h3 b (fun hm => ?_); rw [h2 b hm] at hb; cases hb
  have hnb : ∀ b, (m_clean.blocks b).isSome = true → b ∉ bs := by
    intro b hb hm; rw [h2 b hm] at hb; cases hb
  subst hargs
  rcases hor with ⟨_, _, hmu⟩ | ⟨sb, soff, iw, iw', nI, nI', nO, nO', aI, aI', aO, aO', rfl,
      hinv, _, _, _, _, _, _, _, _, _, c12, c13, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c30, _⟩
  · exact (StackPostPreserved.of_memBlocksUnchanged hmu).to_post_stack (fun _ _ h => h)
  obtain ⟨iw0, nO0, aO0, hinv0, hsbS, hno0, hao0, hout, hhdr, _⟩ := ifo_pre hpre hs
  have hsbE := hs sb hsbS
  have e1 : nO = nO0 := by
    rw [readField?_congr_block _ hsbE, hno0] at c12; cases c12; rfl
  have e2 : aO = aO0 := by
    rw [readNatField?_congr_block _ hsbE, hao0] at c13; cases c13; rfl
  have est : iw.stBid = iw0.stBid := by
    have a := hinv.2.2.1; have b := hinv0.2.2.1
    rw [readField?_congr_block _ hsbE, b] at a
    exact (Val.ptr.inj (Option.some.inj a)).1.symm
  subst e1 e2
  refine c30.to_post_stack (fun b hb hmut => ?_)
  rcases hmut with rfl | ⟨hlt, hp⟩ | ⟨h, hh, hhb⟩
  · exact hnb _ hsbS hb
  · cases hnO : nO with
    | ptr ob oo =>
      rw [hnO] at hp; simp [PtrBlock] at hp; subst hp
      exact hnb _ (hout (by omega) _ _ hnO) hb
    | _ => rw [hnO] at hp; simp [PtrBlock] at hp
  · have hstS : (m_clean.blocks iw0.stBid).isSome = true := by
      obtain ⟨stblk, hstb, _⟩ := hinv0.1; rw [hstb]; rfl
    rw [est, readField?_congr_block _ (hs _ hstS)] at hh
    exact hnb _ (hhdr h b hh hhb).2 hb

end Zlib.Proof.InflateMain
