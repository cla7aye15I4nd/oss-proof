import Zlib.Proof.Deflate.Main.Trl.Comp

/-!
# `deflate()` — local step, `flush_pending`, local step ⇒ `DMStep` (`Zlib.Proof.DeflateMainTrlStep`)

`DMLocal mA mB`: a local change of the state block and `pending_buf` only (header / trailer bytes, field
writes). `dmt_step_lfl`: `DMLocal mm m7`, `flush_pending` `m7 → m8`, `DMLocal m8 m9` give `DMStep mm m9`.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- A local change of the state block and `pending_buf`. -/
def DMLocal (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mA mB : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (dw : DeflateWitness) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 mB os ∧ DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw ∧
  DeflateRestSlack prog.tags mB dw ∧
  readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" =
    readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead" ∧
  (∀ w, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
    ∃ w', readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) ∧
  LocalEffect mA mB os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False) ∧
  StackPostPreserved mA mB (fun _ => False)

/-- A local state-block step keeps `errno` readable (its footprint is the heap state / `pending_buf`). -/
theorem dmLocal_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) : ErrnoReadable mA os → ErrnoReadable mB os :=
  dm_errno_le hl.2.2.2.2.2.1 (touchesBlock_nil _) (by
    rintro (e | e)
    · exact dm_owned_ne_errno hl.1 hl.2.1 (b := dw.stBid) (by simp [DeflateWitness.ownedList]) e.symm
    · exact dm_owned_ne_errno hl.1 hl.2.1 (b := dw.pbufBid) (by simp [DeflateWitness.ownedList]) e.symm)

theorem dmt_local_blk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) {b : BlockId} (hs : (mA.blocks b).isSome = true)
    (h1 : b ≠ dw.stBid) (h2 : b ≠ dw.pbufBid) : mB.blocks b = mA.blocks b :=
  hl.2.2.2.2.2.1.2.2.1 b hs (touchesBlock_nil _) (by rintro (h | h) <;> contradiction) id

theorem dmt_local_ro {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    {b : BlockId} {blk : Block} (hb : mA.blocks b = some blk) (hp : blk.perm = .ro) : mB.blocks b = some blk := by
  have hne : ∀ x ∈ dw.ownedList, b ≠ x := by
    intro x hx e; subst e
    obtain ⟨blk', hb', _, hp'⟩ := hinvA.owned_heap b hx
    rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp'
  rw [dmt_local_blk hl (by simp [hb]) (hne _ (by simp [DeflateWitness.ownedList]))
    (hne _ (by simp [DeflateWitness.ownedList]))]
  exact hb

theorem dmt_step_lfl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m7 m8 m9 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hsbrw : ∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw)
    (hdisj : ∀ nO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hobrw : ∀ nO aO ob, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, mm.blocks ob = some blk ∧ blk.perm = .rw)
    (hl1 : DMLocal prog gEnv m0 os0 mm m7 os sb soff dw)
    (hbv7 : ∀ bv, readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m7 os [.ptr sb soff] .void m8 os)
    (hl2 : DMLocal prog gEnv m0 os0 m8 m9 os sb soff dw) :
    DMStep prog gEnv m0 os0 mm m9 os sb soff dw := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => hsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => hsbo (e ▸ hpbO)
  have hinv7 := hl1.2.1
  obtain ⟨sblk, hsblk, hsbp⟩ := hsbrw
  have hS7 : m7.blocks sb = mm.blocks sb := dmt_local_blk hl1 (by simp [hsblk]) hsbst hsbpb
  obtain ⟨⟨_, _, _, sp, sbF, soffF, dwF, nO7, nO8, aO7, aO8, pend, pend', bv, bv', hargs, hpt, hinvA, hinv8, hacc8,
    hsf, hstf, s_no7, s_ao7, s_no8, s_ao8, hpd7, _, hbv7r, _, _, _, hlenA, _, _, hlenZ, hlenP, hpor8, hfp8, hspp8,
    _⟩, sbF', soffF', dwF', nOF, aOF, pendF, bvF, mrF, mbF, hargsF, hinvF, hnoF, haoF, hpdF, hbvF, hleF, _, hfpE⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv7 hinvA; subst e5
  have hbvlt := hbv7 _ hbv7r
  have h16 : ¬ bv = 16 := by omega
  have h8 : ¬ 8 ≤ bv := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenZ hlenP hfp8 hspp8
  generalize hLd : min pend aO7 = L at hlenA hlenZ hlenP hfp8 hspp8
  have hLle : L ≤ aO7 := hLd ▸ Nat.min_le_right _ _
  have hsb8 : (m8.blocks sb).isSome = true := by
    obtain ⟨blk', hb', _⟩ := hpor8.1 sblk (by rw [hS7]; exact hsblk); simp [hb']
  have hS9' : m9.blocks sb = m8.blocks sb := dmt_local_blk hl2 hsb8 hsbst hsbpb
  have s_nom : readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO7 := by
    rw [← readField?_congr_block _ hS7]; exact s_no7
  have s_aom : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO7 := by
    rw [← readNatField?_congr_block _ hS7]; exact s_ao7
  have s_no9 : readField? prog.tags m9 (.ptr sb soff) "z_stream_s" "next_out" = some nO8 := by
    rw [readField?_congr_block _ hS9']; exact s_no8
  have s_ao9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_out" = some aO8 := by
    rw [readNatField?_congr_block _ hS9']; exact s_ao8
  have hob_ne : ∀ b, PtrBlock nO7 = some b → b ≠ dw.stBid ∧ b ≠ dw.pbufBid ∧ b ≠ sb := by
    intro b hb
    have h := hdisj nO7 s_nom b hb
    exact ⟨fun e => h (Or.inl (e ▸ hstO)), fun e => h (Or.inl (e ▸ hpbO)), fun e => h (Or.inr e)⟩
  have hob9 : ∀ b, PtrBlock nO7 = some b → (m8.blocks b).isSome = true → m9.blocks b = m8.blocks b :=
    fun b hb hs => dmt_local_blk hl2 hs (hob_ne b hb).1 (hob_ne b hb).2.1
  have hob7 : ∀ b, PtrBlock nO7 = some b → (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b :=
    fun b hb hs => dmt_local_blk hl1 hs (hob_ne b hb).1 (hob_ne b hb).2.1
  refine ⟨hl2.1, hl2.2.1, fun h => ?_, ?_, ?_, ?_, ?_, fun w hw hw0 => ?_, fun b blk hb hp => ?_,
    nO7, nO8, aO7, aO8, s_nom, s_aom, s_no9, s_ao9, by omega, fun h => ?_, fun h => ?_, ?_, ?_, ?_, hl2.2.2.1,
    fun h => dmLocal_errno hl2 (hfpE (dmLocal_errno hl1 h))⟩
  · exact StreamAccumulatorsInit.congr_block hS9' (hacc8 (StreamAccumulatorsInit.congr_block hS7 h))
  · rw [readField?_congr_block _ hS9', hsf "msg" (by simp), readField?_congr_block _ hS7]
  · rw [readField?_congr_block _ hS9', hsf "next_in" (by simp), readField?_congr_block _ hS7]
  · rw [readField?_congr_block _ hS9', hsf "avail_in" (by simp), readField?_congr_block _ hS7]
  · rw [hl2.2.2.2.1, hstf "gzhead" (by simp), hl1.2.2.2.1]
  · obtain ⟨w7, hw7, hw70⟩ := hl1.2.2.2.2.1 w hw hw0
    have hw8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "wrap" = some w7 := by
      unfold readIntField? at hw7 ⊢; rw [hstf "wrap" (by simp)]; exact hw7
    exact hl2.2.2.2.2.1 w7 hw8 hw70
  · -- read-only blocks
    have hb7 := dmt_local_ro hl1 hinvm hb hp
    have hne8 : ¬ (b = sb ∨ b = dw.stBid ∨ (False ∧ b = dw.pbufBid) ∨ (L > 0 ∧ PtrBlock nO7 = some b)) := by
      rintro (e | e | ⟨hf, _⟩ | ⟨hL0, e⟩)
      · subst e; rw [hsblk] at hb; cases hb; rw [hsbp] at hp; cases hp
      · subst e; obtain ⟨blk', hb', _, hp'⟩ := hinv7.owned_heap _ hstO
        rw [hb7] at hb'; cases hb'; rw [hp] at hp'; cases hp'
      · exact hf
      · obtain ⟨blk', hb', hp'⟩ := hobrw nO7 aO7 b s_nom s_aom (by omega) e
        rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp'
    have hb8 : m8.blocks b = some blk := (hfp8.1 b (by simp [hb7]) hne8).trans hb7
    exact dmt_local_ro hl2 hinv8 hb8 hp
  · have hL0 : L = 0 := by omega
    rw [hlenZ hL0]
  · have hLpos : L > 0 := by omega
    obtain ⟨ob, ooff, hnOb, hnO8, hrd8, hpor8o, hwr8⟩ := hlenP hLpos
    subst hnOb
    obtain ⟨oblk, hob, _⟩ := hobrw _ aO7 ob s_nom s_aom (by omega) rfl
    have hm7 := hob7 ob rfl (by simp [hob])
    have hob8S : (m8.blocks ob).isSome = true := by
      obtain ⟨blk', hb', _⟩ := hpor8o.1 oblk (by rw [hm7]; exact hob); simp [hb']
    have hm9 := hob9 ob rfl hob8S
    have hLe : L = aO7 - aO8 := by omega
    refine ⟨ob, ooff, rfl, by rw [hnO8, hLe, show ((aO7 - aO8 : Nat) : Int) = (aO7 : Int) - aO8 by omega], ?_, ?_, ?_⟩
    · rw [← hLe]; exact readable_congr_dr (fun b hb => by cases hb; exact hm9) hrd8
    · exact (PreservesOutsideRange.of_blocks_eq hm7).trans (hpor8o.trans (PreservesOutsideRange.of_blocks_eq hm9))
    · exact hwr8.imp id (fun hw => writable_congr_dr (fun b hb => by rw [hnO8] at hb; cases hb; exact hm9) hw)
  · exact (PreservesOutsideRange.of_blocks_eq hS7).trans (hpor8.trans (PreservesOutsideRange.of_blocks_eq hS9'))
  · refine stackPost_trans_bl hl1.2.2.2.2.2.2 (stackPost_trans_bl hspp8 hl2.2.2.2.2.2.2 (fun b hb => hb)
      (fun b hb => hb.elim)) (fun b hb => hb.elim) (fun b hb => ?_)
    rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · have hle8 := localEffect_tighten_gen hleF hfp8
    refine LocalEffect.trans_noAlloc hl1.2.2.2.2.2.1
      (LocalEffect.trans_noAlloc hle8 hl2.2.2.2.2.2.1 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
        (fun _ h => h) (fun b hb => Or.inl hb) (fun b hb => Or.inr hb))
      (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) ?_ ?_
    · rintro b (h | h)
      · exact Or.inr (Or.inl (h ▸ hstO))
      · exact Or.inr (Or.inl (h ▸ hpbO))
    · rintro b ((h | h | ⟨hf, _⟩ | ⟨h1, h2⟩) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl (h ▸ hstO))
      · exact hf.elim
      · exact Or.inr (Or.inr ⟨by omega, h2⟩)
      · exact Or.inr (Or.inl (h ▸ hstO))
      · exact Or.inr (Or.inl (h ▸ hpbO))

end Zlib.Proof.DeflateMainTrl
