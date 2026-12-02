import Zlib.Proof.Gzwrite.Comp.DeflHD

/-! # `deflate`'s pre at a loop state (`Zlib.Proof.GzwriteCompDeflPre`)

`gzw_cl_deflPre`: `GzwCLDeflPreHyp` holds — the deflate branch of the gz invariant (with the rest slack and the
accumulators), the readable-input clause `GzwRD` of the loop invariant, and the output window
`[next_out, next_out + avail_out) ⊆ state->out`. -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_cl_deflPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    GzwCLDeflPreHyp prog gEnv m0 os0 := by
  intro mE osE gw flush _ mm osm _ m os hli
  obtain ⟨_, _, gwM, gwY, sz, _, hgY, _, T2, _, _, _, hsz, h8, _, _, _, _, hdir, hrd, _⟩ := hli
  have inv := T2.1.2.2.2.2.2.1
  have hlib := T2.1.1
  have hfresh := T2.1.2.2.2.2.2.2.2.1
  have hmode := T2.1.2.2.2.2.2.2.1
  rw [← hgY] at hsz hrd hdir ⊢
  have hnd := inv.1
  have inv0 := inv
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := inv0
  rw [f3] at hsz; cases hsz
  rw [f5] at hdir; cases hdir
  rw [f1] at hmode; cases hmode
  obtain ⟨_, _, inBid, inBlk, _, _, _, _, _, _, _, _, _, hD⟩ := b15 ⟨by omega, rfl⟩
  obtain ⟨outBid, dw, outBlk, xOff, outOff, avOut, ho, hs, hob, hok, hop, hosz, _, hof, hdsi, hgzh, _, hacc, hxn,
    hno, hao, hxo, hoa, _, hrs⟩ := hD rfl
  have hnd' := hnd
  dsimp only [GzWitness.ownedList] at hnd'
  have htl : ∀ b, b ∈ (gwY.pathBid :: (gwY.msg?.toList ++ gwY.in?.toList ++ gwY.out?.toList ++
      GzWitness.streamOwnedList gwY.stream?)) → b ≠ gwY.gzBid := fun b hb e =>
    (List.nodup_cons.mp hnd').1 (by rw [← e]; simpa using hb)
  have hdwo : ∀ b ∈ dw.ownedList, b ∈ gwY.ownedList := fun b hb => by
    simp [GzWitness.ownedList, hs, GzWitness.streamOwnedList, hb]
  have hgz_own : gwY.gzBid ∈ gwY.ownedList := by simp [GzWitness.ownedList]
  have hout_dw : outBid ∉ dw.ownedList := fun hm =>
    gw_owned_other_ne hnd (b := outBid) (by simp [ho]) |>.2.2 (by
      exfalso
      have hnd2 := hnd
      dsimp only [GzWitness.ownedList] at hnd2
      have hr := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).2
      exact (List.nodup_append.mp hr).2.2 outBid (by simp [ho]) outBid (by rw [hs]; exact hm) rfl)
  have hout_gz : outBid ≠ gwY.gzBid := htl outBid (by simp [ho])
  have hblt := block_size_lt_2_63 outBlk
  have hoo : (Int64.ofNat outOff).toInt = (outOff : Int) := gzw_int64_ofNat_toInt (by omega)
  obtain ⟨⟨nI, aI, hni, hai⟩, hrdc⟩ := hrd
  obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, _, ⟨dt, hdt⟩⟩ := hacc
  refine ⟨hlib, .ptr gwY.gzBid 136, flush, rfl, Or.inr ⟨gwY.gzBid, 136, dw, nI, .ptr outBid (Int64.ofNat outOff),
    aI, avOut, fun b => b ∈ dw.ownedList, .null, rfl, (gzw_strm_structAt h inv).toTypedCell, hdsi, ⟨ti, hti⟩,
    ⟨to_, hto⟩, ⟨dt, hdt⟩, fun b hb => hb, hgzh, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩,
    fun hm => htl _ (by simp [hs, GzWitness.streamOwnedList, hm]) rfl,
    fun b hb => hfresh b (hdwo b hb), (hfresh _ hgz_own).1, (hfresh _ hgz_own).2, hni, hai, hno, hao, ?_, ?_, ?_, hrs⟩⟩
  · rcases hrdc nI aI hni hai with h0 | ⟨hR, hD⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hR, fun b hb hbad => hD b hb ?_⟩
      rcases hbad with e | e
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hs]; exact e))))
      · exact Or.inl e
  · by_cases ha : avOut = 0
    · exact Or.inl ha
    · refine Or.inr ⟨⟨outBid, Int64.ofNat outOff, outBlk, rfl, hob, hop, ?_⟩, fun b hb hbad => ?_⟩
      · simp only [Mem.inBounds, hoo, Bool.and_eq_true, decide_eq_true_eq]; omega
      · simp only [PtrBlock, Option.some.injEq] at hb; subst hb
        rcases hbad with e | e
        · exact hout_dw e
        · exact hout_gz e
  · rcases hrdc nI aI hni hai with h0 | ⟨hR, hD⟩
    · cases nI <;> simp [SeparatedSlices, h0]
    · refine separatedSlices_of_ptrBlock_ne (fun he => ?_)
      obtain ⟨b, off, _, hp, _⟩ := hR
      have := hD b (by rw [hp]; rfl)
      apply this
      right; right; left
      rw [hp] at he; simp only [PtrBlock, Option.some.injEq] at he; rw [he, ho]

end Zlib.Proof
