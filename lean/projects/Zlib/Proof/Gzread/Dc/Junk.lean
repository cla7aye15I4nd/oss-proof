import Zlib.Proof.Gzread.Dc.InflStep3

/-! # `gz_decomp` (c'): the `state->junk = 0` store keeps the step precondition (`Zlib.Proof.GzreadDcJunk`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  {m2 m3 : Mem} {os : OSState} {gz : BlockId} {blk : Block}
  (hmut : MemMutRange m2 m3 gz 68 72) (hb : m2.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)

include h hmut hb hne

theorem gzd_junk_zs (fld : String) :
    readField? prog.tags m3 (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m2 (.ptr gz 136) "z_stream_s" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h) (base := 136)
    (by decide) (by decide) (fun _ _ _ => Or.inl (by omega))

theorem gzd_junk_gs {fld : String} (hf : fld ≠ "junk") :
    readField? prog.tags m3 (.ptr gz 0) "gz_state" fld = readField? prog.tags m2 (.ptr gz 0) "gz_state" fld := by
  refine gzd_rf_mut (os := os) hmut hb hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
    (base := 0) (by decide) (by decide) (fun fd hmem hname => ?_)
  have hall : gzStateSchema.fields.all (fun f => f.name == "junk" ||
      decide (72 ≤ f.off ∨ f.off + f.sz ≤ 68)) = true := by decide
  have := List.all_eq_true.mp hall fd hmem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with e | e
  · exact absurd (hname.symm.trans e) hf
  · omega

theorem gzd_junk_gf (fld : String) :
    readField? prog.tags m3 (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m2 (.ptr gz 0) "gzFile_s" fld := by
  refine gzd_rf_mut (os := os) hmut hb hne rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete) (gzFileLayoutOK_of_init h)
    (base := 0) (by decide) (by decide) (fun fd hmem _ => ?_)
  have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 68)) = true := by decide
  have := List.all_eq_true.mp hall fd hmem
  simp only [decide_eq_true_eq] at this
  omega

end

theorem gzd_stepPre_junk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m2 m3 : Mem} {os : OSState} {gw : GzWitness} {sz : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m2 os gw)
    (hsz : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hX0 : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hmut : MemMutRange m2 m3 gw.gzBid 68 72)
    (hj : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "junk" = some 0) :
    GzReadStepPre prog gEnv m0 os0 m3 os gw ∧
      FrozenGzReadStepPost prog gEnv m0 os0 m2 os gw (fun _ => False) m3 os gw := by
  have hstep0 := hstep
  obtain ⟨hlib, hinv, hmode, hfresh, _, hms⟩ := hstep
  have hinv0 := hinv
  have hgzown : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gzb, hgzb, hgzk, _⟩ := hinv0.2.1
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgzown).2
  have hgz0 := (hfresh _ hgzown).1
  rcases hinv with ⟨hnd, _, ⟨_, _, _, _⟩, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, hin, hout, hst, hinb, _, _, _, _, _, _, _, _, _, _, _, hiw,
    hacc0, hhead0, hsmsg, hnext, _⟩ := c14 ⟨hpos, rfl⟩
  have hZS := gzd_junk_zs h hmut hgzb hne
  have hGS := fun {fld : String} (hf : fld ≠ "junk") => gzd_junk_gs h hmut hgzb hne hf
  have hGF := gzd_junk_gf h hmut hgzb hne
  have hother : ∀ b, b ≠ gw.gzBid → m3.blocks b = m2.blocks b := fun b hb => hmut.2.1 b hb
  have hnotiw : gw.gzBid ∉ iw.ownedList := gzr_notin_stream hnd hst (by simp)
  have hisi : InflateStateInv prog.tags gEnv m3 (.ptr gw.gzBid 136) iw := by
    refine InflateStateInv.congr_blocks_x (x := gw.gzBid) rfl (fun b hb => hother b (fun e => hnotiw (e ▸ hb)))
      ⟨hZS "state", hZS "zalloc", hZS "zfree", hZS "opaque"⟩ (fun b _ _ _ _ hb => hother b hb) ?_ ?_ hiw
    · intro b hlu he
      obtain ⟨b', blk, hlu', hm0b, _⟩ := h.lenfix_prop
      rw [hlu] at hlu'; cases hlu'; subst he
      rw [hm0b] at hgz0; cases hgz0
    · intro b hlu he
      obtain ⟨b', blk, hlu', hm0b, _⟩ := h.distfix_prop
      rw [hlu] at hlu'; cases hlu'; subst he
      rw [hm0b] at hgz0; cases hgz0
  have hstne : iw.stBid ≠ gw.gzBid := fun e => hnotiw (by rw [← e]; simp [InflateWitness.ownedList])
  have inv3 := gzd_inv_after_inflate (iw' := iw) (m4 := m3) hinv0 hst rfl (Or.inl rfl) hsz hpos hmode hX0
    (fun b _ hb _ _ _ => hother b hb)
    (fun ob blk ho hb => by
      have hobne : ob ≠ gw.gzBid := (gw_owned_other_ne hnd (b := ob) (by simp [ho])).2.1
      exact ⟨blk, (hother ob hobne).trans hb, rfl, rfl, rfl, rfl⟩)
    (fun blk hb => by
      obtain ⟨blk', h1, h2, _⟩ := hmut.2.2 blk hb
      exact ⟨blk', h1, h2⟩)
    (fun fld _ hf => hGS hf) ⟨0, hj, by decide, by decide⟩ hGF
    (fun h0 => by rw [gzd_readNat_congr (hZS "avail_in")]; exact h0)
    (fun inB inBk hin' hinb' => by
      rw [hin] at hin'; cases hin'; rw [hinb] at hinb'; cases hinb'
      obtain ⟨nextIn, availIn, h1, h2, h3⟩ := hnext
      exact ⟨nextIn, availIn, by rw [hZS "next_in"]; exact h1, by rw [gzd_readNat_congr (hZS "avail_in")]; exact h2, h3⟩)
    hisi
    ⟨by obtain ⟨t, ht⟩ := hacc0.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "total_in")]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "total_out")]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.2.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "adler")]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.2.2; exact ⟨t, by rw [gzd_readInt_congr (hZS "data_type")]; exact ht⟩⟩
    (by rw [readField?_congr_block prog.tags (hother _ hstne)]; exact hhead0)
    (by
      obtain ⟨smsg, hsm, hsh⟩ := hsmsg
      refine ⟨smsg, by rw [hZS "msg"]; exact hsm, ?_⟩
      rcases hsh with h0 | ⟨mb, mblk, rfl, hmb, hk, hp, mlen, hl⟩
      · exact Or.inl h0
      · have hmbne : mb ≠ gw.gzBid := fun e => by subst e; rw [hgzb] at hmb; cases hmb; rw [hgzk] at hk; cases hk
        exact Or.inr ⟨mb, mblk, rfl, (hother mb hmbne).trans hmb, hk, hp, mlen,
          strlenAt_congr_block (hother mb hmbne) hl⟩)
  have egw : ({ gw with stream? := some (.inl iw) } : GzWitness) = gw := by
    cases gw; simp only at hst ⊢; rw [hst]
  rw [egw] at inv3
  have E : OSLocalEffect m2 m3 os os [(gw.gzBid, 68, 72)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m2 os).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hgzb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hmode3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [gzd_readInt_congr (hGS (by decide))]; exact hmode
  have F := frozenGzReadStepPost_of_gzOnly hstep0 E (fun r hr => by simp at hr; rw [hr]) inv3 hmode3
    (fun size hs hp hmo old hold mb hmb => hms size (by rw [← gzd_readNat_congr (hGS (by decide))]; exact hs) hp hmode
      old hold mb (by rw [← hZS "msg"]; exact hmb))
  exact ⟨gzd_pre_of_post F.1, F⟩

end Zlib.Proof.GzreadDc
