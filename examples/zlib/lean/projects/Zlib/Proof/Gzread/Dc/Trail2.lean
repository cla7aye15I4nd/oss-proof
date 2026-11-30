import Zlib.Proof.Gzread.Dc.Trail

/-! # `gz_decomp` (4): the `GZ_READ` step across the `junk == 1` trailer stores (`Zlib.Proof.GzreadDcTrail2`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  {mA mB : Mem} {os : OSState} {gz : BlockId} {blk : Block} {lo hi : Nat}
  (hmut : MemMutRange mA mB gz lo hi) (hb : mA.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)
include h hmut hb hne

theorem gzd_mut_zs_ai (hlo : lo = 144) (hhi : hi = 148) {fld : String} (hf : fld ≠ "avail_in") :
    readField? prog.tags mB (.ptr gz 136) "z_stream_s" fld = readField? prog.tags mA (.ptr gz 136) "z_stream_s" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (zStreamSchemaComplete_of_init h) (zStreamLayoutOK_of_init h) (base := 136)
    (by decide) (by decide) (fun fd hmem hname => by
      have hall : (zStreamSchema.fields.all fun f => f.name == "avail_in" ||
          decide (148 ≤ 136 + f.off ∨ 136 + f.off + f.sz ≤ 144)) = true := by decide
      have := List.all_eq_true.mp hall fd hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with e | e
      · exact absurd (hname.symm.trans e) hf
      · omega)

theorem gzd_mut_gf_all (hc : (gzFileSchema.fields.all fun f => decide (hi ≤ f.off ∨ f.off + f.sz ≤ lo)) = true)
    (fld : String) :
    readField? prog.tags mB (.ptr gz 0) "gzFile_s" fld = readField? prog.tags mA (.ptr gz 0) "gzFile_s" fld :=
  gzd_rf_mut (os := os) hmut hb hne rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete) (gzFileLayoutOK_of_init h)
    (base := 0) (by decide) (by decide) (fun fd hmem _ => by
      have := List.all_eq_true.mp hc fd hmem
      simp only [decide_eq_true_eq] at this
      omega)

end

theorem gzd_stepPre_trail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mA mB mC mE : Mem} {os : OSState} {gw : GzWitness} {sz : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 mA os gw)
    (hsz : readNatField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hX0 : readNatField? prog.tags mA (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hmut1 : MemMutRange mA mB gw.gzBid 144 148)
    (hai : readNatField? prog.tags mB (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (hmut2 : MemMutRange mB mC gw.gzBid 88 92)
    (heof : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "eof" = some 1)
    (hmut3 : MemMutRange mC mE gw.gzBid 72 76)
    (hhow : readIntField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "how" = some 0) :
    GzReadStepPre prog gEnv m0 os0 mE os gw ∧
      FrozenGzReadStepPost prog gEnv m0 os0 mA os gw (fun _ => False) mE os gw ∧
      (∀ fld, fld ≠ "avail_in" → readField? prog.tags mE (.ptr gw.gzBid 136) "z_stream_s" fld =
        readField? prog.tags mA (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
      (∀ fld, fld ≠ "strm" → fld ≠ "how" → fld ≠ "eof" → readField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" fld =
        readField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" fld) ∧
      (∀ fld, readField? prog.tags mE (.ptr gw.gzBid 0) "gzFile_s" fld =
        readField? prog.tags mA (.ptr gw.gzBid 0) "gzFile_s" fld) ∧
      readNatField? prog.tags mE (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
      readIntField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "eof" = some 1 ∧
      (∀ b, b ≠ gw.gzBid → mE.blocks b = mA.blocks b) := by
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
  obtain ⟨gB, hgB, hmB⟩ := gzd_mut_meta hmut1 hgzb
  obtain ⟨gC, hgC, hmC⟩ := gzd_mut_meta hmut2 hgB
  obtain ⟨gE, hgE, hmE⟩ := gzd_mut_meta hmut3 hgC
  have hZS : ∀ fld, fld ≠ "avail_in" → readField? prog.tags mE (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags mA (.ptr gw.gzBid 136) "z_stream_s" fld := fun fld hf =>
    (gzd_mut_zs h hmut3 hgC hne (by decide) fld).trans ((gzd_mut_zs h hmut2 hgB hne (by decide) fld).trans
      (gzd_mut_zs_ai h hmut1 hgzb hne rfl rfl hf))
  have hGS : ∀ fld, fld ≠ "strm" → fld ≠ "how" → fld ≠ "eof" →
      readField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags mA (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld h1 h2 h3 => (gzd_mut_gs_exc h hmut3 hgC hne "how" (by decide) h2).trans
      ((gzd_mut_gs_exc h hmut2 hgB hne "eof" (by decide) h3).trans (gzd_mut_gs_exc h hmut1 hgzb hne "strm" (by decide) h1))
  have hGF : ∀ fld, readField? prog.tags mE (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags mA (.ptr gw.gzBid 0) "gzFile_s" fld := fun fld =>
    (gzd_mut_gf_all h hmut3 hgC hne (by decide) fld).trans ((gzd_mut_gf_all h hmut2 hgB hne (by decide) fld).trans
      (gzd_mut_gf_all h hmut1 hgzb hne (by decide) fld))
  have haiE : readNatField? prog.tags mE (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    rw [gzd_readNat_congr ((gzd_mut_zs h hmut3 hgC hne (by decide) _).trans (gzd_mut_zs h hmut2 hgB hne (by decide) _))]
    exact hai
  have heofE : readIntField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "eof" = some 1 := by
    rw [gzd_readInt_congr (gzd_mut_gs_exc h hmut3 hgC hne "how" (by decide) (by decide : "eof" ≠ "how"))]; exact heof
  have hother : ∀ b, b ≠ gw.gzBid → mE.blocks b = mA.blocks b := fun b hb =>
    (hmut3.2.1 b hb).trans ((hmut2.2.1 b hb).trans (hmut1.2.1 b hb))
  have hnotiw : gw.gzBid ∉ iw.ownedList := gzr_notin_stream hnd hst (by simp)
  have hisi : InflateStateInv prog.tags gEnv mE (.ptr gw.gzBid 136) iw := by
    refine InflateStateInv.congr_blocks_x (x := gw.gzBid) rfl (fun b hb => hother b (fun e => hnotiw (e ▸ hb)))
      ⟨hZS "state" (by decide), hZS "zalloc" (by decide), hZS "zfree" (by decide), hZS "opaque" (by decide)⟩
      (fun b _ _ _ _ hb => hother b hb) ?_ ?_ hiw
    · intro b hlu he
      obtain ⟨b', blk, hlu', hm0b, _⟩ := h.lenfix_prop
      rw [hlu] at hlu'; cases hlu'; subst he
      rw [hm0b] at hgz0; cases hgz0
    · intro b hlu he
      obtain ⟨b', blk, hlu', hm0b, _⟩ := h.distfix_prop
      rw [hlu] at hlu'; cases hlu'; subst he
      rw [hm0b] at hgz0; cases hgz0
  have hstne : iw.stBid ≠ gw.gzBid := fun e => hnotiw (by rw [← e]; simp [InflateWitness.ownedList])
  have inv3 := gzd_inv_after_trail (iw' := iw) (m4 := mE) hinv0 hst rfl (Or.inl rfl) hsz hpos hmode hX0
    (fun b _ hb _ _ _ => hother b hb)
    (fun ob blk ho hb => by
      have hobne : ob ≠ gw.gzBid := (gw_owned_other_ne hnd (b := ob) (by simp [ho])).2.1
      exact ⟨blk, (hother ob hobne).trans hb, rfl, rfl, rfl, rfl⟩)
    (fun blk hb => by
      rw [hgzb] at hb; cases hb
      exact ⟨gE, hgE, gzd_meta_trans (gzd_meta_trans hmB hmC) hmE⟩)
    hGS hhow heofE hGF haiE
    (fun inB inBk hin' hinb' => by
      rw [hin] at hin'; cases hin'; rw [hinb] at hinb'; cases hinb'
      obtain ⟨nextIn, availIn, h1, _, h3⟩ := hnext
      refine ⟨nextIn, 0, by rw [hZS "next_in" (by decide)]; exact h1, haiE, Or.inl ⟨rfl, ?_⟩⟩
      rcases h3 with ⟨_, hn⟩ | ⟨o, he, hle, _⟩
      · exact hn
      · exact Or.inr ⟨o, by omega, he⟩)
    hisi
    ⟨by obtain ⟨t, ht⟩ := hacc0.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "total_in" (by decide))]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "total_out" (by decide))]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.2.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "adler" (by decide))]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.2.2; exact ⟨t, by rw [gzd_readInt_congr (hZS "data_type" (by decide))]; exact ht⟩⟩
    (by rw [readField?_congr_block prog.tags (hother _ hstne)]; exact hhead0)
    (by
      obtain ⟨smsg, hsm, hsh⟩ := hsmsg
      refine ⟨smsg, by rw [hZS "msg" (by decide)]; exact hsm, ?_⟩
      rcases hsh with h0 | ⟨mb, mblk, rfl, hmb, hk, hp, mlen, hl⟩
      · exact Or.inl h0
      · have hmbne : mb ≠ gw.gzBid := fun e => by subst e; rw [hgzb] at hmb; cases hmb; rw [hgzk] at hk; cases hk
        exact Or.inr ⟨mb, mblk, rfl, (hother mb hmbne).trans hmb, hk, hp, mlen,
          strlenAt_congr_block (hother mb hmbne) hl⟩)
  have egw : ({ gw with stream? := some (.inl iw) } : GzWitness) = gw := by
    cases gw; simp only at hst ⊢; rw [hst]
  rw [egw] at inv3
  have E : OSLocalEffect mA mE os os [(gw.gzBid, 144, 148), (gw.gzBid, 88, 92), (gw.gzBid, 72, 76)]
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    gzd_tail_eff (gzd_tail_eff (gzd_tail_eff (gzd_tail_eff0 mA os _) hmut1 (by simp [hgzb]) (by simp))
      hmut2 (by simp [hgB]) (by simp)) hmut3 (by simp [hgC]) (by simp)
  have hmode3 : readIntField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [gzd_readInt_congr (hGS "mode" (by decide) (by decide) (by decide))]; exact hmode
  have F := frozenGzReadStepPost_of_gzOnly hstep0 E
    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rfl)
    inv3 hmode3
    (fun size hs hp hmo old hold mb hmb => hms size
      (by rw [← gzd_readNat_congr (hGS "size" (by decide) (by decide) (by decide))]; exact hs) hp hmode
      old hold mb (by rw [← hZS "msg" (by decide)]; exact hmb))
  exact ⟨gzd_pre_of_post F.1, F, hZS, hGS, hGF, haiE, heofE, hother⟩

end Zlib.Proof.GzreadDc
