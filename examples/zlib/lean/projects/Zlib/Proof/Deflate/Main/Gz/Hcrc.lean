import Zlib.Proof.Deflate.Main.Gz.Tail
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` HCRC_STATE — the tail after `status = BUSY_STATE` (`Zlib.Proof.DeflateMainGzHcrc`)

`dmGzHcrcFin_of : DMGzHcrcFin`: the `flush_pending` precondition, the `Z_OK` return post (both consumer-clause
sets) and, on fall-through, `DMGzInv` at `BUSY_STATE`. The header is not `NULL` here (`status = HCRC_STATE` at
`mm'`), so every `gzhead = NULL` clause is vacuous.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 1600000

theorem dmGzHcrcFin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzHcrcFin prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm' ho m' hmut' hrd'
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := ho.1
  have hs103 : readIntField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" "status" = some 103 := ho.2.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm' os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" ≠ some .null := by
    intro hn
    exact hinvm.2.1.2.1 (by rw [← hgzeq]; exact hn) 103 hs103 (by decide)
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨stblk, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hrdI : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField?; rw [hrd']; rfl
  have hinv' := dm_inv_after_status h hinvm Fsbo Fne hmut' hrdI (by rw [hs103]; simp)
  have hTs := dm_st_rf h hmut' hstb Fne
  have hl1 := dmt_local_mut_st hlibm hinvm hslm Ffresh hmut' hinv' hTs hrdI (fun h => absurd h (by decide)) ⟨by decide, by decide⟩ (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv' : ∀ b, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb; unfold readNatField? at hb hbvm; rw [hTs _ (by decide)] at hb; rw [hb] at hbvm
    injection hbvm with e; omega
  have hobrw : ∀ nO aO ob, readField? prog.tags mm' (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm' (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, mm'.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1 h2 h3 h4
    rcases (Fout nO aO h1 h2).2 with h0 | ⟨b, o, blk, hp, hb, hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb, hp'⟩
  have hA3 : aO3 ≠ 0 := fun h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [s_ao3, h0])
  refine ⟨dmg_fpPre hl1 Ftc hsblk hto Fsbo s_nom s_aom (Fout nOm aOm s_nom s_aom) hbv', hinv', fun mB hfp => ?_⟩
  have hfp0 := hfp
  obtain ⟨⟨_, _, hlib8, sp, sbF, soffF, dwF, nO7', nO8, aO7', aO8, pend, pend', bv7, bv', hargs, hpt, hinvA, hinv8,
    _, hsf, hstf, s_no7', s_ao7', _, s_ao8, _, hpd8, hbv7r, hbv8r, hbvE, _, hlenA, hlenB, hpo8, _, _, _, hfp8, _,
    _⟩, _⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv' hinvA; subst e5
  have hS7 : m'.blocks sb = mm'.blocks sb := hmut'.2.1 sb hsbst
  have eA7 : aO7' = aOm := by
    rw [readNatField?_congr_block _ hS7, s_aom] at s_ao7'; exact (Option.some.inj s_ao7').symm
  subst eA7
  have hb7 := hbv' _ hbv7r
  have h16 : ¬ bv7 = 16 := by omega
  have h8 : ¬ 8 ≤ bv7 := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenB hbvE hfp8
  generalize hLd : min pend aO7' = L at hlenA hlenB hfp8
  have hLcases : L = pend ∨ L = aO7' := by rw [← hLd]; omega
  have hLle : L ≤ aO7' := hLd ▸ Nat.min_le_right _ _
  obtain ⟨st8blk, hst8, _⟩ := hinv8.owned_heap _ hstO
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl8 : DeflateRestSlack prog.tags mB dw :=
    dm_slack_ffp hl1.2.2.1 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv8r
      (by omega)
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hTB : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm' (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => (hstf fld h1).trans (hTs fld h2)
  refine ⟨fun p hp hp0 mC hmC hrdC => ?_, fun hp0 => ?_⟩
  · -- the `Z_OK` return
    have ep : p = pend' := by rw [hpd8] at hp; exact (Option.some.inj hp).symm
    subst ep
    have hrdCI : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
      unfold readIntField?; rw [hrdC]; rfl
    have hinvC := dm_inv_after_lastFlush h hinv8 Fsbo Fne hmC hrdCI (by decide)
    have hTl := dm_lf_rf h hmC hst8 Fne
    have hl2 := dmt_local_mut_lf hlib8 hinv8 hsl8 Ffresh hmC hinvC hTl hrdCI (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTl _ (by decide)]; exact hw, hw0⟩)
    have hstep := dmt_step_lfl hinvm Fsbo ⟨sblk, hsblk, hsbp⟩ (fun nO h' => (Fout nO aO7' h' s_aom).1) hobrw hl1
      hbv' hfp0 hl2
    have hSC : mC.blocks sb = mB.blocks sb := hmC.2.1 sb hsbst
    have s_aoC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some aO8 := by
      rw [readNatField?_congr_block _ hSC]; exact s_ao8
    have hao8 : aO8 = 0 := by omega
    refine dmtPostWCL_mk' (fun h => hstep.errno (hmid.errno h)) f1 (dmt_lf3 hinv3 hrd) (dmtXEC_hdr hinv3 (by rw [s_aoC, hao8]) hTl hstf hrdI (by decide) (by unfold readNatField?; rw [hTs "sym_next" (by decide)]; exact ho.2.2.2.2.1)) (dmt_compose 0 hmid.1 hinv3 Fwr3 Fin3 hstep (fun aI aI' aO aO' wrap0 hd0 h1 h2 h3 h4 _ h6 => ?_))
      ?_ ?_ ?_ ?_
    · have eO : aO = aO3 := by rw [s_ao3] at h2; exact (Option.some.inj h2).symm
      have eO' : aO' = aO8 := by rw [s_aoC] at h4; exact (Option.some.inj h4).symm
      subst eO eO'
      exact ⟨fun h0 => absurd h0 hA3, fun _ _ _ _ _ _ => Or.inr (by omega),
        fun hn => absurd (by rw [← hn]; exact h6) hgz3, fun _ _ _ _ _ _ _ => by omega⟩
    · intro sb2 soff2 fl r2 aI2 aO2 ha _ _ _ _ _ h2 h3
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [s_aoC] at h2; injection h2 with e; omega
    · intro sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha hi hg
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      exact absurd hg hgz3
    · intro sb2 soff2 fl dw2 aO2 ha hi _ _ f4 hlf' hai hpd
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      exact (hmid.2.2.2.2.2.1 hai hlf' f4 hpd).elim
    · intro sb2 soff2 fl r2 dw2 aO2 p2 ha _ _ _ h1 h2 _
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [s_aoC] at h1; injection h1 with e; omega
  · -- fall-through at `BUSY_STATE`
    have ep : pend' = 0 := by rw [hpd8] at hp0; exact Option.some.inj hp0
    have hl2 := dmt_local_refl hlib8 hinv8 hsl8
    have hstep := dmt_step_lfl hinvm Fsbo ⟨sblk, hsblk, hsbp⟩ (fun nO h' => (Fout nO aO7' h' s_aom).1) hobrw hl1
      hbv' hfp0 hl2
    have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hstep (fun aI aI' aO aO' wrap0 hd0 _ _ _ _ _ h6 =>
      ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide),
        fun hn => absurd (by rw [← hn]; exact h6) hgz3, fun _ _ _ _ hr => absurd rfl hr⟩)
    have hstatusB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
      unfold readIntField? at hrdI ⊢; rw [hstf "status" (by simp)]; exact hrdI
    have hhd : mB.blocks dw.headBid = mm'.blocks dw.headBid := by
      obtain ⟨hblk, hhb, _⟩ := hinvm.owned_heap _ hhdO
      have e1 : m'.blocks dw.headBid = mm'.blocks dw.headBid := hmut'.2.1 _ (Ne.symm hsthd)
      refine (hfp8.1 _ (by rw [e1, hhb]; rfl) ?_).trans e1
      rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
      · exact Fsbo (e ▸ hhdO)
      · exact hsthd e.symm
      · exact hf
      · have hno7 : nO7' = nOm := by
          rw [readField?_congr_block _ hS7, s_nom] at s_no7'; exact (Option.some.inj s_no7').symm
        subst hno7
        exact (Fout _ _ s_nom s_aom).1 _ e (Or.inl hhdO)
    have hxB : DMExtra prog gEnv m0 mB [.ptr sb soff, .int .i32 flush] := by
      refine dmg_extra_tr hxm hinvm hinv8 (fun fld hm => ?_) (fun z hz => ?_) hhd (fun _ => hpo8 ep)
      · simp only [dmgXFields, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hTB _ (by decide) (by decide)
      · have := dm_int_le_nat hz hbv8r
        have : bv' < 8 := by omega
        omega
    have hlfB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      have := hmid.2.2.2.2.1
      unfold readIntField? at this ⊢; rw [hTB "last_flush" (by decide) (by decide)]; exact this
    refine ⟨⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha hi hg => ?_, hinv8, hxB, hlfB,
      hmid.2.2.2.2.2.1, fun h6 => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0),
      fun he => hstep.errno (hmid.errno he)⟩, by rw [hstatusB]; decide, fun _ => by rw [hpd8, ep],
      fun hh => absurd (hh 113 hstatusB) (by decide), fun hg => absurd hg hgz3,
      fun _ _ _ => by unfold readNatField?; rw [hTB "sym_next" (by decide) (by decide)]; exact ho.2.2.2.2.1, hpo8 ep, dmg_acct_vac hgz3⟩,
      fun sv hsv => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      exact absurd hg hgz3
    · rw [hstatusB] at h6; injection h6 with e; exact absurd e (by decide)
    · rw [hstatusB] at hsv; injection hsv with e; subst e; decide

end Zlib.Proof.DeflateMainGz
