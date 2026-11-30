import Zlib.Proof.Deflate.Main.Gz.XB1
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` EXTRA — the `flush_pending` facts of one full iteration (`Zlib.Proof.DeflateMainGzXB2`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def DMGzXFlushPure (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ bg lv m6, DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf m6 bg lv →
    (∃ p, readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some p) →
    FlushPendingPre prog gEnv m0 os0 m6 os [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧
    ∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m6 os [.ptr sb soff] .void mB os →
      (∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
        ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
        readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) mC os) ∧
      (readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
        DMGzXQ prog gEnv m0 os0 m3 os sb soff flush dw lf mB 0 lv ∧
        (∃ ps, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps ∧ 0 < ps) ∧
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" =
          readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "gzindex")

theorem dmGzXFlushPure_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzXFlushPure prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc bg lv mm hq hfull
  have hi := hq.1
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, Fto, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  obtain ⟨hsbne, hm0sb⟩ : sb ≠ os.errnoBlk ∧ (m0.blocks sb).isNone = true := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  obtain ⟨hb, ho, xp, elen, g, hgz, hxpA, hxpn, helA, hg, hsum⟩ := hq.2.1
  have hsm := hi.2.1
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) := by
    rw [hgzeq]; exact hgz
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbvA : ∀ b, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 :=
    fun b hb' => by rw [hbvm] at hb'; injection hb' with e; omega
  obtain ⟨to_, hto⟩ := Fto
  have hFo := Fout nOm aOm s_nom s_aom
  have hfpre := dmg_fpPre (dmt_local_refl hlibm hinvm hslm) Ftc hsblk hto Fsbo s_nom s_aom hFo hbvA
  refine ⟨hfpre, hinvm, fun mB hfp => ?_⟩
  have hsbrw : ∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw := ⟨sblk, hsblk, hsbp⟩
  have hdisj : ∀ nO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := fun nO h' => by
    rw [s_nom] at h'; injection h' with e; subst e; exact hFo.1
  have hobrw : ∀ nO aO ob, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, mm.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1' h2' h3 h4
    rcases (Fout nO aO h1' h2').2 with h0 | ⟨b, o, blk, hp, hb', hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb', hp'⟩
  obtain ⟨hlibB, hinvB, hslB, hTB, pend, pend', aO', bvB, L, hpdA, hpdB, s_aoB, hA', hP', hLc, hLle, hpoB,
    hbvB, hbvB8, hfpB, hporB⟩ := dmg_fp_facts hinvm hslm hbvA s_nom s_aom hfp
  have hTBm : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := hTB
  have hsB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK 1) := by
    unfold readIntField? at hsm ⊢; rw [hTBm _ (by decide)]; exact hsm
  refine ⟨fun p hp hp0 mC hmC hrdC => ?_, fun hp0 => ?_⟩
  · -- the `Z_OK` return
    have ep : p = pend' := by rw [hpdB] at hp; exact (Option.some.inj hp).symm
    subst ep
    obtain ⟨stB, hstB, _⟩ := hinvB.owned_heap _ hstO
    have hrdCI : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
      unfold readIntField?; rw [hrdC]; rfl
    have hTl := dm_lf_rf h hmC hstB Fne
    have hl2 := dmt_local_mut_lf hlibB hinvB hslB Ffresh hmC
      (dm_inv_after_lastFlush h hinvB Fsbo Fne hmC hrdCI (by decide)) hTl hrdCI (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTl _ (by decide)]; exact hw, hw0⟩)
    have hstep := dmt_step_lfl hinvm Fsbo hsbrw hdisj hobrw (dmt_local_refl hlibm hinvm hslm) hbvA hfp hl2
    have hSC : mC.blocks sb = mB.blocks sb := hmC.2.1 sb hsbst
    have haoC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
      rw [readNatField?_congr_block _ hSC, s_aoB]; congr 1; omega
    show DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC os
    refine dmtPostWCL_mk' (fun h => hstep.errno (hmid.errno h)) f1 (dmt_lf3 hinv3 hrd) (dmtXEC_hdr hinv3 haoC hTl hTB hsm (by decide) hi.2.2.2.2.1) (dmt_compose 0 hmid.1 hinv3 Fwr3 Fin3 hstep (fun aI aI' aO aO'' wrap0 hd0 h1 h2 h3 h4 _ h6 => ?_))
      ?_ ?_ ?_ ?_
    · have hA := hA3 aO h2
      have hnn' : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6; injection h6 with e; cases e
      exact ⟨fun h0 => absurd h0 hA, fun _ hn => absurd hn hnn', fun hn => absurd hn hnn',
        fun hn => absurd hn hnn'⟩
    · intro sb2 soff2 fl r2 aI2 aO2 ha' _ _ _ _ _ h2 h3
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      rw [haoC] at h2; injection h2 with e; omega
    · intro sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg' _ _ _ _ _ _ _ _
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      have e := deflateStateInv_unique_de hinv3 hi'; subst e
      rw [hgz3] at hg'; injection hg' with e; cases e
    · intro sb2 soff2 fl dw2 aO2 ha' hi' _ _ f4 hlf' hai hpd
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      have e := deflateStateInv_unique_de hinv3 hi'; subst e
      exact (hmid.2.2.2.2.2.1 hai hlf' f4 hpd).elim
    · intro sb2 soff2 fl r2 dw2 aO2 p2 ha' _ _ _ h1 h2 _
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      rw [haoC] at h1; injection h1 with e; omega
  · -- fall-through
    have ep : pend' = 0 := by rw [hpdB] at hp0; exact Option.some.inj hp0
    have hstepB := dmt_step_lfl hinvm Fsbo hsbrw hdisj hobrw (dmt_local_refl hlibm hinvm hslm) hbvA hfp
      (dmt_local_refl hlibB hinvB hslB)
    have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hstepB (by
      intro aI aI' aO aO'' wrap0 hd0 _ _ _ _ _ h6'
      have hnn' : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6'; injection h6' with e; cases e
      exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide), fun hn => absurd hn hnn',
        fun hn => absurd hn hnn'⟩)
    -- frame facts
    have hfrB : ∀ b, b ≠ sb → b ≠ dw.stBid → (aOm = 0 ∨ PtrBlock nOm ≠ some b) → (mm.blocks b).isSome = true →
        mB.blocks b = mm.blocks b := by
      intro b h1 h2 h3 h4
      refine hfpB.1 b h4 ?_
      rintro (e | e | ⟨hf, _⟩ | ⟨hL, e⟩)
      · exact h1 e
      · exact h2 e
      · exact hf
      · rcases h3 with h0 | h3
        · omega
        · exact h3 e
    obtain ⟨hdb, hdbS, _⟩ := hinvm.owned_heap _ hhdO
    have hhdB : mB.blocks dw.headBid = mm.blocks dw.headBid :=
      hfrB _ (fun e => Fsbo (e ▸ hhdO)) (Ne.symm hsthd) (Or.inr (fun e => hFo.1 _ e (Or.inl hhdO))) (by simp [hdbS])
    have hxB : DMExtra prog gEnv m0 mB [.ptr sb soff, .int .i32 flush] := by
      refine dmg_extra_tr hxm hinvm hinvB (fun fld hm => ?_) (fun z hz => ?_) hhdB (fun _ => hpoB ep)
      · simp only [dmgXFields, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hTBm _ (by decide)
      · have := dm_int_le_nat hz hbvB
        omega
    have hlfB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      have := hmid.2.2.2.2.1
      unfold readIntField? at this ⊢; rw [hTBm "last_flush" (by decide)]; exact this
    -- next_out relation from the step
    have hstepBE := hstepB.errno
    obtain ⟨_, _, _, _, _, _, _, _, _, nO1, nO2, aO1, aO2, t_no1, t_ao1, t_no2, t_ao2, hle12, heq12, hlt12, _⟩ :=
      hstepB
    rw [s_nom] at t_no1; injection t_no1 with e; subst e
    rw [s_aom] at t_ao1; injection t_ao1 with e; subst e
    have hrel : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
        readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
        aO2 = 0 ∨ (aO ≠ 0 ∧ ∀ b, PtrBlock nO2 = some b → PtrBlock nO = some b) := by
      intro nO aO h1 h2
      rw [s_nom] at h1; injection h1 with e; subst e
      rw [s_aom] at h2; injection h2 with e; subst e
      by_cases hz : aO2 = 0
      · exact Or.inl hz
      refine Or.inr ⟨by omega, fun b hb' => ?_⟩
      by_cases he : aO2 = aOm
      · rw [heq12 he] at hb'; exact hb'
      · obtain ⟨ob, ooff, rfl, rfl, _⟩ := hlt12 (by omega)
        simpa [PtrBlock] using hb'
    have hhdrB := dmg_hdrNB_out hi.2.2.1 (hTBm _ (by decide)) t_no2 t_ao2 hrel
      (fun owned' b hown' hnb hbs hout hsm' => by
        refine hfrB b hbs (fun e => hnb (hown' _ (e ▸ hstO))) ?_ hsm'
        exact hout _ _ s_nom s_aom)
    have hoNB : DMGzIfOutN prog gEnv m0 os0 m3 mB os sb soff flush dw lf 1 :=
      ⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg' _ _ _ _ _ _ _ _ => by
          obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
          have e := deflateStateInv_unique_de hinv3 hi'; subst e
          (rw [hgz3] at hg'; injection hg' with e; cases e),
        hinvB, hxB, hlfB, hmid.2.2.2.2.2.1, fun h6' => by
          rw [hsB] at h6'; injection h6' with e
          exact absurd e (by decide),
        hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hstepBE (hmid.errno he)⟩, hsB, hhdrB,
        fun hg' _ _ _ _ _ _ _ => (by rw [hgz3] at hg'; injection hg' with e; cases e),
        by unfold readNatField?; rw [hTBm "sym_next" (by decide)]; exact hi.2.2.2.2.1, hpoB ep⟩
    -- the header
    obtain ⟨owned, hd, nOh, aOh, hown, hgzm, hready, hnoh, haoh, hcase⟩ := id hi.2.2.1
    rw [hgz] at hgzm; injection hgzm with e; subst e
    rw [s_nom] at hnoh; injection hnoh with e; subst e
    rw [s_aom] at haoh; injection haoh with e; subst e
    rcases hcase with h0 | ⟨hdS, hdO⟩
    · cases h0
    have hdj : DisjointFrom (.ptr hb ho) owned := by
      rcases hready with h0 | ⟨_, hdj, _⟩
      · cases h0
      · exact hdj
    have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
    have hbsb : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
    have H := dmg_hf_of_ready (gzHeaderLayoutOK_of_init h) hready
    have hHB : mB.blocks hb = mm.blocks hb :=
      hfrB hb hbsb hbS (hdO.imp id (fun d e => d.1 hb rfl e)) H.blk
    have hgzB : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) :=
      (hTBm _ (by decide)).trans hgz
    have hxpB : readField? prog.tags mB (.ptr hb ho) "gz_header_s" "extra" = some xp :=
      (readField?_congr_block _ hHB).trans hxpA
    have helB : readNatField? prog.tags mB (.ptr hb ho) "gz_header_s" "extra_len" = some elen :=
      (readNatField?_congr_block _ hHB).trans helA
    have hgB : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" =
        readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" := by
      unfold readNatField?; rw [hTBm "gzindex" (by decide)]
    rcases hinvB.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbB, pbsB, _, _, _, _, _, _, _, _, _, _, _,
        _, r2B, _, _, _, _, _, _, _, _, _, _, _, _, k1B, _, k3B, _⟩
    refine ⟨⟨hoNB, ⟨hb, ho, xp, elen, g, hgzB, hxpB, hxpn, helB, by rw [hgB]; exact hg, hsum⟩,
      ⟨0, by rw [hpdB, ep], Nat.le_refl _⟩⟩, ⟨pbsB, r2B, by omega⟩, hgB⟩

end Zlib.Proof.DeflateMainGz
