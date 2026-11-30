import Zlib.Proof.Gzwrite.Api.Close.W10
import Zlib.Proof.Deflate.Init.EndSafe

/-! # `gzclose_w` semantics: the chain `GzwaCwSem` (`Zlib.Proof.GzwriteApiCloseW11`)

`gzwa_cw_sem`: the semantic chain of the `gzclose_w` tail for the callee contracts of `gzwaCloseWSpecs`, after the
read side's `gzrp_closeR_sem` (`GzreadPubCloseR14`): the `size` / `direct` tests, `deflateEnd` (the closed
`deflateEndSpec`: the state block and its buffers freed), `free(out)`, `free(in)`, then `gzwa_cw_J`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzwa_cw_sem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) :
    GzwaCwSem prog gEnv m0 os0 (gzwaCwCd h userExt) (gzwaCwCf h userExt) (gzwaCwCc h userExt) := by
  have hpref : (gzwaCwCf h userExt).pre = C99.Proof.VCGen.FreePre := rfl
  have hprec : (gzwaCwCc h userExt).pre = ClosePre := rfl
  intro mE osE v owned gwE m os gw r hInv hhas hgwE hmodeE F hdrop
  obtain ⟨A0, hsub5⟩ := gzwa_cw_acc0 F
  have hnbE : mE.nextBlock ≤ m.nextBlock := by obtain ⟨_, _, _, _, heff, _⟩ := A0; exact heff.1
  obtain ⟨⟨hlib, _, _, hbid, _, hgw, hmode, hfresh, _⟩, _⟩ := F
  have hdrop5 : ∀ b ∈ gwE.ownedList, b ∉ gw.ownedList → GzrpGone m b := fun b hb hn => by
    obtain ⟨blk, hbk, _⟩ := hgwE.owned_heap b hb
    exact ⟨hdrop b hb hn, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hbk) hnbE⟩
  rw [← hbid]
  have hgw' := hgw
  rcases hgw' with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb, hpk, hpp, _, _⟩, hplen, hpath_f⟩, hmsg_m,
    mode, fdI, size, want, direct, _, _, _, _, _, err, _, _, f1, f2, f3, f4, f5, _, _, _, _, _, f11, _, _,
    _, b2, _, b4, b5, _, _, _, _, _, _, _, hsz0, _, hwrite⟩
  rw [hmode] at f1; cases f1
  have hok := gzStateLayoutOK_of_init h
  have herrF := gzrp_rf_i32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) rfl f11
  have hfdF := gzrp_rf_i32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _) rfl f2
  have hdirF := gzrp_rf_i32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) rfl f5
  have hszF := gzrp_rf_u32 hok rfl (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl f3
  have herrEq : (BitVec.ofInt IntKind.i32.bits err).toInt = err := by
    have := gzrp_readInt_of_rf herrF; rw [f11] at this; injection this with e; exact e.symm
  have hb2' : gw.msg?.isSome = true → (BitVec.ofInt 32 err).toInt ≠ -4 := fun hs => by
    have := b2.1 hs; rw [show (BitVec.ofInt 32 err).toInt = err from herrEq]; exact this
  have hmsgN : gw.msg? = none → readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some .null := fun hm => by
    rw [hm] at hmsg_m; exact hmsg_m
  have hmsgS : ∀ mb, gw.msg? = some mb → readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) ∧
      ∃ mblk, m.blocks mb = some mblk ∧ mblk.kind = .heap ∧ mblk.perm = .rw ∧ ∃ mlen, m.strlenAt mb 0 = some mlen :=
    fun mb hm => by
      rw [hm] at hmsg_m
      obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
      exact ⟨hmf, mblk, hmb, hmk, hmp, ml, hml⟩
  have hpathB : ∃ pblk, m.blocks gw.pathBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      ∃ plen, m.strlenAt gw.pathBid 0 = some plen := ⟨pblk, hpb, hpk, hpp, plen, hplen⟩
  have J := fun {m3 : Mem} {os3 : OSState} E3 F3 hkeep3 hgone3 hdrop3 =>
    gzwa_cw_J (r := r) (m3 := m3) (os3 := os3) h hpref hprec hgwE hmodeE hbid A0 hsub5 hlib hnd hfresh hpath_f
      hpathB herrF hmsgN hmsgS hb2' hfdF E3 F3 hkeep3 hgone3 hdrop3
  refine ⟨_, _, BitVec.ofInt 32 direct, ((gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (readVal_of_readField?_schema hok rfl (by gz_schema_field_tac) hszF)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (readVal_of_readField?_schema hok rfl (by gz_schema_field_tac) hdirF),
    by simp [FieldVals.set]; rfl, by simp [FieldVals.set]; rfl, fun hw => ?_, fun hw hd => ?_, fun hw hd => ?_⟩
  · -- `size == 0`
    have hs0 : size = 0 := by
      have hsz32 : size < 2 ^ 32 := by rcases b5 with h0 | h0 <;> omega
      have := congrArg BitVec.toNat hw
      simp at this
      try simp only [IntKind.bits, Nat.reducePow] at this
      omega
    subst hs0
    obtain ⟨hin0, hout0, hst0, _⟩ := hsz0 rfl
    exact J (GzrpEff.refl gw m os) (GzrpGzFrame.refl hgz_blk) (fun _ _ => rfl)
      (fun b hb => by simp [hin0, hout0, hst0, GzWitness.streamOwnedList] at hb) hdrop5
  all_goals
    have hpos : 0 < size := by
      rcases Nat.eq_zero_or_pos size with h0 | h0
      · subst h0; exact absurd rfl hw
      · exact h0
    obtain ⟨hdir, _, inBid, inBlk, hin, hib, hik, _, _, _, hinF, _, hd1, hd0⟩ := hwrite ⟨hpos, rfl⟩
    have hgzO : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    have herr0 : os.errnoBlk = os0.errnoBlk := hlib.2.2.errnoBlkEq
    have hne_err : ∀ b ∈ gw.ownedList, b ≠ os.errnoBlk := fun b hb => by rw [herr0]; exact (hfresh b hb).2
    have hinS : inBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hin]
    have hpa_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
      dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hpa_ib : gw.pathBid ≠ inBid := fun he => by
      simp only [GzWitness.ownedList] at hnd
      exact gzrp_disj (List.nodup_append.mp (List.nodup_append.mp hnd).1).1 (a := gw.pathBid) (by simp)
        (by simp [hin, he])
  · -- `direct == 0`: `deflateEnd(&state->strm); free(state->out); free(state->in);`
    have hd00 : direct = 0 := by
      rcases hdir with h0 | h1
      · exact h0
      · subst h1; exfalso; have := congrArg BitVec.toNat hd; simp at this; exact absurd this (by decide)
    obtain ⟨outBid, dw, outBlk, _, _, _, hout, hst, hob, hok', _, _, _, houtF, hdsi, _⟩ := hd0 hd00
    have hiwS : ∀ b ∈ dw.ownedList, b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? :=
      fun b hb => by simp [hst, GzWitness.streamOwnedList, hb]
    have houS : outBid ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream? := by simp [hout]
    have hgz_niw : gw.gzBid ∉ dw.ownedList := fun hm => (gw_owned_other_ne hnd (hiwS _ hm)).2.1 rfl
    have hob_niw : outBid ∉ dw.ownedList := fun hm =>
      Zlib.Proof.Gzread.gzr_ne_out_stream hnd hout (b := outBid) (by simp [hst, GzWitness.streamOwnedList, hm]) rfl
    have hib_niw : inBid ∉ dw.ownedList := fun hm => by
      simp only [GzWitness.ownedList] at hnd
      exact gzrp_disj hnd (a := inBid) (by simp [hin]) (by simp [hst, GzWitness.streamOwnedList, hm])
    have hib_ob : inBid ≠ outBid := Zlib.Proof.Gzread.gzr_ne_out_pre hnd hout (by simp [hin])
    have hpa_niw : gw.pathBid ∉ dw.ownedList := fun hm => by
      simp only [GzWitness.ownedList] at hnd
      exact gzrp_disj hnd (a := gw.pathBid) (by simp) (by simp [hst, GzWitness.streamOwnedList, hm])
    have hpa_ob : gw.pathBid ≠ outBid := Zlib.Proof.Gzread.gzr_ne_out_pre hnd hout (by simp)
    have hpaO : gw.pathBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    have hK : ∀ b, (b = gw.pathBid ∨ gw.msg? = some b) →
        b ≠ gw.gzBid ∧ b ∉ dw.ownedList ∧ b ≠ outBid ∧ b ≠ inBid ∧ b ≠ os.errnoBlk := by
      rintro b (rfl | hm)
      · exact ⟨hpa_gz, hpa_niw, hpa_ob, hpa_ib, hne_err _ hpaO⟩
      · refine ⟨fun he => ?_, fun hb => ?_, fun he => ?_, fun he => ?_,
          hne_err _ (by simp [GzWitness.ownedList, hm])⟩
        · subst he; dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [hm])
        · exact Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm (hiwS b hb) rfl
        · exact Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm houS he.symm
        · exact Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm hinS he.symm
    have htc : TypedCell prog.tags m (.ptr gw.gzBid 136) (.structTy "z_stream_s") :=
      Zlib.Proof.gzL_structAt_typedCell_zStream (gzStrm_structAt h
        (gzState_to_structAt_empty h hgz_blk hpath_f))
    refine ⟨?_, fun rv1 m1 os1 hpo1 => ?_⟩
    · show (deflateEndSpec h userExt).spec.pre m os [.ptr gw.gzBid 136]
      rw [(deflateEndSpec h userExt).pre_eq]
      exact ⟨hlib, _, gw.gzBid, 136, dw, rfl, rfl, htc, hdsi, hgz_niw,
        fun b hb => hfresh b (by simp [GzWitness.ownedList, hst, GzWitness.streamOwnedList, hb])⟩
    change (deflateEndSpec h userExt).spec.post m os [.ptr gw.gzBid 136] rv1 m1 os1 at hpo1
    rw [(deflateEndSpec h userExt).post_eq] at hpo1
    obtain ⟨_, sb, soff, dw1, hargs1, hdsi1, LE1⟩ := hpo1
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs1
    obtain ⟨rfl, rfl⟩ := hargs1
    have e1 : dw1 = dw := Zlib.Proof.deflateStateInv_unique_de hdsi1 hdsi
    subst dw1
    have hos1 : os1 = os := LE1.2.1
    subst os1
    have heff1 := LE1.to_osLocalEffect
    have h136 : (136 : Int64).toInt.toNat = 136 := by decide
    have hmr1 : ∀ r ∈ [((gw.gzBid : BlockId), (136 : Int64).toInt.toNat, (136 : Int64).toInt.toNat + 112)],
        r.1 = gw.gzBid := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl
    have E1 := (GzrpEff.refl gw m os).step heff1 (fun b hb => by
        rcases hb with ⟨r, hr, hrb⟩ | hb
        · rw [← hrb, hmr1 r hr]; exact hgzO
        · exact (hb : False).elim)
      (fun b (hb : b ∈ dw.ownedList) => by simp [GzWitness.ownedList, hst, GzWitness.streamOwnedList, hb])
      (fun _ h => h) rfl rfl
    have F1 := (GzrpGzFrame.refl (tags := prog.tags) (L := 136) hgz_blk).step h heff1 (hne_err _ hgzO) hgz_niw
      (fun _ => rfl) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; rw [h136]; exact Nat.le_refl _)
    have hkeep1 : ∀ b, b ≠ gw.gzBid → b ∉ dw.ownedList → b ≠ os.errnoBlk → (m.blocks b).isSome = true →
        m1.blocks b = m.blocks b := fun b h1 h2 h3 hs =>
      heff1.2.2.2.2.1 b hs (fun ⟨r, hr, hrb⟩ => h1 (hrb.symm.trans (hmr1 r hr))) id h2 h3 (fun _ => rfl)
    have hob1 : m1.blocks outBid = some outBlk := by
      rw [hkeep1 _ (gw_owned_other_ne hnd houS).2.1 hob_niw (hne_err _ (gw_owned_other_ne hnd houS).1) (by simp [hob])]
      exact hob
    have hib1 : m1.blocks inBid = some inBlk := by
      rw [hkeep1 _ (gw_owned_other_ne hnd hinS).2.1 hib_niw (hne_err _ (gw_owned_other_ne hnd hinS).1) (by simp [hib])]
      exact hib
    have hiwG1 : ∀ b ∈ dw.ownedList, GzrpGone m1 b := fun b hb => by
      obtain ⟨blk, hb0, _, hn⟩ := heff1.2.2.2.2.2.2.2.1 b hb
      exact ⟨hn, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb0) heff1.1⟩
    refine ⟨_, .ptr outBid 0, gzrp_structAt_of_frame h F1 hpath_f
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) (by decide) (by decide) houtF,
      by simp [FieldVals.set], Or.inr ⟨outBid, rfl⟩,
      by rw [hpref]; exact Or.inr ⟨outBid, rfl, outBlk, hob1, hok'⟩, fun rv2 m2 os2 hpo2 => ?_⟩
    obtain ⟨_, hos2, hnb2, _, hfp2⟩ := hpo2
    subst os2
    obtain ⟨hon2, hoo2⟩ := hfp2 outBid rfl
    have heff2 := OSLocalEffect.of_free_heap (os := os) hnb2 hob1 hok' hon2 hoo2
    have E2 := E1.step heff2 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = outBid) => hb ▸ (gw_owned_other_ne hnd houS).1) (fun _ h => h) rfl rfl
    have F2 := F1.step h heff2 (hne_err _ hgzO) (gw_owned_other_ne hnd houS).2.1.symm (fun _ => rfl)
      (fun r hr => by cases hr)
    have hib2 : m2.blocks inBid = some inBlk := by rw [hoo2 _ hib_ob]; exact hib1
    refine ⟨_, .ptr inBid 0, gzrp_structAt_of_frame h F2 hpath_f
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by decide) (by decide) hinF,
      by simp [FieldVals.set], Or.inr ⟨inBid, rfl⟩,
      by rw [hpref]; exact Or.inr ⟨inBid, rfl, inBlk, hib2, hik⟩, fun rv3 m3 os3 hpo3 => ?_⟩
    obtain ⟨_, hos3, hnb3, _, hfp3⟩ := hpo3
    subst os3
    obtain ⟨hin3, hio3⟩ := hfp3 inBid rfl
    have heff3 := OSLocalEffect.of_free_heap (os := os) hnb3 hib2 hik hin3 hio3
    have E3 := E2.step heff3 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = inBid) => hb ▸ (gw_owned_other_ne hnd hinS).1) (fun _ h => h) rfl rfl
    have F3 := F2.step h heff3 (hne_err _ hgzO) (gw_owned_other_ne hnd hinS).2.1.symm (fun _ => rfl)
      (fun r hr => by cases hr)
    refine J E3 F3 (fun b hb => ?_) (fun b hb => ?_)
      (fun b hb hn => (((hdrop5 b hb hn).step heff1).step heff2).step heff3)
    · obtain ⟨k1, k2, k3, k4, k5⟩ := hK b hb
      have hs : (m.blocks b).isSome = true := by
        rcases hb with rfl | hm
        · simp [hpb]
        · obtain ⟨_, mblk, hmb, _⟩ := hmsgS b hm; simp [hmb]
      rw [hio3 _ k4, hoo2 _ k3, hkeep1 _ k1 k2 k5 hs]
    · simp only [hin, hout, hst, GzWitness.streamOwnedList, Option.toList_some, List.mem_append,
        List.mem_singleton] at hb
      rcases hb with (rfl | rfl) | hb
      · exact ⟨hin3, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hib2) hnb3⟩
      · exact GzrpGone.step heff3 (⟨hon2, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hob1) hnb2⟩ : GzrpGone m2 _)
      · exact (((hiwG1 b hb).step heff2).step heff3)
  · -- `direct == 1`: `free(state->in);`
    have hd11 : direct = 1 := by
      rcases hdir with h0 | h1
      · subst h0; exact absurd rfl hd
      · exact h1
    obtain ⟨hout0, hst0⟩ := hd1 hd11
    have hK : ∀ b, (b = gw.pathBid ∨ gw.msg? = some b) → b ≠ inBid := by
      rintro b (rfl | hm)
      · exact hpa_ib
      · exact fun he => Zlib.Proof.Gzread.gzr_ne_msg_tail hnd hm hinS he.symm
    refine ⟨_, .ptr inBid 0, gzrp_structAt_of_frame h (GzrpGzFrame.refl (tags := prog.tags) (L := 136) hgz_blk) hpath_f
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by decide) (by decide) hinF,
      by simp [FieldVals.set], Or.inr ⟨inBid, rfl⟩,
      by rw [hpref]; exact Or.inr ⟨inBid, rfl, inBlk, hib, hik⟩, fun rv3 m3 os3 hpo3 => ?_⟩
    obtain ⟨_, hos3, hnb3, _, hfp3⟩ := hpo3
    subst os3
    obtain ⟨hin3, hio3⟩ := hfp3 inBid rfl
    have heff3 := OSLocalEffect.of_free_heap (os := os) hnb3 hib hik hin3 hio3
    have E3 := (GzrpEff.refl gw m os).step heff3 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = inBid) => hb ▸ (gw_owned_other_ne hnd hinS).1) (fun _ h => h) rfl rfl
    have F3 := (GzrpGzFrame.refl (tags := prog.tags) (L := 136) hgz_blk).step h heff3 (hne_err _ hgzO)
      (gw_owned_other_ne hnd hinS).2.1.symm (fun _ => rfl) (fun r hr => by cases hr)
    refine J E3 F3 (fun b hb => hio3 _ (hK b hb)) (fun b hb => ?_)
      (fun b hb hn => (hdrop5 b hb hn).step heff3)
    simp only [hin, hout0, hst0, GzWitness.streamOwnedList, Option.toList_some, Option.toList_none, List.append_nil,
      List.mem_singleton] at hb
    subst hb
    exact ⟨hin3, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hib) hnb3⟩

end Zlib.Proof.GzwriteApi
