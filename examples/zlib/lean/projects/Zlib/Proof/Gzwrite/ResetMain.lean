import Zlib.Proof.Gzwrite.ResetPost

/-! # `GzwCompResetHyp` holds (`Zlib.Proof.GzwriteResetMain`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_reset_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    GzwCompResetHyp prog gEnv m0 os0 := by
  intro m os gw flush hpre sz hsz m1 os1 hc1 hd rv m2 os2 hpo
  obtain ⟨gwY, hgY, hpY⟩ := gzw_comp_after_init_pre hpre hc1
  obtain ⟨s1, hs1, hs1p⟩ := gzw_comp_after_init_size hpre hsz hc1
  rw [← hgY] at hpre hsz hc1 hd hpo hs1 ⊢
  have hpY0 := hpY
  obtain ⟨hlib, inv, hmode, hfresh, hsv, _⟩ := hpY0
  have inv0 := inv
  obtain ⟨hnd, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩ := inv0
  rw [hmode] at f1; cases f1
  rw [hs1] at f3; cases f3
  rw [hd] at f5; cases f5
  obtain ⟨_, _, inb, inBlk, hinw, hin_m, _, _, _, _, hin_f, _, _, hdir0⟩ := hwrite ⟨hs1p, rfl⟩
  obtain ⟨ob, dw, _, _, _, _, houtw, hstrw, _, _, _, _, _, _, hdw, _, ⟨wrap0, hwrap0, hwrapnz⟩, _, _, _, _, _⟩ :=
    hdir0 rfl
  rcases hpo with ⟨hnull, _⟩ | ⟨⟨_, hos2, _, sp, sbL, soffL, dwL, hargsL, hspL, hallocL, hDSL, hSAL, _, _, hgzhL,
    hwrapL, hfldL, _, hporL, hfpL, _, _, hslL⟩, sbF, soffF, dwF, hargsF, hallocF, hLE⟩
  · simp at hnull
  cases hargsL
  injection hspL with e1 e2
  subst e1 e2
  cases hargsF
  have hAl := hdw.1.toAllocInv
  have eL := gzw_dw_unique_alloc hallocL hAl
  have eF := gzw_dw_unique_alloc hallocF hAl
  subst eL eF
  subst hos2
  have h136 : (136 : Int64).toInt.toNat = 136 := by decide
  rw [h136] at hLE
  have E12 := hLE.to_osLocalEffect
  have hgz_own : gwY.gzBid ∈ gwY.ownedList := by simp [GzWitness.ownedList]
  have hne_err : gwY.gzBid ≠ os2.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := inv.2.1
  obtain ⟨gzb2, hgzb2, hm2s, hm2a, hm2p, hm2k, _⟩ := hporL.1 gzb hgzb
  have hdw_own : ∀ b ∈ dwF.ownedList, b ∈ gwY.ownedList ∧ b ≠ gwY.gzBid := fun b hb =>
    let h := gw_owned_other_ne hnd (b := b) (by simp [hstrw, GzWitness.streamOwnedList, hb]); ⟨h.1, h.2.1⟩
  have G12 : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m2 (.ptr gwY.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gwY.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => gzw_gzfield_of_por h hporL hgzb hf hle
  have X12 := gzw_xfield_of_por h hporL hgzb
  have hH2 : HeapRwBlock m2 gwY.gzBid 248 8 :=
    ⟨gzb2, hgzb2, hm2k.trans hgzk, hm2p.trans hgzp, by rw [hm2s]; exact hgzsz, by rw [hm2a]; exact hgzal⟩
  obtain ⟨_, _, _, hpath1⟩ := inv.2.2.1
  have hS2 := gzState_to_structAt_empty h hH2 (by rw [G12 "path" _ (by gz_schema_field_tac) (by decide)]; exact hpath1)
  refine ⟨hS2, fun m3 hmut3 hr3 => ?_⟩
  have E23 : OSLocalEffect m2 m3 os2 os2 [(gwY.gzBid, 104, 108)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m2 os2 _).step_range_mem hmut3 (by rw [hgzb2]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have hne_err2 : gwY.gzBid ≠ os2.errnoBlk := hne_err
  have G23 : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "reset" →
      readField? prog.tags m3 (.ptr gwY.gzBid 0) "gz_state" fld = readField? prog.tags m2 (.ptr gwY.gzBid 0) "gz_state" fld :=
    fun fld fd hf hnr => readField?_gz_of_osLocalEffect h E23 hgzb2 hne_err2 id (fun _ => rfl) hf (fun r hr _ => by
      have := gzw_gzstate_field_reset hf hnr
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have Z23 : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m3 (.ptr gwY.gzBid 136) "z_stream_s" fld = readField? prog.tags m2 (.ptr gwY.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E23 hgzb2 hne_err2 id (fun _ => rfl) hf (fun r hr _ => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  obtain ⟨X23a, X23b⟩ := gzw_readField_x_of_eff h E23 hgzb2 hne_err2
  have hd23 : ∀ r ∈ [(gwY.gzBid, 104, 108)], r.1 = gwY.gzBid → 24 ≤ r.2.1 := fun r hr _ => by
    simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega
  have G13 : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "reset" → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gwY.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gwY.gzBid 0) "gz_state" fld :=
    fun fld fd hf hnr hle => (G23 fld fd hf hnr).trans (G12 fld fd hf hle)
  have X13 : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m3 (.ptr gwY.gzBid 0) "gzFile_s" fld = readField? prog.tags m1 (.ptr gwY.gzBid 0) "gzFile_s" fld := by
    intro fld hf
    rw [← X12 fld hf]
    rcases hf with rfl | rfl | rfl
    · exact X23a (fun r hr hrb => Nat.le_trans (by decide) (hd23 r hr hrb)) _ (Or.inl rfl)
    · exact X23a (fun r hr hrb => Nat.le_trans (by decide) (hd23 r hr hrb)) _ (Or.inr rfl)
    · exact X23b hd23
  have Z13 : ∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m3 (.ptr gwY.gzBid 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gwY.gzBid 136) "z_stream_s" fld := by
    intro fld hf
    have h1 := hfldL fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact (Z23 _ _ (by gz_schema_field_tac)).trans h1
  have hblk3 : ∀ b, b ≠ gwY.gzBid → b ∉ dwF.ownedList → (m1.blocks b).isSome = true → m3.blocks b = m1.blocks b :=
    fun b hg hd' hs => (hmut3.2.1 b hg).trans (hfpL.1 b hs (fun h' => h'.elim hg hd'))
  have hown1 : ∀ b ∈ gwY.ownedList, (m1.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := inv.owned_heap b hb; rw [hblk]; rfl
  have hnot_dw : ∀ b ∈ gwY.ownedList, b ∉ GzWitness.streamOwnedList gwY.stream? → b ∉ dwF.ownedList := fun b _ hns hd' =>
    hns (by rw [hstrw]; exact hd')
  have hdisjS : ∀ a, a ∈ (gwY.msg?.toList ++ gwY.in?.toList) ++ gwY.out?.toList → a ∉ dwF.ownedList := by
    intro a ha hm
    have hnd' := hnd
    dsimp only [GzWitness.ownedList] at hnd'
    have hr := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
    exact (List.nodup_append.mp hr).2.2 a ha a (by rw [hstrw]; exact hm) rfl
  have hp_ndw : gwY.pathBid ∉ dwF.ownedList := fun hm => by
    have hnd' := hnd
    dsimp only [GzWitness.ownedList] at hnd'
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp [hstrw, GzWitness.streamOwnedList, hm])
  have hpgz : gwY.pathBid ≠ gwY.gzBid := fun heq => by
    have hnd' := hnd; dsimp only [GzWitness.ownedList] at hnd'; exact (List.nodup_cons.mp hnd').1 (by simp [heq])
  have hinb_ng : inb ≠ gwY.gzBid := fun e => gzw_ne_in hnd hinw (b := gwY.gzBid) (by simp [GzWitness.ownedList]) e.symm
  have hinb3 : m3.blocks inb = m1.blocks inb :=
    hblk3 inb hinb_ng (hdisjS inb (by simp [hinw])) (hown1 inb (by simp [GzWitness.ownedList, hinw]))
  obtain ⟨gzb3, hgzb3, hme3, _⟩ := hmut3.2.2 gzb2 hgzb2
  have hst_ne : dwF.stBid ≠ gwY.gzBid := (hdw_own _ (.head _)).2
  have hstb := hmut3.2.1 _ hst_ne
  have mkInv : ∀ cI', (∀ blk1, m1.blocks inb = some blk1 → cI' = true →
        ∃ nextIn availIn,
          readField? prog.tags m3 (.ptr gwY.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
          readNatField? prog.tags m3 (.ptr gwY.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
          ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * s1, nextIn = .ptr inb (Int64.ofNat o))) ∨
           (∃ o : Nat, nextIn = .ptr inb (Int64.ofNat o) ∧ o + availIn ≤ 2 * s1 ∧
             ∀ j < availIn, ∃ u : UInt8, blk1.bytes (o + j) = .byte u))) →
      GzStateInvBase true true cI' prog.tags gEnv m3 gwY := fun cI' hcl =>
    gzwInv_transfer_strm inv hmode hs1 hs1p hin_f (fun fld fd hf _ hle _ hnr => G13 fld fd hf hnr hle)
      (fun fld hf => X13 fld (hf.elim Or.inl (fun h => Or.inr (Or.inl h))))
      (fun s p hs hp => ⟨s, p, by
          unfold readIntField? at hs ⊢; rw [G13 "skip" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hs,
        by unfold readIntField? at hp ⊢; rw [X13 "pos" (Or.inr (Or.inr rfl))]; exact hp, rfl,
        gzw_skip_nonneg inv s hs, Int.le_refl _⟩)
      (fun dw' hst => by
        rw [hstrw] at hst; injection hst with hst; injection hst with hst; subst hst
        refine ⟨DeflateStateInv.congr_blocks (fun b hb => hmut3.2.1 b (hdw_own b hb).2)
            ⟨Z23 "state" _ (by gz_schema_field_tac), Z23 "zalloc" _ (by gz_schema_field_tac),
             Z23 "zfree" _ (by gz_schema_field_tac), Z23 "opaque" _ (by gz_schema_field_tac),
             Z23 "adler" _ (by gz_schema_field_tac)⟩ hDSL,
          by rw [readField?_congr_block prog.tags hstb]; exact hgzhL, ?_, ?_, hslL.congr_block hstb⟩
        · have hw2 := hwrapL wrap0 hwrap0
          refine ⟨_, by rw [readIntField?_congr_block prog.tags hstb]; exact hw2, ?_⟩
          split <;> omega
        · obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1'⟩, ⟨d1, hd1⟩⟩ := hSAL
          exact ⟨⟨a1, by unfold readNatField? at ha1 ⊢; rw [Z23 "total_in" _ (by gz_schema_field_tac)]; exact ha1⟩,
            ⟨b1, by unfold readNatField? at hb1 ⊢; rw [Z23 "total_out" _ (by gz_schema_field_tac)]; exact hb1⟩,
            ⟨c1, by unfold readNatField? at hc1' ⊢; rw [Z23 "adler" _ (by gz_schema_field_tac)]; exact hc1'⟩,
            ⟨d1, by unfold readIntField? at hd1 ⊢; rw [Z23 "data_type" _ (by gz_schema_field_tac)]; exact hd1⟩⟩)
      (Z13 "next_out" (by simp)) (Z13 "avail_out" (by simp))
      ⟨gzb3, hgzb3, (hme3.2.2.2.1.trans hm2k).trans hgzk, (hme3.2.2.1.trans hm2p).trans hgzp,
        by rw [hme3.1, hm2s]; exact hgzsz, by rw [hme3.2.1, hm2a]; exact hgzal⟩
      (hblk3 _ (fun e => hpgz e) hp_ndw (hown1 _ (by simp [GzWitness.ownedList])))
      (fun ob' ho => hblk3 ob' (gw_owned_other_ne hnd (by simp [ho])).2.1 (hdisjS ob' (by simp [ho]))
        (hown1 ob' (by simp [GzWitness.ownedList, ho])))
      (fun mb hm => hblk3 mb (fun e => by
          have hnd' := hnd; dsimp only [GzWitness.ownedList] at hnd'; rw [hm, e] at hnd'
          simp only [Option.toList_some, List.cons_append] at hnd'; exact (List.nodup_cons.mp hnd').1 (by simp))
        (hdisjS mb (by simp [hm])) (hown1 mb (by simp [GzWitness.ownedList, hm])))
      (fun blk1 hb1 => ⟨blk1, by rw [hinb3]; exact hb1, BlockMetaEq.refl _, hcl blk1 hb1⟩) ⟨0, hr3⟩
  have Etot := gzw_osEff_congr (a2 := fun _ => False) (f2 := fun _ => False)
    (fun b => ⟨fun h => by rcases h with ⟨h, _⟩ | h <;> exact h.elim, False.elim⟩)
    (fun b => ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h.elim, False.elim⟩) (E12.trans E23)
  have hmode3 : readIntField? prog.tags m3 (.ptr gwY.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [G13 "mode" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hmode
  have F13 := gzw_frozenStep_localMB hpY Etot (fun b hb => by
      rcases hb with ⟨r, hr, hrb⟩ | h | h | ⟨_, h⟩
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (rw [← hrb]; exact hgz_own)
      · exact (hdw_own b h).1
      · exact h.elim
      · exact h.elim)
    (mkInv false (fun _ _ h => by cases h)) hmode3 (gzStrmMsgSafe_of_write hmode3)
  have hdir3 : readIntField? prog.tags m3 (.ptr gwY.gzBid 0) "gz_state" "direct" = some 0 := by
    unfold readIntField? at hd ⊢; rw [G13 "direct" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hd
  have hfl5 : ∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
      readField? prog.tags m3 (.ptr gwY.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gwY.gzBid 0) "gz_state" fld := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact G13 _ _ (by gz_schema_field_tac) (by decide) (by decide)
  have hpos3 : readIntField? prog.tags m3 (.ptr gwY.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m1 (.ptr gwY.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?; rw [X13 "pos" (Or.inr (Or.inr rfl))]
  have hS3 : ∃ s, readNatField? prog.tags m3 (.ptr gwY.gzBid 0) "gz_state" "size" = some s ∧ 0 < s :=
    ⟨s1, by unfold readNatField? at hs1 ⊢; rw [G13 "size" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hs1,
      hs1p⟩
  have hfr3 : ∀ b, (m1.blocks b).isSome = true → b ≠ gwY.gzBid → b ≠ os0.errnoBlk → gwY.out? ≠ some b →
      b ∉ GzWitness.streamOwnedList gwY.stream? → m3.blocks b = m1.blocks b :=
    fun b hs hg _ _ hns => hblk3 b hg (fun hd' => hns (by rw [hstrw]; exact hd')) hs
  have hniZ := Z13 "next_in" (by simp)
  have haiZ : readNatField? prog.tags m3 (.ptr gwY.gzBid 136) "z_stream_s" "avail_in" =
      readNatField? prog.tags m1 (.ptr gwY.gzBid 136) "z_stream_s" "avail_in" := by
    unfold readNatField?; rw [Z13 "avail_in" (by simp)]
  rcases hc1 with ⟨hne, hm1, hos1⟩ | ⟨h0, rv0, hpoI, hrv0⟩
  · subst hm1 hos1
    refine ⟨gwY, gwY, rfl, rfl, F13, fun sz' hs _ => ⟨hpY, rfl, fun ib hi => by rw [hinw] at hi; cases hi; exact hinb3,
      by rw [hs1] at hs; cases hs; unfold readNatField? at hs1 ⊢
         rw [G13 "size" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hs1,
      G13 "in" _ (by gz_schema_field_tac) (by decide) (by decide),
      Z13 "next_in" (by simp), by unfold readNatField?; rw [Z13 "avail_in" (by simp)]⟩, fun h0 => ?_, hpos3, hfl5, hdir3, hr3, ?_, ?_, hS3⟩
    · rw [hs1] at h0; cases h0; omega
    · obtain ⟨gwQ, hgQ, hpQ, hRD⟩ := gzw_rd_of_pre hpre hsz (Nat.pos_of_ne_zero hne)
      have e : gwQ = gwY := gzw_gw_unique hpQ.2.1 inv hgQ hpQ.2.2.1
      rw [e] at hRD
      exact gzw_rd_transfer hRD hniZ haiZ hfr3
    · exact gzw_rds_transfer (gzw_rds_of_pre hpre hsz (Nat.pos_of_ne_zero hne)) hniZ haiZ
  · obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, hflds, hposa, _, _⟩, gwb, gwb', hargsb, hfz⟩ := hpoI
    have hga : gwa.gzBid = gwY.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hgb : gwb.gzBid = gwY.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsb; exact hargsb.symm
    have hga' : gwa'.gzBid = gwY.gzBid := hsta.2.2.2.1.trans hga
    have hgb' : gwb'.gzBid = gwY.gzBid := hfz.1.2.2.2.1.trans hgb
    have hYb : gwb' = gwY := gzw_gw_unique hfz.1.2.2.2.2.2.1 inv hgb' (by rw [hgb']; exact hmode)
    subst hYb
    have T := gzw_frozenStepPost_trans ⟨hfz.1.weaken_in, hfz.2⟩ F13
    refine ⟨gwb, gwb', hgb, rfl, T, fun sz' hs hp => ?_, fun _ => mkInv true (fun blk1 hb1 _ => ?_), ?_, fun fld hf => ?_,
      hdir3, hr3, ?_, ?_, hS3⟩
    · rw [hsz, h0] at hs; cases hs; omega
    · obtain ⟨ib', blk', nI, a, hinw', _, hb', _, hni, hav, hcl⟩ :=
        gzw_inClause_of_inv hfz.1.2.2.2.2.2.1 hmode hs1 hs1p
      rw [hinw] at hinw'; cases hinw'
      rw [hb1] at hb'; cases hb'
      exact ⟨nI, a, by rw [Z13 "next_in" (by simp)]; exact hni,
        by unfold readNatField? at hav ⊢; rw [Z13 "avail_in" (by simp)]; exact hav, hcl⟩
    · rw [hga', hga] at hposa; rw [hpos3]; exact hposa
    · have := hflds fld hf; rw [hga', hga] at this; rw [hfl5 fld hf]; exact this
    · exact gzw_rd_transfer (gzw_rd_of_inv hfz.1.2.2.2.2.2.1 hfz.1.2.2.2.2.2.2.1 hs1 hs1p hfz.1.2.2.2.2.2.2.2.1)
        hniZ haiZ hfr3
    · exact gzw_rds_transfer (gzw_rds_of_inv hfz.1.2.2.2.2.2.1 hfz.1.2.2.2.2.2.2.1 hs1 hs1p hfz.1.2.2.2.2.2.2.2.2.2.1)
        hniZ haiZ

/-- **`gz_comp` against `GzCompPostC`**, with direct mode and the `reset` branch discharged; what remains is the
compressed-loop obligation `HL` and the termination hypothesis `HT`. -/
noncomputable def gzCompSpec5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (HL : GzwCompLoopHyp prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT))
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts LI) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec4 h userExt hInit2 D R A2 LI HT HL (gzw_reset_holds h)

end Zlib.Proof
