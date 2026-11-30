import Zlib.Proof.Deflate.Main.Gz.HBytes
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` HCRC_STATE — the `hcrc != 0` branch (`Zlib.Proof.DeflateMainGzHThen`)

`dmGzHThen_of : DMGzHThen`: the room test with its flush-and-return, the two CRC bytes, the `crc32` reset, and
`DMGzIfOut 4` at the end.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The state after the room test. -/
def DMHR1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mm m1 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (dw : DeflateWitness) : Prop :=
  DMStep prog gEnv m0 os0 mm m1 os sb soff dw ∧
  (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
    readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld) ∧
  m1.blocks dw.headBid = mm.blocks dw.headBid ∧
  (∃ p1 q, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some p1 ∧
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some q ∧ p1 + 2 ≤ q) ∧
  readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
  (∃ bv, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8) ∧
  TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s")

/-- What a `flush_pending` call from `mA` (`bi_valid < 8`) gives. -/
theorem dmg_fp_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {nO : Val} {aO : Nat}
    (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw) (hslA : DeflateRestSlack prog.tags mA dw)
    (hbvA : ∀ b, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8)
    (s_no : readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (s_ao : readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 mA os [.ptr sb soff] .void mB os) :
    LibGlobalsOk prog gEnv m0 os0 mB os ∧ DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw ∧
    DeflateRestSlack prog.tags mB dw ∧
    (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld) ∧
    ∃ pend pend' aO' bv L, readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some pend' ∧
      readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧
      aO' = aO - L ∧ pend' = pend - L ∧ (L = pend ∨ L = aO) ∧ L ≤ aO ∧
      (pend' = 0 → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid 0)) ∧
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8 ∧
      FramePreserved mA mB (fun b => b = sb ∨ b = dw.stBid ∨ (False ∧ b = dw.pbufBid) ∨ (L > 0 ∧ PtrBlock nO = some b)) ∧
      PreservesOutsideRange mA mB sb soff 112 := by
  obtain ⟨⟨_, _, hlib8, sp, sbF, soffF, dwF, nO7', nO8, aO7', aO8, pend, pend', bv7, bv', hargs, hpt, hinvA', hinv8,
    _, _, hstf, s_no7', s_ao7', _, s_ao8, hpd7, hpd8, hbv7r, hbv8r, hbvE, _, hlenA, hlenB, hpo8, _, _, hpor8, hfp8, _,
    _⟩, _⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinvA hinvA'; subst e5
  have eA : aO7' = aO := by rw [s_ao] at s_ao7'; exact (Option.some.inj s_ao7').symm
  have eN : nO7' = nO := by rw [s_no] at s_no7'; exact (Option.some.inj s_no7').symm
  subst eA eN
  have hb7 := hbvA _ hbv7r
  have h16 : ¬ bv7 = 16 := by omega
  have h8 : ¬ 8 ≤ bv7 := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenB hbvE hfp8
  generalize hLd : min pend aO7' = L at hlenA hlenB hfp8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hlib8, hinv8, dm_slack_ffp hslA (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv8r
      (by omega), hstf, pend, pend', aO8, bv', L, hpd7, hpd8, s_ao8, hlenA, hlenB, by rw [← hLd]; omega,
    hLd ▸ Nat.min_le_right _ _, hpo8, hbv8r, by omega, hfp8, hpor8⟩

theorem dmGzHThen_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzHThen h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs hb hoff hgz
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" ≠ some .null := by
    intro hn
    exact hinvm.2.1.2.1 (by rw [← hgzeq]; exact hn) 103 hs (by decide)
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hsym0 := hi.2.2.2.2.2.1 _ hs (by decide)
  have hpout := hi.2.2.2.2.2.2.1
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4', r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
    _, k6, _, _, _, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hobrw : ∀ nO aO ob, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, mm.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1 h2 h3 h4
    rcases (Fout nO aO h1 h2).2 with h0 | ⟨b, o, blk, hp, hb', hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb', hp'⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  have hsbne : sb ≠ os.errnoBlk := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, _, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    rw [hlib0.2.2.errnoBlkEq]; exact hne0
  have hm0sb : (m0.blocks sb).isNone = true := by
    obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact hm0
  have hbvm' : ∀ b, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 :=
    fun b hb => by rw [hbvm] at hb; injection hb with e; omega
  have hstepR : DMStep prog gEnv m0 os0 mm mm os sb soff dw :=
    dmg_step_local hinvm Fsbo hsblk s_nom s_aom (dmt_local_refl hlibm hinvm hslm)
  rw [dmg_hthen_eq]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, show dmgHRoom :: dmgHT.drop 1 = [dmgHRoom] ++ dmgHT.drop 1 from rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ m1, DMHR1 prog gEnv m0 os0 mm m1 os sb soff dw ∧
      s' = dmS sb soff flush dw.stBid lf m1 os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    refine dmg_room h userExt B r5 r2 (by omega) (fun hlt => ?_)
      (fun hle => ⟨mm, ⟨hstepR, fun _ _ => rfl, rfl, ⟨pd, pbs, r5, r2, hle⟩, hpout, ⟨bv, hbvm, hbv8⟩, Ftc⟩, rfl⟩)
    rw [dmg_hroomthen_eq]
    dsimp only [dmS]
    rw [vcStmtGen_block_cons_mk]
    refine dmg_flush_ret h userExt B
      (dmg_fpPre (dmt_local_refl hlibm hinvm hslm) Ftc hsblk hto Fsbo s_nom s_aom (Fout nOm aOm s_nom s_aom) hbvm')
      hinvm (fun mB hpo p hp hp0 mC hmC hrdC => ?_) (fun mB hpo hp0 => ?_)
    · obtain ⟨hlibB, hinvB, hslB, hTB, pend, pend', aO', _, L, hpdA, hpdB, s_aoB, hA', hP', hLc, hLle, _, _, _, _, _⟩ :=
        dmg_fp_facts hinvm hslm hbvm' s_nom s_aom hpo
      have ep : p = pend' := by rw [hpdB] at hp; exact (Option.some.inj hp).symm
      subst ep
      have epd : pend = pd := by rw [r5] at hpdA; exact (Option.some.inj hpdA).symm
      subst epd
      obtain ⟨stB, hstB, _⟩ := hinvB.owned_heap _ hstO
      have hrdCI : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
        unfold readIntField?; rw [hrdC]; rfl
      have hTl := dm_lf_rf h hmC hstB Fne
      have hl2 := dmt_local_mut_lf hlibB hinvB hslB Ffresh hmC
        (dm_inv_after_lastFlush h hinvB Fsbo Fne hmC hrdCI (by decide)) hTl hrdCI (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTl _ (by decide)]; exact hw, hw0⟩)
      have hstep := dmt_step_lfl hinvm Fsbo ⟨sblk, hsblk, hsbp⟩ (fun nO h' => (Fout nO aOm h' s_aom).1) hobrw
        (dmt_local_refl hlibm hinvm hslm) hbvm' hpo hl2
      have hSC : mC.blocks sb = mB.blocks sb := hmC.2.1 sb hsbst
      have haoC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
        rw [readNatField?_congr_block _ hSC, s_aoB]; congr 1; omega
      exact dmg_ret_post hmid hinv3 Fwr3 Fin3 hA3 hgz3 hstep haoC f1 (dmt_lf3 hinv3 hrd)
        (dmtXEC_hdr hinv3 haoC hTl hTB hs (by decide) hsym0)
    · obtain ⟨hlibB, hinvB, hslB, hTB, pend, pend', aO', bvB, L, hpdA, hpdB, s_aoB, hA', hP', hLc, hLle, hpoB,
        hbvB, hbvB8, hfpB, hporB⟩ := dmg_fp_facts hinvm hslm hbvm' s_nom s_aom hpo
      have ep : pend' = 0 := by rw [hpdB] at hp0; exact Option.some.inj hp0
      have hstepB := dmt_step_lfl hinvm Fsbo ⟨sblk, hsblk, hsbp⟩ (fun nO h' => (Fout nO aOm h' s_aom).1) hobrw
        (dmt_local_refl hlibm hinvm hslm) hbvm' hpo (dmt_local_refl hlibB hinvB hslB)
      have hhdB : mB.blocks dw.headBid = mm.blocks dw.headBid := by
        obtain ⟨hblk, hhb, _⟩ := hinvm.owned_heap _ hhdO
        refine hfpB.1 _ (by rw [hhb]; rfl) ?_
        rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
        · exact Fsbo (e ▸ hhdO)
        · exact hsthd e.symm
        · exact hf
        · exact (Fout _ _ s_nom s_aom).1 _ e (Or.inl hhdO)
      have hpbsB : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbs := by
        unfold readNatField? at r2 ⊢; rw [hTB _ (by decide)]; exact r2
      show (fun s' => ∃ m1, DMHR1 prog gEnv m0 os0 mm m1 os sb soff dw ∧ s' = dmS sb soff flush dw.stBid lf m1 os)
        (((dmS sb soff flush dw.stBid lf mB os).exitBlock 4 0))
      rw [dmg_exit]
      refine ⟨mB, ⟨hstepB, hTB, hhdB, ⟨0, pbs, by rw [hpdB, ep], hpbsB, by omega⟩, hpoB ep, ⟨bvB, hbvB, hbvB8⟩,
        typedCell_of_meta_dr hporB.1 Ftc⟩, rfl⟩
  rintro s' ⟨m1, ⟨hstep1, hT1, hhd1, ⟨p1, q1, hp1, hq1, hroom⟩, hpo1, ⟨bv1, hbv1, hbv18⟩, htc1⟩, rfl⟩
  have hinv1 := hstep1.2.1
  have hlib1 := hstep1.1
  have hstep1c := hstep1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, nO1, _, aO1, _, _, s_no1, s_ao1, _, _, _, _, _, _, hsl1, _⟩ := hstep1c
  have hsym1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField? at hsym0 ⊢; rw [hT1 _ (by decide)]; exact hsym0
  refine dmg_hbytes h userExt B hinv1 hlib1 Fsbo hp1 hq1 hroom hpo1 hbv1 hbv18 hsym1 htc1 hs0 hs1
    (fun m2 m7 m4 bv' hbo hro hmut hrd => ?_)
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
  obtain ⟨sblk1, hsb1, hsbp1⟩ : ∃ blk, m1.blocks sb = some blk ∧ blk.perm = .rw := by
    rcases htc1 with ⟨b, o, blk, hp, hb', hperm, _⟩; cases hp; exact ⟨blk, hb', hperm⟩
  have hl12 := dmt_local_bytes hsl1 hbo.1 hbo.2.1 hbo.2.2.2.1 hbo.2.2.2.2.1 hbo.2.2.2.2.2.2.1
  have hst12 := dmg_step_local hinv1 Fsbo hsb1 s_no1 s_ao1 hl12
  have hpbO' : dw.pbufBid ∈ dw.ownedList := hpbO
  have hS2 : m2.blocks sb = m1.blocks sb :=
    dmt_local_blk hl12 (by simp [hsb1]) hsbst (fun e => Fsbo (e ▸ hpbO'))
  have hinv2 := hbo.2.1
  have hsb2 : m2.blocks sb = some sblk1 := hS2.trans hsb1
  have hlt2 : ∀ b, (m2.blocks b).isSome = true → b < m2.nextBlock := fun b hb => by
    cases hm : m2.blocks b with
    | none => simp [hm] at hb
    | some _ => exact lt_nextBlock_of_some hm
  have h72 : ∀ b, (m2.blocks b).isSome = true → m7.blocks b = m2.blocks b := fun b hb => hro.2.1 b (hlt2 b hb)
  have h42 : ∀ b, b ≠ sb → (m2.blocks b).isSome = true → m4.blocks b = m2.blocks b :=
    fun b hb hs' => (hmut.2.1 b hb).trans (h72 b hs')
  have hsb7 : m7.blocks sb = some sblk1 := (h72 sb (by simp [hsb2])).trans hsb2
  have hzs := dmg_zs_rf h hmut hsb7 hsbne hs0 hs1
  have hZ : ∀ fld, fld ≠ "adler" → readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => (hzs fld hf).trans (readField?_congr_block _ (h72 sb (by simp [hsb2])))
  have hadl : ∃ c, readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "adler" = some c :=
    ⟨bv'.toNat, by unfold readNatField?; rw [hrd]; simp [IntKind.signed]⟩
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw := by
    refine dmg_inv_adler (fun b hb => ?_) ⟨hZ _ (by decide), hZ _ (by decide), hZ _ (by decide), hZ _ (by decide)⟩
      hadl hinv2
    obtain ⟨blk, hblk, _⟩ := hinv2.owned_heap b hb
    exact h42 b (fun e => Fsbo (e ▸ hb)) (by simp [hblk])
  have hle24 := LocalEffect.trans_noAlloc (mr := [(sb, soff.toInt.toNat + 96, soff.toInt.toNat + 104)])
    (S := fun _ => False) (LocalEffect.of_roExt (os := os) hro)
    (LocalEffect.of_memMutRange (os := os) hmut (by simp [hsb7]))
    (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ _ h => h) (fun _ h => False.elim (touchesBlock_nil _ h))
    (fun _ h => h) (fun _ h => h) (fun _ h => h)
  have hlib4 : LibGlobalsOk prog gEnv m0 os0 m4 os := LocalEffect.to_libGlobalsOk hbo.1 hle24 (fun b hb _ =>
    ⟨fun ht => by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp hm0sb] at hb; simp at hb, id, id⟩)
  have hs2 : (m2.blocks sb).isSome = true := by simp [hsb2]
  have s_no2 : readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "next_out" = some nO1 := by
    rw [readField?_congr_block _ hS2]; exact s_no1
  have s_ao2 : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 := by
    rw [readNatField?_congr_block _ hS2]; exact s_ao1
  have hst24 := dmg_step_adl h hinv2 Fsbo hsb2 hsbp1 hsbne hs0 hs1 hro hmut hlib4 hinv4 hadl hl12.2.2.1 s_no2 s_ao2
  have hstep4 := dmg_step_trans hwrA (dmg_step_trans hwrA hstep1 hst12) hst24
  -- state fields
  obtain ⟨st2, hst2b, _⟩ := hinv2.owned_heap _ hstO
  have hSt4 : m4.blocks dw.stBid = m2.blocks dw.stBid := h42 _ (Ne.symm hsbst) (by simp [hst2b])
  have hT4 : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (readField?_congr_block _ hSt4).trans ((hbo.2.2.2.1 fld (fun e => hf (by rw [e]; simp))).trans (hT1 fld hf))
  have hT4N : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT4 fld hf]
  have hT4I : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hT4 fld hf]
  have hpo4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) :=
    (readField?_congr_block _ hSt4).trans ((hbo.2.2.2.1 _ (by decide)).trans hpo1)
  have hhd4 : m4.blocks dw.headBid = mm.blocks dw.headBid := by
    obtain ⟨hblk, hhb, _⟩ := hinv1.owned_heap _ hhdO
    have e1 : m2.blocks dw.headBid = m1.blocks dw.headBid :=
      dmt_local_blk hl12 (by simp [hhb]) (Ne.symm hsthd) hpbst
    exact (h42 _ (fun e => Fsbo (e ▸ hhdO)) (by rw [e1, hhb]; rfl)).trans (e1.trans hhd1)
  have hx4 : DMExtra prog gEnv m0 m4 [.ptr sb soff, .int .i32 flush] := by
    refine dmg_extra_tr hxm hinvm hinv4 (fun fld hm => ?_) (fun z hz => ?_) hhd4 (fun _ => hpo4)
    · simp only [dmgXFields, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hT4 _ (by decide)
    · have e2 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "bi_valid" =
          readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" := by
        unfold readIntField?; rw [readField?_congr_block _ hSt4, hbo.2.2.2.1 _ (by decide)]
      rw [e2] at hz
      have := dm_int_le_nat hz hbv1
      omega
  have hs4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" = some 103 :=
    (hT4I _ (by decide)).trans hs
  refine ⟨m4, ⟨dmg_mid_step hmid hinv3 Fwr3 Fin3 hgz3 hstep4 hinv4 hx4
    ((hT4I _ (by decide)).trans hmid.2.2.2.2.1) (by rw [hs4]; decide) ((hT4N _ (by decide)).trans hsym0), hs4, fun h4 => absurd h4 (by decide),
    fun hg => absurd hg hgz3, (hT4N _ (by decide)).trans hsym0, hpo4⟩, by simp [dmS, dmRegs3, SymState.exitBlock]⟩
