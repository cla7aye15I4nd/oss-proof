import Zlib.Proof.Deflate.Main.Gz.ElseP
import Zlib.Proof.Deflate.Main.Gz.NullF
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` GZIP_STATE with a header — `DMGzElseFin` proved (`Zlib.Proof.DeflateMainGzElseF`)

The header is not `NULL`, so the progress clauses are vacuous.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_gzi_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 64 72) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "gzindex" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
      readField? prog.tags mc (.ptr st 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "gzindex") (s := internalStateSchema)
      (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

theorem dmGzElseFin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzElseFin prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hbo hb ho hgz2 m4 hb4 m5 h5 m6 h6 m8 hm8 hr8 m9 hm9 hr9
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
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
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  -- the adler step mm → m1
  obtain ⟨⟨m7, hro, hmut1⟩, hadl1, hinv1, hlib1⟩ := ha
  have hltm : ∀ b, (mm.blocks b).isSome = true → b < mm.nextBlock := fun b hb' => by
    cases hm : mm.blocks b with
    | none => simp [hm] at hb'
    | some _ => exact lt_nextBlock_of_some hm
  have h71 : ∀ b, (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b := fun b hb' => hro.2.1 b (hltm b hb')
  have h1m : ∀ b, b ≠ sb → (mm.blocks b).isSome = true → m1.blocks b = mm.blocks b :=
    fun b hb' hs' => (hmut1.2.1 b hb').trans (h71 b hs')
  have hsb7 : m7.blocks sb = some sblk := (h71 sb (by simp [hsblk])).trans hsblk
  have hZ1 : ∀ fld, fld ≠ "adler" → readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => (dmg_zs_rf h hmut1 hsb7 hsbne hs0 hs1 fld hf).trans (readField?_congr_block _ (h71 sb (by simp [hsblk])))
  have hZ1N : ∀ fld, fld ≠ "adler" → readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => by unfold readNatField?; rw [hZ1 fld hf]
  have hst01 := dmg_step_adl h hinvm Fsbo hsblk hsbp hsbne hs0 hs1 hro hmut1 hlib1 hinv1 hadl1 hslm s_nom s_aom
  obtain ⟨stb, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hsl1 : DeflateRestSlack prog.tags m1 dw := DeflateRestSlack.congr_block hS1 hslm
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hmut1.2.2 _ hsb7
  have s_no1 := (hZ1 "next_out" (by decide)).trans s_nom
  have s_ao1 := (hZ1N "avail_out" (by decide)).trans s_aom
  have htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s") :=
    typedCell_of_meta_dr (fun blk hb' => by
      rw [hsblk] at hb'; cases hb'
      exact ⟨sblk1, hsb1, hmeta1.1, hmeta1.2.1, hmeta1.2.2.1, hmeta1.2.2.2.1, hmeta1.2.2.2.2⟩) Ftc
  have hout1 : ∀ nO aO, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧ (aO = 0 ∨ Writable m1 nO aO) := by
    intro nO aO h1' h2'
    rw [hZ1 _ (by decide)] at h1'; rw [hZ1N _ (by decide)] at h2'
    obtain ⟨hd', hw⟩ := Fout nO aO h1' h2'
    refine ⟨hd', hw.imp id (fun hw' => writable_congr_dr (fun b hb' => ?_) hw')⟩
    rcases hw' with ⟨b', o, blk, hp, hb'', _, _⟩; subst hp
    simp only [PtrBlock, Option.some.injEq] at hb'; subst hb'
    exact h1m _ (fun e => hd' _ rfl (Or.inr e)) (by simp [hb''])
  have hobrw1 : ∀ nO aO ob, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, m1.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob h1' h2' h3 h4
    rcases (hout1 nO aO h1' h2').2 with h0 | ⟨b, o, blk, hp, hb', hp', _⟩
    · exact absurd h0 h3
    · subst hp; simp only [PtrBlock, Option.some.injEq] at h4; subst h4; exact ⟨blk, hb', hp'⟩
  -- the gzip header pointer
  have hhdrm := hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; simp)
  obtain ⟨owned, hd, _, _, hown, hgzm, _, _, hphase⟩ := id hhdrm
  obtain ⟨hready, hcase⟩ := hphase _ hs (by decide) (by decide)
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hT2 : ∀ fld, fld ≠ "pending" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (hbo.2.2.2.1 fld hf).trans (readField?_congr_block _ hS1)
  have hgzm2 := (hT2 "gzhead" (by decide)).trans hgzm
  rw [hgzm2] at hgz2; injection hgz2 with e; subst e
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) := by
    rw [hgzeq]; exact hgzm
  rcases hcase with h0 | ⟨hdS, _, _⟩
  · cases h0
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  -- local steps m1 → m5
  have hl12 := dmt_local_bytes hsl1 hbo.1 hbo.2.1 hbo.2.2.2.1 hbo.2.2.2.2.1 hbo.2.2.2.2.2.2.1
  have hl24 := dmt_local_bytes hl12.2.2.1 hb4.1 hb4.2.1 hb4.2.2.2.1 hb4.2.2.2.2.1 hb4.2.2.2.2.2.2.1
  have hl45 : DMLocal prog gEnv m0 os0 m4 m5 os sb soff dw := by
    rcases h5 with rfl | h5
    · exact dmt_local_refl hb4.1 hb4.2.1 hl24.2.2.1
    · exact dmt_local_bytes hl24.2.2.1 h5.1 h5.2.1 h5.2.2.2.1 h5.2.2.2.2.1 h5.2.2.2.2.2.2.1
  have hT5 : ∀ fld, fld ≠ "pending" → readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := by
    rcases h5 with rfl | h5
    · exact hb4.2.2.2.1
    · exact fun f hf => (h5.2.2.2.1 f hf).trans (hb4.2.2.2.1 f hf)
  have hl15 := dmt_local_trans (dmt_local_trans hl12 hl24) hl45
  have hinv5 := hl15.2.1
  have hlib5 := hl15.1
  have hst05 := dmg_step_trans hwrA hst01 (dmg_step_local hinv1 Fsbo hsb1 s_no1 s_ao1 hl15)
  have hS5 : m5.blocks sb = m1.blocks sb := dmt_local_blk hl15 (by simp [hsb1]) hsbst hsbpb
  have s_no5 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_out" = some nOm := by
    rw [readField?_congr_block _ hS5]; exact s_no1
  have s_ao5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_out" = some aOm := by
    rw [readNatField?_congr_block _ hS5]; exact s_ao1
  -- m5 → m6
  obtain ⟨hst56, hlib6, hinv6, hB56, hZ56⟩ : DMStep prog gEnv m0 os0 m5 m6 os sb soff dw ∧
      LibGlobalsOk prog gEnv m0 os0 m6 os ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧
      (∀ b, b ≠ sb → (m5.blocks b).isSome = true → m6.blocks b = m5.blocks b) ∧
      (∀ fld, fld ≠ "adler" → readField? prog.tags m6 (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld) := by
    rcases h6 with rfl | ⟨⟨m7', hro', hmut'⟩, hadl6, hinv6, hlib6⟩
    · exact ⟨dmg_step_local hinv5 Fsbo (hS5.trans hsb1) s_no5 s_ao5 (dmt_local_refl hlib5 hinv5 hl15.2.2.1),
        hlib5, hinv5, fun _ _ _ => rfl, fun _ _ => rfl⟩
    have h7' : ∀ b, (m5.blocks b).isSome = true → m7'.blocks b = m5.blocks b := fun b hb' => by
      cases hm : m5.blocks b with
      | none => simp [hm] at hb'
      | some _ => exact (hro'.2.1 b (lt_nextBlock_of_some hm)).trans hm
    refine ⟨dmg_step_adl h hinv5 Fsbo (hS5.trans hsb1) (hmeta1.2.2.1.trans hsbp) hsbne hs0 hs1 hro' hmut' hlib6 hinv6
      hadl6 hl15.2.2.1 s_no5 s_ao5, hlib6, hinv6, fun b hb' hs' => (hmut'.2.1 b hb').trans (h7' b hs'),
      fun fld hf => ?_⟩
    have hsb7' : m7'.blocks sb = some sblk1 := (h7' sb (by simp [hS5, hsb1])).trans (hS5.trans hsb1)
    exact (dmg_zs_rf h hmut' hsb7' hsbne hs0 hs1 fld hf).trans
      (readField?_congr_block _ (h7' sb (by simp [hS5, hsb1])))
  obtain ⟨st5, hst5, _⟩ := hinv5.owned_heap _ hstO
  have hS65 : m6.blocks dw.stBid = m5.blocks dw.stBid := hB56 _ (Ne.symm hsbst) (by simp [hst5])
  have hsl6 : DeflateRestSlack prog.tags m6 dw := DeflateRestSlack.congr_block hS65 hl15.2.2.1
  -- m6 → m9
  obtain ⟨st6, hst6, _⟩ := hinv6.owned_heap _ hstO
  have hTg := dmg_gzi_rf h hm8 hst6 Fne
  have hinv8 := dmg_inv_after_gzidx h hinv6 Fsbo Fne hm8 (g := 0) (by unfold readNatField?; rw [hr8]; rfl)
  have hl68 := dmt_local_mut "gzindex" hlib6 hinv6 hsl6 Ffresh hm8 hinv8 hTg (by simp [restSlackFields])
    (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTg _ (by decide)]; exact hw, hw0⟩)
  obtain ⟨st8, hst8, _⟩ := hinv8.owned_heap _ hstO
  have hTs := dm_st_rf h hm9 hst8 Fne
  have hs9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some 69 := by
    unfold readIntField?; rw [hr9]; rfl
  -- the state fields m9 vs mm
  have hTF : ∀ fld, fld ≠ "pending" → fld ≠ "status" → fld ≠ "gzindex" →
      readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := fun f h1 h2 h3 =>
    (hTs f h2).trans ((hTg f h3).trans ((readField?_congr_block _ hS65).trans ((hT5 f h1).trans (hT2 f h1))))
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv := by
    unfold readNatField? at hbvm ⊢; rw [hTF _ (by decide) (by decide) (by decide)]; exact hbvm
  have hgz9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) :=
    (hTF _ (by decide) (by decide) (by decide)).trans hgzm
  have hinv9 := dmg_inv_after_statusK h hinv8 Fsbo Fne hm9 hs9 (by decide)
    (fun _ z hz => by
      have := dm_int_le_nat hz hbv9
      omega)
    (fun hg => by rw [hgz9] at hg; cases hg)
    (fun _ => by
      have e8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "status" =
          readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" := by
        unfold readIntField?
        rw [hTg "status" (by decide), readField?_congr_block _ hS65, hT5 _ (by decide), hT2 _ (by decide)]
      rw [e8, (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57)]; simp)
  have hl89 := dmt_local_mut_st hl68.1 hinv8 hl68.2.2.1 Ffresh hm9 hinv9 hTs hs9 (fun _ => by unfold readNatField?; rw [← hTs "sym_next" (by decide), hTF "sym_next" (by decide) (by decide) (by decide)]; exact (hi.2.2.2.2.2.1 _ hs (by decide))) ⟨by decide, by decide⟩ (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hl69 := dmt_local_trans hl68 hl89
  obtain ⟨sbk6, hsb6⟩ : ∃ sbk6, m6.blocks sb = some sbk6 := by
    rcases h6 with rfl | ⟨⟨m7', hro', hmut'⟩, _⟩
    · exact ⟨_, hS5.trans hsb1⟩
    · have hsb7' : m7'.blocks sb = some sblk1 := (hro'.2.1 sb (lt_nextBlock_of_some (hS5.trans hsb1))).trans
        (hS5.trans hsb1)
      obtain ⟨b6, hb6, _⟩ := hmut'.2.2 _ hsb7'
      exact ⟨b6, hb6⟩
  have hS96 : m9.blocks sb = m6.blocks sb := dmt_local_blk hl69 (by simp [hsb6]) hsbst hsbpb
  have hZF : ∀ fld, fld ≠ "adler" → readField? prog.tags m9 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld := fun f hf =>
    (readField?_congr_block _ hS96).trans ((hZ56 f hf).trans ((readField?_congr_block _ hS5).trans (hZ1 f hf)))
  have s_no6 : readField? prog.tags m6 (.ptr sb soff) "z_stream_s" "next_out" = some nOm :=
    (hZ56 _ (by decide)).trans s_no5
  have s_ao6 : readNatField? prog.tags m6 (.ptr sb soff) "z_stream_s" "avail_out" = some aOm := by
    unfold readNatField? at s_ao5 ⊢; rw [hZ56 _ (by decide)]; exact s_ao5
  have hst09 := dmg_step_trans hwrA (dmg_step_trans hwrA hst05 hst56)
    (dmg_step_local hinv6 Fsbo hsb6 s_no6 s_ao6 hl69)
  -- blocks other than the state, the pending buffer and the stream
  have hBF : ∀ b, b ≠ sb → b ≠ dw.stBid → b ≠ dw.pbufBid → (mm.blocks b).isSome = true →
      m9.blocks b = mm.blocks b := by
    intro b h1 h2 h3 h4
    have e1 := h1m b h1 h4
    have e5 : m5.blocks b = m1.blocks b := dmt_local_blk hl15 (by rw [e1]; exact h4) h2 h3
    have e6 := hB56 b h1 (by rw [e5, e1]; exact h4)
    have e9 : m9.blocks b = m6.blocks b := dmt_local_blk hl69 (by rw [e6, e5, e1]; exact h4) h2 h3
    exact e9.trans (e6.trans (e5.trans e1))
  have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hst09 (by
    intro aI aI' aO aO'' wrap0 hd0 _ _ _ _ _ h6'
    have hnn : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6'; cases h6'
    exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide), fun hn => absurd hn hnn,
      fun hn => absurd hn hnn⟩)
  obtain ⟨hdb, hdbS, _⟩ := hinvm.owned_heap _ hhdO
  have hhd9 : m9.blocks dw.headBid = mm.blocks dw.headBid :=
    hBF _ (fun e => Fsbo (e ▸ hhdO)) (Ne.symm hsthd) hpbst (by simp [hdbS])
  have hpo9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) :=
    (hTF _ (by decide) (by decide) (by decide)).trans hi.2.2.2.2.2.2.1
  have hxB : DMExtra prog gEnv m0 m9 [.ptr sb soff, .int .i32 flush] := by
    refine dmg_extra_tr hxm hinvm hinv9 (fun fld hm => ?_) (fun z hz => ?_) hhd9 (fun _ => hpo9)
    · simp only [dmgXFields, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hTF _ (by decide) (by decide) (by decide)
    · have := dm_int_le_nat hz hbv9
      omega
  have hlf9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    have := hmid.2.2.2.2.1
    unfold readIntField? at this ⊢; rw [hTF "last_flush" (by decide) (by decide) (by decide)]; exact this
  have hgi9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0 := by
    unfold readNatField?; rw [hTs _ (by decide), hr8]; rfl
  refine ⟨⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ _ _ _ _ _ _ => ?_, hinv9, hxB, hlf9,
      hmid.2.2.2.2.2.1, fun h6' => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hst09.errno (hmid.errno he)⟩, by rw [hs9]; decide,
      fun hh => by rcases hh with e | e | e <;> (rw [hs9] at e; injection e with e'; exact absurd e' (by decide)),
      fun _ => dmg_hdr_tr hhdrm ⟨_, hs, by decide, by decide⟩ ((hTF _ (by decide) (by decide) (by decide))) (hZF _ (by decide))
        (by unfold readNatField?; rw [hZF _ (by decide)]) (fun owned' b hown' hnb hbs hsm => ?_)
        (fun hb' ho' hg' sv gzidx h1 h2 => ?_),
      fun hg _ _ _ _ _ _ _ => (by rw [hgz3] at hg; cases hg),
      fun _ _ _ => by unfold readNatField?; rw [hTF "sym_next" (by decide) (by decide) (by decide)]; exact (hi.2.2.2.2.2.1 _ hs (by decide)),
      hpo9, dmg_acct_vac (fun hg => by rw [hgz3] at hg; cases hg)⟩, fun sv hsv => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi'; subst e
    rw [hgz3] at hg; cases hg
  · rw [hs9] at h6'; injection h6' with e; exact absurd e (by decide)
  · have hno : b ∉ dw.ownedList := fun hm => hnb (hown' b hm)
    exact hBF b hbs (fun e => hno (e ▸ hstO)) (fun e => hno (e ▸ hpbO)) hsm
  · rw [hgi9] at h2; injection h2 with e; subst e
    refine ⟨fun _ _ _ => Nat.zero_le _, fun hs' => ?_, fun hs' => ?_⟩ <;>
      (rw [hs9] at h1; injection h1 with e; subst hs'; exact absurd e (by decide))
  · rw [hs9] at hsv; injection hsv with e; subst e; decide

end Zlib.Proof.DeflateMainGz
