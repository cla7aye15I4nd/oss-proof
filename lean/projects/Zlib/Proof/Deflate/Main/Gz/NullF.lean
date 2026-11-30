import Zlib.Proof.Deflate.Main.Gz.NullBP
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` GZIP_STATE NULL branch — `DMGzNullFin` proved (`Zlib.Proof.DeflateMainGzNullF`)

The header is `NULL`, so the progress clauses are owed: the phase rank drops from GZIP_STATE (8) to BUSY_STATE (3)
with the first two emit-tuple components unchanged.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_emit_drop57 {tags : TypeEnv} {mm m9 : Mem} {dw : DeflateWitness} {a : Nat} {f : Int}
    (hT : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
        "wrap"] : List String) →
      readField? tags m9 (.ptr dw.stBid 0) "internal_state" fld = readField? tags mm (.ptr dw.stBid 0) "internal_state" fld)
    (hs : readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57)
    (hs9 : readIntField? tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some 113) :
    (deflateEmitTuple tags m9 dw a f).1 = (deflateEmitTuple tags mm dw a f).1 ∧
    (deflateEmitTuple tags m9 dw a f).2.1 = (deflateEmitTuple tags mm dw a f).2.1 ∧
    (deflateEmitTuple tags m9 dw a f).2.2.1 < (deflateEmitTuple tags mm dw a f).2.2.1 := by
  have rN : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "wrap"] : List String) → readNatField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readNatField?; rw [hT fld h]
  have rI : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
      "wrap"] : List String) → readIntField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h => by unfold readIntField?; rw [hT fld h]
  unfold deflateEmitTuple
  simp only [rN "lookahead" (by simp), rN "match_available" (by simp), rI "level" (by simp),
    rN "strstart" (by simp), rI "block_start" (by simp), rN "sym_next" (by simp), rI "wrap" (by simp),
    hs, hs9, Option.getD_some]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | simp [deflatePhaseRank]

theorem dmGzNullFin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzNullFin prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hb hgz2 m4 hb4 m5 hmut5 hrd5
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
  -- the local steps m1 → m5
  have hl12 := dmt_local_bytes hsl1 hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.2.1
  have hl24 := dmt_local_bytes hl12.2.2.1 hb4.1 hb4.2.1 hb4.2.2.2.1 hb4.2.2.2.2.1 hb4.2.2.2.2.2.2.1
  have hinv4 := hb4.2.1
  obtain ⟨st4, hst4, _⟩ := hinv4.owned_heap _ hstO
  have hrdI : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField?; rw [hrd5]; rfl
  have hold4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 := by
    have e4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" =
        readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" := by
      unfold readIntField?; rw [hb4.2.2.2.1 _ (by decide), hb.2.2.2.1 _ (by decide), readField?_congr_block _ hS1]
    rw [e4, (hs : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57)]; simp
  have hinv5 := dm_inv_after_status h hinv4 Fsbo Fne hmut5 hrdI hold4
  have hTs := dm_st_rf h hmut5 hst4 Fne
  have hl45 := dmt_local_mut_st hb4.1 hinv4 hl24.2.2.1 Ffresh hmut5 hinv5 hTs hrdI (fun h => absurd h (by decide)) ⟨by decide, by decide⟩ (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hl15 := dmt_local_trans (dmt_local_trans hl12 hl24) hl45
  -- state fields m5 vs mm (other than pending / status)
  have hT5 : ∀ fld, fld ≠ "pending" → fld ≠ "status" →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := fun fld h1' h2' =>
    (hTs fld h2').trans ((hb4.2.2.2.1 fld h1').trans ((hb.2.2.2.1 fld h1').trans (readField?_congr_block _ hS1)))
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv5 : ∀ b, readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb'; unfold readNatField? at hb' hbvm; rw [hT5 _ (by decide) (by decide)] at hb'; rw [hb'] at hbvm
    injection hbvm with e; omega
  refine ⟨dmg_fpPre hl15 htc1 hsb1 (by rw [hZ1N _ (by decide)]; exact hto) Fsbo s_no1 s_ao1
    (hout1 nOm aOm s_no1 s_ao1) hbv5, hinv5, fun mB hfp => ?_⟩
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  have hsm : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 57 := hs
  have key : ∀ (mF : Mem) aI,
      (∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
        "wrap"] : List String) → readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld) →
      readIntField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "status" = some 113 →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      dmtLex3Lt (deflateEmitTuple prog.tags mF dw aIm flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt) := by
    intro mF aI hTF hsF hai3 hg3
    have hdrop := dmg_emit_drop57 (a := aIm) (f := flush.toInt) hTF hsm hsF
    have hlex : dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt) := by
      by_cases hq : aOm = aO3
      · subst hq; exact hi.2.2.2.2.1 hg3 aI aIm aOm hai3 s_aim s_ao3 s_aom
      · exact dmt_lex_of_meas (hmid.2.1 sb soff dw flush aI aIm aO3 aOm rfl hinv3 hg3 f1 f2 hai3 s_aim s_ao3 s_aom
          (by omega) (fun hl => by rw [hlf3] at hl; injection hl with e; omega))
    exact dmt_lex3_step hdrop.1 hdrop.2.1 hdrop.2.2 hlex
  have hS5 : m5.blocks sb = m1.blocks sb := dmt_local_blk hl15 (by simp [hsb1]) hsbst hsbpb
  have s_no5 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_out" = some nOm := by
    rw [readField?_congr_block _ hS5]; exact s_no1
  have s_ao5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_out" = some aOm := by
    rw [readNatField?_congr_block _ hS5]; exact s_ao1
  obtain ⟨hlibB, hinvB, hslB, hTB, pend, pend', aO', bvB, L, hpdA, hpdB, s_aoB, hA', hP', hLc, hLle, hpoB,
    hbvB, hbvB8, hfpB, hporB⟩ := dmg_fp_facts hinv5 hl15.2.2.1 hbv5 s_no5 s_ao5 hfp
  have hTBm : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1' h2' => (hTB fld h1').trans (hT5 fld (fun e => h1' (by rw [e]; simp)) h2')
  have hsB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField? at hrdI ⊢; rw [hTB "status" (by simp)]; exact hrdI
  have hdisj1 : ∀ nO, readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := fun nO h' => (hout1 nO aOm h' s_ao1).1
  have hsbrw1 : ∃ blk, m1.blocks sb = some blk ∧ blk.perm = .rw := ⟨sblk1, hsb1, hmeta1.2.2.1.trans hsbp⟩
  have hlt3 : ∀ a b : Nat × Nat × Nat × Nat × Nat, dmtLex3Lt a b → dmLex3Le a b := by
    intro a b hab
    obtain ⟨a1, a2, a3, a4, a5⟩ := a
    obtain ⟨b1, b2, b3, b4, b5⟩ := b
    simp only [dmtLex3Lt, dmLex3Le] at *
    omega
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
    have hstep := dmg_step_trans hwrA hst01 (dmt_step_lfl hinv1 Fsbo hsbrw1 hdisj1 hobrw1 hl15 hbv5 hfp hl2)
    have hSC : mC.blocks sb = mB.blocks sb := hmC.2.1 sb hsbst
    have haoC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
      rw [readNatField?_congr_block _ hSC, s_aoB]; congr 1; omega
    have haiC : readNatField? prog.tags mC (.ptr sb soff) "z_stream_s" "avail_in" = some aIm := by
      unfold readNatField? at s_aim ⊢; rw [hstep.2.2.2.2.2.1]; exact s_aim
    have hTC : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
        "wrap"] : List String) → readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := by
      intro fld hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hTl _ (by decide)).trans (hTBm _ (by decide) (by decide))
    have hsC : readIntField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
      unfold readIntField? at hsB ⊢; rw [hTl _ (by decide)]; exact hsB
    refine dmtPostWCL_mk' (fun h => hstep.errno (hmid.errno h)) f1 (dmt_lf3 hinv3 hrd) (dmtXEC_hdr hinv3 haoC hTl hTB hrdI (by decide) (by unfold readNatField?; rw [hT5 "sym_next" (by decide) (by decide)]; exact (hi.2.2.2.2.2.1 _ hs (by decide)))) (dmt_compose 0 hmid.1 hinv3 Fwr3 Fin3 hstep (fun aI aI' aO aO'' wrap0 hd0 h1 h2 h3 h4 _ h6 => ?_))
      ?_ ?_ ?_ ?_
    · have hA := hA3 aO h2
      rw [haoC] at h4; injection h4 with e; subst e
      rw [haiC] at h3; injection h3 with e; subst e
      exact ⟨fun h0 => absurd h0 hA, fun _ _ _ _ _ _ => Or.inr (by omega),
        fun hn _ _ _ => ⟨fun _ => Or.inr (dmt_t5_of_lex3 (key mC aI hTC hsC h1 (by rw [← hn]; exact h6))),
          fun _ _ => dmt_t5_of_lex3 (key mC aI hTC hsC h1 (by rw [← hn]; exact h6))⟩,
        fun _ _ _ _ _ heq _ => by omega⟩
    · intro sb2 soff2 fl r2 aI2 aO2 ha' _ _ _ _ _ h2 h3
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      rw [haoC] at h2; injection h2 with e; omega
    · intro sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ h1 h2 _ _ _ _
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      have e := deflateStateInv_unique_de hinv3 hi'; subst e
      rw [haiC] at h2; injection h2 with e; subst e
      exact dmt_meas_lex (key mC aI0 hTC hsC h1 hg)
    · intro sb2 soff2 fl dw2 aO2 ha' hi' _ _ f4 hlf' hai hpd
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      have e := deflateStateInv_unique_de hinv3 hi'; subst e
      exact (hmid.2.2.2.2.2.1 hai hlf' f4 hpd).elim
    · intro sb2 soff2 fl r2 dw2 aO2 p2 ha' _ _ _ h1 h2 _
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      rw [haoC] at h1; injection h1 with e; omega
  · -- fall-through at `BUSY_STATE`
    have ep : pend' = 0 := by rw [hpdB] at hp0; exact Option.some.inj hp0
    have hstepB := dmg_step_trans hwrA hst01
      (dmt_step_lfl hinv1 Fsbo hsbrw1 hdisj1 hobrw1 hl15 hbv5 hfp (dmt_local_refl hlibB hinvB hslB))
    have haiB : readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" "avail_in" = some aIm := by
      unfold readNatField? at s_aim ⊢; rw [hstepB.2.2.2.2.2.1]; exact s_aim
    have hTF : ∀ fld, fld ∈ (["lookahead", "match_available", "level", "strstart", "block_start", "sym_next",
        "wrap"] : List String) → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := by
      intro fld hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hTBm _ (by decide) (by decide)
    have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hstepB (fun aI aI' aO aO'' wrap0 hd0 h1 _ h3 _ _ h6 => by
      rw [haiB] at h3; injection h3 with e; subst e
      exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide),
        fun hn _ _ _ => ⟨fun _ => Or.inr (dmt_t5_of_lex3 (key mB aI hTF hsB h1 (by rw [← hn]; exact h6))),
          fun _ _ => dmt_t5_of_lex3 (key mB aI hTF hsB h1 (by rw [← hn]; exact h6))⟩,
        fun _ _ _ _ hr => absurd rfl hr⟩)
    have hhdB : mB.blocks dw.headBid = mm.blocks dw.headBid := by
      obtain ⟨hblk, hhb, _⟩ := hinv1.owned_heap _ hhdO
      have e5 : m5.blocks dw.headBid = m1.blocks dw.headBid :=
        dmt_local_blk hl15 (by simp [hhb]) (Ne.symm hsthd) hpbst
      have e1 : m1.blocks dw.headBid = mm.blocks dw.headBid := h1m _ (fun e => Fsbo (e ▸ hhdO)) (by
        obtain ⟨hb0, hhb0, _⟩ := hinvm.owned_heap _ hhdO; simp [hhb0])
      refine (hfpB.1 _ (by rw [e5, hhb]; rfl) ?_).trans (e5.trans e1)
      rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
      · exact Fsbo (e ▸ hhdO)
      · exact hsthd e.symm
      · exact hf
      · exact (hout1 _ _ s_no1 s_ao1).1 _ e (Or.inl hhdO)
    have hxB : DMExtra prog gEnv m0 mB [.ptr sb soff, .int .i32 flush] := by
      refine dmg_extra_tr hxm hinvm hinvB (fun fld hm => ?_) (fun z hz => ?_) hhdB (fun _ => hpoB ep)
      · simp only [dmgXFields, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hTBm _ (by decide) (by decide)
      · have := dm_int_le_nat hz hbvB
        omega
    have hlfB : readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      have := hmid.2.2.2.2.1
      unfold readIntField? at this ⊢; rw [hTBm "last_flush" (by decide) (by decide)]; exact this
    refine ⟨⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ h1 h2 _ _ _ _ => ?_, hinvB, hxB, hlfB,
      hmid.2.2.2.2.2.1, fun h6 => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0),
      fun he => hstepB.errno (hmid.errno he)⟩, by rw [hsB]; decide, fun _ => by rw [hpdB, ep],
      fun hh => absurd (hh 113 hsB) (by decide),
      fun hg aI aI' aO h1 h2 _ _ => by
        rw [haiB] at h2; injection h2 with e; subst e
        exact hlt3 _ _ (key mB aI hTF hsB h1 hg),
      fun _ _ _ => by unfold readNatField?; rw [hTBm "sym_next" (by decide) (by decide)]; exact (hi.2.2.2.2.2.1 _ hs (by decide)), hpoB ep,
      dmt_acct_lt haiB (fun aI h1 hg => key mB aI hTF hsB h1 hg)⟩,
      fun sv hsv => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      have e := deflateStateInv_unique_de hinv3 hi'; subst e
      rw [haiB] at h2; injection h2 with e; subst e
      exact dmt_meas_lex (key mB aI0 hTF hsB h1 hg)
    · rw [hsB] at h6; injection h6 with e; exact absurd e (by decide)
    · rw [hsB] at hsv; injection hsv with e; subst e; decide
