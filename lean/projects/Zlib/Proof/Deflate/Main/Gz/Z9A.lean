import Zlib.Proof.Deflate.Main.Gz.LoopO
import Zlib.Proof.Deflate.Main.Trl.Local2

/-!
# `deflate()` GZIP_STATE tails with the `gzindex` / status facts kept (`Zlib.Proof.DeflateMainGzZ9A`)

Copies of `DMGzNullFin` / `DMGzElseFin` whose fall-through conclusions also record `status = BUSY_STATE`
(NULL header) and `gzindex = 0` (header present): the inputs the Z9 clause `dmGzIdx` needs after block 0.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def DMGzNullFinI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some .null →
    ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 →
    ∀ m5, MemMutRange m4 m5 dw.stBid 8 12 →
    readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 113)) →
    FlushPendingPre prog gEnv m0 os0 m5 os [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw ∧
    (∀ mB, FrozenFlushPendingPost prog gEnv m0 os0 m5 os [.ptr sb soff] .void mB os →
      (∀ p, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some p → p ≠ 0 →
        ∀ mC, MemMutRange mB mC dw.stBid 76 80 →
        readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) mC os) ∧
      (readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
        DMGzInv prog gEnv m0 os0 m3 mB os sb soff flush dw lf ∧ dmgNotIn prog mB dw (dmgL.take 1) ∧
        readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "status" = some 113))

def DMGzElseFinI (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    ∀ hb ho, readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some (.ptr hb ho) →
    ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 →
    ∀ m5, (m5 = m4 ∨ DMGzBytesOut prog gEnv m0 os0 m4 m5 os sb soff dw 2) →
    ∀ m6, (m6 = m5 ∨ DMGzAdlerSet prog gEnv m0 os0 m5 m6 os sb soff dw) →
    ∀ m8, MemMutRange m6 m8 dw.stBid 64 72 →
    readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0) →
    ∀ m9, MemMutRange m8 m9 dw.stBid 8 12 →
    readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 69)) →
    DMGzInv prog gEnv m0 os0 m3 m9 os sb soff flush dw lf ∧ dmgNotIn prog m9 dw (dmgL.take 1) ∧
    readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0

theorem dmGzNullFinI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzNullFinI prog gEnv m0 os0 := by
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
      hmid.2.2.2.2.2.1, fun h6 => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hstepB.errno (hmid.errno he)⟩, by rw [hsB]; decide, fun _ => by rw [hpdB, ep],
      fun hh => absurd (hh 113 hsB) (by decide),
      fun hg aI aI' aO h1 h2 _ _ => by
        rw [haiB] at h2; injection h2 with e; subst e
        exact hlt3 _ _ (key mB aI hTF hsB h1 hg),
      fun _ _ _ => by unfold readNatField?; rw [hTBm "sym_next" (by decide) (by decide)]; exact (hi.2.2.2.2.2.1 _ hs (by decide)), hpoB ep,
      dmt_acct_lt haiB (fun aI h1 hg => key mB aI hTF hsB h1 hg)⟩,
      fun sv hsv => ?_, hsB⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
      have e := deflateStateInv_unique_de hinv3 hi'; subst e
      rw [haiB] at h2; injection h2 with e; subst e
      exact dmt_meas_lex (key mB aI0 hTF hsB h1 hg)
    · rw [hsB] at h6; injection h6 with e; exact absurd e (by decide)
    · rw [hsB] at hsv; injection hsv with e; subst e; decide

theorem dmGzElseFinI_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMGzElseFinI prog gEnv m0 os0 := by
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
      hpo9, dmg_acct_vac (fun hg => by rw [hgz3] at hg; cases hg)⟩, fun sv hsv => ?_, hgi9⟩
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
