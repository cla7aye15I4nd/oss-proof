import Zlib.Proof.Deflate.Api.Prime.CopyExit

/-!
# `deflatePrime` segment (b): `DeflateStateInv` after the in-place `pending_buf` copy and the
`pending_out` reset (`Zlib.Proof.DeflateApiPrimeCopyInv`)

`primeCopyPostInv_holds` proves `PrimeCopyPostInv`. The core frame lemma is a local copy of the
private `TreesCore` frame lemma with only `pending_out` allowed to change among the fields read
through `hrf_un`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Deflate Zlib.Proof Zlib.Proof.Math.Trees
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private theorem cx_hrv_u16_loop {tags : TypeEnv} {mInit m : Mem} {b : BlockId}
    (hrv : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m b (Int64.ofNat off) (.int .u16) = Sem.readVal tags mInit b (Int64.ofNat off) (.int .u16))
    {base n : Nat} (hlo : 212 ≤ base) (hhi : base + 4 * n + 2 ≤ 5900)
    (hold : ∀ i < n, ∃ fc dl : BitVec 16,
      Sem.readVal tags mInit b (Int64.ofNat (base + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags mInit b (Int64.ofNat (base + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) :
    ∀ i < n, ∃ fc dl : BitVec 16,
      Sem.readVal tags m b (Int64.ofNat (base + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m b (Int64.ofNat (base + 4 * i + 2)) (.int .u16) = some (.int .u16 dl) := by
  intro i hi
  rcases hold i hi with ⟨fc, dl, h1, h2⟩
  exact ⟨fc, dl, (hrv (base + 4 * i) (by omega) (by omega)).trans h1,
    (hrv (base + 4 * i + 2) (by omega) (by omega)).trans h2⟩

private theorem cx_core_frame {tags : TypeEnv} {gEnv : Env}
    {mInit m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInvCore tags gEnv mInit (.ptr sb soff) dw)
    (hsb_eq : m.blocks sb = mInit.blocks sb)
    (hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid)
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hst_meta : ∀ s0, mInit.blocks dw.stBid = some s0 →
      ∃ s1, m.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld, (fld != "pending_out") = true →
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags mInit (.ptr dw.stBid 0) "internal_state" fld)
    (hrv_ptr : ∀ off el, 212 ≤ off → off + 8 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.ptr el))
    (hrv_i32 : ∀ off, 212 ≤ off → off + 4 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .i32) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.int .i32))
    (hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.int .u16))
    (hrv_u8 : ∀ off, 212 ≤ off → off + 1 ≤ 5900 →
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .u8) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.int .u8))
    (hpbuf_new : ∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbufSize ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pending ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "opt_len" = some optLen ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "static_len" = some staticLen ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_used" = some biUsed ∧
      128 ≤ litBuf ∧ litBuf ≤ 32768 ∧
      pbufSize = 4 * litBuf ∧ symEnd = (litBuf - 1) * 3 ∧ symNext ≤ symEnd ∧
      pOutOff + pending ≤ pbufSize ∧ 0 ≤ biValid ∧ biValid ≤ 16 ∧
      (pending = 0 → pOutOff = 0) ∧ (8 ≤ biValid → pOutOff = 0) ∧
      (16 ≤ biValid → pending + 2 ≤ pbufSize) ∧ (8 ≤ biValid → pending + 1 ≤ pbufSize) ∧
      m.blocks dw.pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      pbufSize ≤ pblk.size ∧ 1 ≤ pblk.align ∧
      (∀ j < pending, ∃ u : UInt8, pblk.bytes (pOutOff + j) = .byte u) ∧
      (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u))
    (hsymt_new : DeflateSymTreeInv tags m dw) :
    DeflateStateInvCore tags gEnv m (.ptr sb soff) dw := by
  have hrn_un : ∀ fld, (fld != "pending_out") = true →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, (fld != "pending_out") = true →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf_new, ?_, ?_,
    cx_hrv_u16_loop hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cx_hrv_u16_loop hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cx_hrv_u16_loop hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, hsymt_new⟩
  · rcases hinv.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
    obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
    exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.1
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.2.1
  · exact (readField?_congr_block tags hsb_eq).trans hinv.2.2.2.2.1
  · rcases hinv.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, (readField?_congr_block tags hsb_eq).trans hop, h⟩
  · rcases hinv.2.2.2.2.2.2.1 with ⟨ad, had⟩; exact ⟨ad, (readNatField?_congr_block tags hsb_eq).trans had⟩
  · exact (hrf_un "strm" rfl).trans hinv.2.2.2.2.2.2.2.1
  · rcases hinv.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩; exact ⟨st, (hri_un "status" rfl).trans hst, hm⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi, hng⟩
    exact ⟨w, (hri_un "wrap" rfl).trans hw1, hlo, hhi, fun h => (hri_un "status" rfl).trans (hng h)⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩; exact ⟨g, (hrf_un "gzhead" rfl).trans hg, h⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
    exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" rfl).trans h1, (hrn_un "method" rfl).trans h2, h2e,
      (hri_un "last_flush" rfl).trans h3, (hri_un "level" rfl).trans h4, h4l, h4h,
      (hri_un "strategy" rfl).trans h5, h5l, h5h⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
    refine ⟨wb, ws, wm, wins,
      (hrn_un "w_bits" rfl).trans hw1, (hrn_un "w_size" rfl).trans hw2,
      (hrn_un "w_mask" rfl).trans hw3, (hrn_un "window_size" rfl).trans hw4,
      hwb1, hwb2, hws, hwm, hwins,
      (hrf_un "window" rfl).trans hwinp, hwinH.congr_blocks hwin_eq,
      (hrf_un "prev" rfl).trans hprevp, hprevH.congr_blocks hprev_eq,
      fun blk hb => hprevBA blk (hprev_eq ▸ hb), hprevNP.congr_block hprev_eq, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih, hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
      refine ⟨ih, hb, hs, hm, hsh, hblk,
        (hrn_un "ins_h" rfl).trans hi1, (hrn_un "hash_bits" rfl).trans hi2,
        (hrn_un "hash_size" rfl).trans hi3, (hrn_un "hash_mask" rfl).trans hi4,
        (hrn_un "hash_shift" rfl).trans hi5,
        hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        (hrf_un "head" rfl).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba, ?_⟩
      intro i hi; rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hhrd i hi
    · rcases hmatch with ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
      exact ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        (hri_un "block_start" rfl).trans f1, (hrn_un "match_length" rfl).trans f2,
        (hrn_un "prev_match" rfl).trans f3, (hri_un "match_available" rfl).trans f4,
        (hrn_un "strstart" rfl).trans f5, (hrn_un "match_start" rfl).trans f6,
        (hrn_un "lookahead" rfl).trans f7, (hrn_un "prev_length" rfl).trans f8,
        (hrn_un "max_chain_length" rfl).trans f9, (hrn_un "max_lazy_match" rfl).trans f10,
        (hrn_un "good_match" rfl).trans f11, (hri_un "nice_match" rfl).trans f12,
        (hrn_un "insert" rfl).trans f13, (hri_un "slid" rfl).trans f14,
        (hrn_un "high_water" rfl).trans f15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin_eq.trans hwb_eq, hwcon⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hrv_ptr 2904 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r1,
      (hrv_ptr 2920 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r2,
      (hrv_ptr 2928 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r3,
      (hrv_ptr 2944 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r4,
      (hrv_ptr 2952 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r5,
      (hrv_ptr 2968 _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r6⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lm, dm, bm, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    exact ⟨lm, dm, bm, hl, hm,
      (hrv_i32 2912 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r1,
      (hrv_i32 2936 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r2,
      (hrv_i32 2960 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans r3,
      (hri_un "heap_len" rfl).trans r4,
      (hri_un "heap_max" rfl).trans r5, c1, c2, c3, c4⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv_u16 (2976 + 2 * i) (by omega) (by omega)).trans hb⟩
  · intro i hi; rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv_u8 (5308 + i) (by omega) (by omega)).trans hb⟩
  · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
    rw [hri_un "level" rfl] at hl; rw [hrn_un "matches" rfl] at hm
    rw [hrn_un "w_size" rfl] at hws; rw [hrn_un "insert" rfl] at hins
    rw [hrn_un "hash_size" rfl] at hhs; rw [hrn_un "strstart" rfl] at hss
    rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level matches_ wsize hsize strstart insert
      hl hm hws hhs hss hins with ⟨c2, c3⟩
    exact ⟨fun h => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 h),
      fun h => SlidOnceValid.congr_blocks hhead_eq hprev_eq (c3 h)⟩
private theorem cx_symFreq_congr_bytes {pblk0 pblk1 : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk1.bytes (litBuf + j) = pblk0.bytes (litBuf + j)) →
      (∀ k < n, symDistAt pblk1 litBuf k = symDistAt pblk0 litBuf k) ∧
      (∀ i, symLtreeFreq pblk1 litBuf n i = symLtreeFreq pblk0 litBuf n i) ∧
      (∀ i, symDtreeFreq pblk1 litBuf n i = symDtreeFreq pblk0 litBuf n i)
  | 0, _ => ⟨fun _ hk => False.elim (Nat.not_lt_zero _ hk), fun _ => rfl, fun _ => rfl⟩
  | n + 1, hby => by
    obtain ⟨ihd, ihl, ihdt⟩ := cx_symFreq_congr_bytes n (fun j hj => hby j (by omega))
    have hd_n : symDistAt pblk1 litBuf n = symDistAt pblk0 litBuf n := by
      unfold symDistAt
      rw [show litBuf + 3 * n + 1 = litBuf + (3 * n + 1) by omega,
        hby (3 * n) (by omega), hby (3 * n + 1) (by omega)]
    have hlc_n : symLcAt pblk1 litBuf n = symLcAt pblk0 litBuf n := by
      unfold symLcAt
      rw [show litBuf + 3 * n + 2 = litBuf + (3 * n + 2) by omega, hby (3 * n + 2) (by omega)]
    refine ⟨fun k hk => ?_, fun i => ?_, fun i => ?_⟩
    · by_cases heq : k = n
      · subst heq; exact hd_n
      · exact ihd k (by omega)
    · simp only [symLtreeFreq, hd_n, hlc_n, ihl i]
    · simp only [symDtreeFreq, hd_n, ihdt i]

set_option maxHeartbeats 12000000 in
theorem primeCopyPostInv_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : PrimeCopyPostInv prog gEnv := by
  intro mc mm m2 sb soff dw po pend pblk blk1 hdw hsb hsn hpo hpo63 hpend hpblk hnext hother hblk1 hmeta hbytes1
    hmut hpo2
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have hnd := hdw.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact hsb
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hdw.1.2.1
  have hstm : mm.blocks dw.stBid = some stblk := (hother _ hnd.1.2.2.2).trans hstb
  obtain ⟨stblk2, hst2, hmeta2, hby2⟩ := hmut.2.2 stblk hstm
  have hblk_eq : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → m2.blocks b = mc.blocks b :=
    fun b h1 h2 => (hmut.2.1 b h1).trans (hother b h2)
  have hsb_eq := hblk_eq sb hsb'.1 hsb'.2.2.2.2
  have hwin_eq := hblk_eq dw.winBid (Ne.symm hnd.1.1) hnd.2.1.2.2
  have hprev_eq := hblk_eq dw.prevBid (Ne.symm hnd.1.2.1) hnd.2.2.1.2
  have hhead_eq := hblk_eq dw.headBid (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1
  have hpb2 : m2.blocks dw.pbufBid = some blk1 := (hmut.2.1 _ (Ne.symm hnd.1.2.2.2)).trans hblk1
  -- byte-level frame of `internal_state`
  have hst_lt : stblk.size < 2 ^ 63 := by have := stblk.sizeLt; rw [ptrDiffLimit_val] at this; exact this
  have hrv_mid : ∀ off ty, 212 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags mc dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    refine readVal_eq_of_bytes_agree hstb hst2 hmeta2.1 hmeta2.2.2.2.2 (fun i hi => ?_)
    rw [int64_ofNat_toNat_pr off (by omega)]
    exact hby2 _ (Or.inr (by omega))
  have hrv_ptr : ∀ off el, 212 ≤ off → off + 8 ≤ 5900 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal prog.tags mc dw.stBid (Int64.ofNat off) (.ptr el) :=
    fun off el h1 h2 => hrv_mid off (.ptr el) h1 (by rw [sizeofTy_ptr]; exact h2)
  have hrv_i32 : ∀ off, 212 ≤ off → off + 4 ≤ 5900 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) (.int .i32) =
        Sem.readVal prog.tags mc dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv_mid off (.int .i32) h1 (by rw [sizeofTy_int]; exact h2)
  have hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal prog.tags mc dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv_mid off (.int .u16) h1 (by rw [sizeofTy_int]; exact h2)
  have hrv_u8 : ∀ off, 212 ≤ off → off + 1 ≤ 5900 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) (.int .u8) =
        Sem.readVal prog.tags mc dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv_mid off (.int .u8) h1 (by rw [sizeofTy_int]; exact h2)
  have hpo_mem := (StructSchema.field?_mem fd_pending_out).1
  have hrf_un : ∀ fld, (fld != "pending_out") = true →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
    | none => rfl
    | some p =>
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld p.1 p.2 hfl
      subst hname
      simp only [bind, Option.bind]
      rw [← hoff, ← hty]
      have hsz_fd := (hok.fieldSizesAligns fd hmem).1
      have hle_fd := (hok.fieldMeta hmem).2.1
      have hle' : fd.off + fd.sz ≤ 5968 := hle_fd
      have hne : fd.name ≠ "pending_out" := fun e => by rw [e] at hnf; exact absurd hnf (by decide)
      have hdisj := hok.pairwise_disjoint hmem hpo_mem hne
      have hoff_eq : (Int64.ofInt ((0 : Int64).toInt + (fd.off : Int))).toInt = (fd.off : Int) := by
        rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
        exact int64_ofInt_toInt (by omega) (by omega)
      refine readVal_eq_of_bytes_agree hstb hst2 hmeta2.1 hmeta2.2.2.2.2 (fun i hi => ?_)
      rw [hsz_fd] at hi
      rw [hoff_eq]
      refine hby2 _ ?_
      simp only [Int.toNat_natCast]
      change fd.off + fd.sz ≤ 32 ∨ 32 + 8 ≤ fd.off at hdisj
      omega
  have hrn_un : ∀ fld, (fld != "pending_out") = true →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => by unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, (fld != "pending_out") = true →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => by unfold readIntField?; rw [hrf_un fld hnf]
  -- the pending-buffer conjunct
  rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending0, symNext, symEnd, optLen,
      staticLen, matches_, biBuf0, biValid0, biUsed0, pblk0,
      hlb, hpbs0, hpbufp, hpout, hp0, hsbuf, hsnext, hsend, hopt, hstat, hmat, hbb0, hbv0, hbiu0,
      hl128, hl32k, hpbs_eq, hse_eq, hsn_le, hpo_le, hbv_lo, hbv_hi, hp0_po, _, h16, h8,
      hpblk0, hpk0, hprw0, hpsz0, hpal0, hpc0, hsc0⟩
  have e1 : pblk0 = pblk := Option.some.inj (hpblk0.symm.trans hpblk)
  subst e1
  have e2 : symNext = 0 := Option.some.inj (hsnext.symm.trans hsn)
  subst e2
  have e3 : pending0 = pend := Option.some.inj (hp0.symm.trans hpend)
  subst e3
  have e4 : pOutOff = po := by
    have e := hpout.symm.trans hpo
    injection e with e; injection e with _ e
    have := congrArg (fun x : Int64 => x.toInt.toNat) e
    simp only [int64_ofNat_toNat_pr pOutOff (by omega), int64_ofNat_toNat_pr po hpo63] at this
    exact this
  subst e4
  have hcore : DeflateStateInvCore prog.tags gEnv m2 (.ptr sb soff) dw := by
    refine cx_core_frame hdw.1 hsb_eq hwin_eq hprev_eq hhead_eq
      (fun s0 hs0 => by
        rw [hstb] at hs0; cases hs0
        exact ⟨stblk2, hst2, hmeta2.1, hmeta2.2.1, hmeta2.2.2.1, hmeta2.2.2.2.1⟩)
      hrf_un hrv_ptr hrv_i32 hrv_u16 hrv_u8 ?_ ?_
    · refine ⟨litBuf, pbufSize, 0, pending0, 0, symEnd, optLen, staticLen, matches_, biBuf0, biValid0, biUsed0, blk1,
        (hrn_un "lit_bufsize" rfl).trans hlb, (hrn_un "pending_buf_size" rfl).trans hpbs0,
        (hrf_un "pending_buf" rfl).trans hpbufp, hpo2,
        (hrn_un "pending" rfl).trans hp0, (hrf_un "sym_buf" rfl).trans hsbuf,
        (hrn_un "sym_next" rfl).trans hsnext, (hrn_un "sym_end" rfl).trans hsend,
        (hrn_un "opt_len" rfl).trans hopt, (hrn_un "static_len" rfl).trans hstat,
        (hrn_un "matches" rfl).trans hmat, (hrn_un "bi_buf" rfl).trans hbb0,
        (hri_un "bi_valid" rfl).trans hbv0, (hri_un "bi_used" rfl).trans hbiu0,
        hl128, hl32k, hpbs_eq, hse_eq, Nat.zero_le _, by omega, hbv_lo, hbv_hi, fun _ => rfl, fun _ => rfl,
        h16, h8, hpb2, hmeta.2.2.2.1.trans hpk0, hmeta.2.2.1.trans hprw0, hmeta.1 ▸ hpsz0, hmeta.2.1 ▸ hpal0,
        fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      rw [Nat.zero_add, hbytes1, ite_eq_left_of_eq_true _ _ (eq_true hj)]
      exact hpc0 j hj
    · rcases hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
        ⟨litBuf', symNext', optLen', staticLen', pblk0', f1, f2, f3, f4, hp0', ho, hs, hmod, hd, hlt1, hdt1, hbl1⟩
      have esn : symNext' = 0 := Option.some.inj (f2.symm.trans hsn)
      subst esn
      have hby_sym : ∀ j < 3 * (0 / 3), blk1.bytes (litBuf' + j) = pblk0'.bytes (litBuf' + j) :=
        fun j hj => absurd hj (by omega)
      obtain ⟨hd_eq, hlt_eq, hdt_eq⟩ := cx_symFreq_congr_bytes (0 / 3) hby_sym
      refine ⟨litBuf', 0, optLen', staticLen', blk1,
        (hrn_un "lit_bufsize" rfl).trans f1, (hrn_un "sym_next" rfl).trans f2,
        (hrn_un "opt_len" rfl).trans f3, (hrn_un "static_len" rfl).trans f4,
        hpb2, ho, hs, hmod, fun k hk => hd_eq k hk ▸ hd k hk, ?_, ?_, ?_⟩
      · intro i hi; rw [hlt_eq i]; exact (hrv_u16 _ (by omega) (by omega)).trans (hlt1 i hi)
      · intro i hi; rw [hdt_eq i]; exact (hrv_u16 _ (by omega) (by omega)).trans (hdt1 i hi)
      · intro i hi; exact (hrv_u16 _ (by omega) (by omega)).trans (hbl1 i hi)
  refine ⟨⟨hcore, ?_⟩, (hrn_un "sym_next" rfl).trans hsn⟩
  rcases hdw.2 with ⟨⟨hbi, hgz, hmatch⟩, hhash, hidle⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro st bv f1 f2 f3
    rw [hri_un "status" rfl] at f1; rw [hri_un "bi_valid" rfl] at f2
    exact hbi st bv f1 f2 f3
  · intro hnull st hst_f
    rw [hrf_un "gzhead" rfl] at hnull; rw [hri_un "status" rfl] at hst_f
    exact hgz hnull st hst_f
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hrn_un "match_length" rfl] at f1; rw [hri_un "match_available" rfl] at f2
    rw [hrn_un "lookahead" rfl] at f3; rw [hri_un "level" rfl] at f4
    rw [hri_un "strategy" rfl] at f5; rw [hri_un "last_flush" rfl] at f6
    rw [hri_un "block_start" rfl] at f7; rw [hrn_un "strstart" rfl] at f8
    rw [hrn_un "insert" rfl] at f9
    exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, DeflateHeadHorizon.of_reads (hri_un "level" rfl) (hrn_un "matches" rfl) (hrn_un "hash_size" rfl) (hrn_un "w_size" rfl) (hrn_un "strstart" rfl) (hrn_un "lookahead" rfl) hhead_eq hhash.2⟩
    intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    rw [hri_un "level" rfl] at f1; rw [hrn_un "matches" rfl] at f2
    rw [hrn_un "hash_size" rfl] at f3; rw [hrn_un "w_size" rfl] at f4
    rw [hrn_un "strstart" rfl] at f5; rw [hrn_un "insert" rfl] at f6
    obtain ⟨hh1, hh2⟩ := hhash.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhead_eq hprev_eq⟩
    obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhead_eq]; exact hrv, hlt⟩
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hrn_un "lookahead" rfl] at f1; rw [hri_un "level" rfl] at f2
    rw [hri_un "last_flush" rfl] at f3; rw [hri_un "block_start" rfl] at f4
    rw [hrn_un "strstart" rfl] at f5
    exact hidle lk lv lf bs ss f1 f2 f3 f4 f5

/-- `ContractSafe` for `deflatePrime`, closed. -/
theorem deflatePrime_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_postInv h (primeCopyPostInv_holds h)

end Zlib.Proof.DeflateApi
