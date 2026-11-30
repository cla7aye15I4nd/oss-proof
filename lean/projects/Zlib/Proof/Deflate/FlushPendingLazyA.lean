import Zlib.Proof.Deflate.Reset.Basic
import Zlib.Proof.Trees.Flush.BitsLazy

/-!
# `flush_pending` over `DeflateStateInvLazy`, part A (`Zlib.Proof.DeflateFlushPendingLazyA`): copies (suffix `Lz`) of
`DeflateReset.lean`'s invariant transfer and arithmetic helpers.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (BitStreamHeap BV16 deflateCoreLazy_bitStream_setup fd_pending
  internalStateSchemaComplete_of_init localEffect_tighten_of_framePreserved cmpOrd_gt_true cmpOrd_gt_false
  cmpOrd_eq_true cmpOrd_eq_false localEffect_of_mem_ext
  deflateStateInvLazy_congr_all stackSlotExt_deflateStateInvLazy stackSlotExt_deflateStateInvLazy_back
  stackSlotExt_drop_deflateStateInvLazy FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem hrv_u16_loopFP {tags : TypeEnv} {mInit m : Mem} {b : BlockId}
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


theorem lt_pow64_drLz {a : Nat} (ha : a < 2 ^ 32) : a < 2 ^ 64 := by omega

theorem u64_mod_drLz (a : Nat) (ha : a < 2 ^ 32) :
    @BitVec.toNat IntKind.u64.bits (BitVec.ofNat 64 a) % 2 ^ IntKind.u64.bits = a := by
  simp only [IntKind.bits]; rw [BitVec.toNat_ofNat]; omega

theorem cast_u32_drLz (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) :
    BitVec.ofInt 32 ((a : Int) % 4294967296) = BitVec.ofNat 32 a := by
  have h1 : a < 4294967296 := ha
  have : ((a : Int) % 4294967296) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, BitVec.ofInt_natCast]

theorem cast_u32_64_drLz (a : Nat) (ha : a < 2 ^ 32) :
    BitVec.ofInt 32 ((a : Int) % 18446744073709551616) = BitVec.ofNat 32 a := by
  have : ((a : Int) % 18446744073709551616) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this, BitVec.ofInt_natCast]

theorem ofNat32_toNat_drLz (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) : (BitVec.ofNat 32 a).toNat = a := by
  have : a < 4294967296 := ha
  rw [BitVec.toNat_ofNat]; omega

theorem u64_rt_drLz (a : Nat) (ha : a < 2 ^ IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat 64 a).toNat : Int)).toNat = a := by
  have : a < 4294967296 := ha
  simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega

theorem u32to64_rt_drLz (b : Nat) (hb : b < 2 ^ IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat IntKind.u32.bits b).toNat : Int)).toNat = b := by
  have : b < 4294967296 := hb
  simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega

/-- Invariant transfer when only `pending` / `pending_out` of `internal_state` and client fields
of `z_stream_s` changed (all owned buffers byte-identical). -/
theorem deflateStateInv_pending_frameLz {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {pOutOff' pending' : Nat}
    (hinv : DeflateStateInvLazy tags gEnv m1 (.ptr sb soff) dw)
    (hs_st : readField? tags m2 (.ptr sb soff) "z_stream_s" "state" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "state")
    (hs_za : readField? tags m2 (.ptr sb soff) "z_stream_s" "zalloc" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "zalloc")
    (hs_zf : readField? tags m2 (.ptr sb soff) "z_stream_s" "zfree" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "zfree")
    (hs_op : readField? tags m2 (.ptr sb soff) "z_stream_s" "opaque" =
      readField? tags m1 (.ptr sb soff) "z_stream_s" "opaque")
    (hs_ad : readNatField? tags m2 (.ptr sb soff) "z_stream_s" "adler" =
      readNatField? tags m1 (.ptr sb soff) "z_stream_s" "adler")
    (hwin_eq : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprev_eq : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhead_eq : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbuf_eq : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst_meta : ∀ s0, m1.blocks dw.stBid = some s0 →
      ∃ s1, m2.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld, (fld != "pending" && fld != "pending_out") = true →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat) (ty : CTy), 212 ≤ off → off < 5968 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hnew : ∃ pOutOff pending biValid,
      readField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pending ∧
      readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid ∧
      biValid < 8 ∧ pOutOff < 2 ^ 63 ∧ pOutOff' + pending' ≤ pOutOff + pending ∧
      (pending' = 0 → pOutOff' = 0) ∧
      (pending' ≠ 0 → pOutOff ≤ pOutOff' ∧ pOutOff' + pending' = pOutOff + pending))
    (hpo' : readField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" =
      some (.ptr dw.pbufBid (Int64.ofNat pOutOff')))
    (hpd' : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pending') :
    DeflateStateInvLazy tags gEnv m2 (.ptr sb soff) dw := by
  have hrn_un : ∀ fld, (fld != "pending" && fld != "pending_out") = true →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, (fld != "pending" && fld != "pending_out") = true →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  have hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) := fun off h1 h2 => hrv off _ h1 (by omega)
  rcases hinv with ⟨hc, hbase, hstrict, hidle⟩
  obtain ⟨pOutOff, pending, biValid, hpo, hpd, hbv, hbv8, hlt2, hle, hz, hnz⟩ := hnew
  have hsymt : DeflateSymTreeInv tags m2 dw := by
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
      ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt, hdt, hblt⟩
    refine ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hrn_un "lit_bufsize" rfl).trans h1, (hrn_un "sym_next" rfl).trans h2,
      (hrn_un "opt_len" rfl).trans h3, (hrn_un "static_len" rfl).trans h4,
      hpbuf_eq.trans hp, ho, hs, hm, hd, ?_, ?_, ?_⟩
    · intro i hi; rw [hrv _ _ (by omega) (by omega)]; exact hlt i hi
    · intro i hi; rw [hrv _ _ (by omega) (by omega)]; exact hdt i hi
    · intro i hi; rw [hrv _ _ (by omega) (by omega)]; exact hblt i hi
  have hpbuf_new : ∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbufSize ∧
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "pending" = some pending ∧
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_end" = some symEnd ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "opt_len" = some optLen ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "static_len" = some staticLen ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ ∧
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf ∧
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some biValid ∧
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_used" = some biUsed ∧
      128 ≤ litBuf ∧ litBuf ≤ 32768 ∧
      pbufSize = 4 * litBuf ∧ symEnd = (litBuf - 1) * 3 ∧ symNext ≤ symEnd ∧
      pOutOff + pending ≤ pbufSize ∧ 0 ≤ biValid ∧ biValid ≤ 16 ∧
      (pending = 0 → pOutOff = 0) ∧ (8 ≤ biValid → pOutOff = 0) ∧
      (16 ≤ biValid → pending + 2 ≤ pbufSize) ∧ (8 ≤ biValid → pending + 1 ≤ pbufSize) ∧
      m2.blocks dw.pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      pbufSize ≤ pblk.size ∧ 1 ≤ pblk.align ∧
      (∀ j < pending, ∃ u : UInt8, pblk.bytes (pOutOff + j) = .byte u) ∧
      (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u) := by
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
    have hpo_eq : pOutOff = po := by
      rw [r4] at hpo
      have h0 := congrArg Int64.toInt (Val.ptr.inj (Option.some.inj hpo)).2
      have hlt1 : po < 2 ^ 63 := by omega
      rw [int64_ofNat_toInt_dw hlt1, int64_ofNat_toInt_dw hlt2] at h0
      omega
    subst hpo_eq
    have hpd_eq : pending = pd := Option.some.inj (hpd.symm.trans r5)
    subst hpd_eq
    have hbv_eq : biValid = bv := Option.some.inj (hbv.symm.trans r13)
    subst hbv_eq
    refine ⟨lb, pbs, pOutOff', pending', sn, se, ol, sl, mt, bb, biValid, bu, pblk,
      (hrn_un "lit_bufsize" rfl).trans r1, (hrn_un "pending_buf_size" rfl).trans r2,
      (hrf_un "pending_buf" rfl).trans r3, hpo', hpd',
      (hrf_un "sym_buf" rfl).trans r6, (hrn_un "sym_next" rfl).trans r7,
      (hrn_un "sym_end" rfl).trans r8, (hrn_un "opt_len" rfl).trans r9,
      (hrn_un "static_len" rfl).trans r10, (hrn_un "matches" rfl).trans r11,
      (hrn_un "bi_buf" rfl).trans r12, (hri_un "bi_valid" rfl).trans r13,
      (hri_un "bi_used" rfl).trans r14,
      k1, k2, k3, k4, k5, by omega, k7, k8, hz, fun h => by omega, fun h => by omega, fun h => by omega,
      hpbuf_eq.trans pb1, pb2, pb3, pb4, pb5, ?_, pb7⟩
    intro j hj
    by_cases hp0 : pending' = 0
    · omega
    · have := hnz hp0
      obtain ⟨u, hu⟩ := pb6 (pOutOff' - pOutOff + j) (by omega)
      exact ⟨u, by rw [show pOutOff' + j = pOutOff + (pOutOff' - pOutOff + j) by omega]; exact hu⟩
  refine ⟨⟨hc.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf_new, ?_, ?_,
    hrv_u16_loopFP hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loopFP hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loopFP hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, hsymt⟩, ?_, ?_, ?_⟩
  · rcases hc.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
    obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
    exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
  · exact hs_st.trans hc.2.2.1
  · exact hs_za.trans hc.2.2.2.1
  · exact hs_zf.trans hc.2.2.2.2.1
  · rcases hc.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, hs_op.trans hop, h⟩
  · rcases hc.2.2.2.2.2.2.1 with ⟨ad, had⟩; exact ⟨ad, hs_ad.trans had⟩
  · exact (hrf_un "strm" rfl).trans hc.2.2.2.2.2.2.2.1
  · rcases hc.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩; exact ⟨st, (hri_un "status" rfl).trans hst, hm⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi, hng⟩
    exact ⟨w, (hri_un "wrap" rfl).trans hw1, hlo, hhi, fun h => (hri_un "status" rfl).trans (hng h)⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩; exact ⟨g, (hrf_un "gzhead" rfl).trans hg, h⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
    exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" rfl).trans h1, (hrn_un "method" rfl).trans h2, h2e,
      (hri_un "last_flush" rfl).trans h3, (hri_un "level" rfl).trans h4, h4l, h4h,
      (hri_un "strategy" rfl).trans h5, h5l, h5h⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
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
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hrv 2904 _ (by decide) (by decide)).trans r1, (hrv 2920 _ (by decide) (by decide)).trans r2,
      (hrv 2928 _ (by decide) (by decide)).trans r3, (hrv 2944 _ (by decide) (by decide)).trans r4,
      (hrv 2952 _ (by decide) (by decide)).trans r5, (hrv 2968 _ (by decide) (by decide)).trans r6⟩
  · rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lm, dm, bm, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    exact ⟨lm, dm, bm, hl, hm,
      (hrv 2912 _ (by decide) (by decide)).trans r1, (hrv 2936 _ (by decide) (by decide)).trans r2,
      (hrv 2960 _ (by decide) (by decide)).trans r3,
      (hri_un "heap_len" rfl).trans r4,
      (hri_un "heap_max" rfl).trans r5, c1, c2, c3, c4⟩
  · intro i hi; rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv (2976 + 2 * i) _ (by omega) (by omega)).trans hb⟩
  · intro i hi; rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi with ⟨bv, hb⟩
    exact ⟨bv, (hrv (5308 + i) _ (by omega) (by omega)).trans hb⟩
  · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
    rw [hri_un "level" rfl] at hl; rw [hrn_un "matches" rfl] at hm
    rw [hrn_un "w_size" rfl] at hws; rw [hrn_un "insert" rfl] at hins
    rw [hrn_un "hash_size" rfl] at hhs; rw [hrn_un "strstart" rfl] at hss
    rcases hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level matches_ wsize hsize strstart insert
      hl hm hws hhs hss hins with ⟨c2, c3⟩
    exact ⟨fun h => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 h),
      fun h => SlidOnceValid.congr_blocks hhead_eq hprev_eq (c3 h)⟩
  · rcases hbase with ⟨hbi, hgz, hmatch⟩
    refine ⟨?_, ?_, ?_⟩
    · intro st bv h1 h2; rw [hri_un "status" rfl] at h1; rw [hri_un "bi_valid" rfl] at h2; exact hbi st bv h1 h2
    · intro hn st h1; rw [hrf_un "gzhead" rfl] at hn; rw [hri_un "status" rfl] at h1; exact hgz hn st h1
    · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [hrn_un "match_length" rfl] at f1; rw [hri_un "match_available" rfl] at f2
      rw [hrn_un "lookahead" rfl] at f3; rw [hri_un "level" rfl] at f4
      rw [hri_un "strategy" rfl] at f5; rw [hri_un "last_flush" rfl] at f6
      rw [hri_un "block_start" rfl] at f7; rw [hrn_un "strstart" rfl] at f8
      rw [hrn_un "insert" rfl] at f9
      exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, DeflateHeadHorizon.of_reads (hri_un "level" rfl) (hrn_un "matches" rfl) (hrn_un "hash_size" rfl) (hrn_un "w_size" rfl) (hrn_un "strstart" rfl) (hrn_un "lookahead" rfl) hhead_eq hstrict.2⟩
    intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    rw [hri_un "level" rfl] at f1; rw [hrn_un "matches" rfl] at f2
    rw [hrn_un "hash_size" rfl] at f3; rw [hrn_un "w_size" rfl] at f4
    rw [hrn_un "strstart" rfl] at f5; rw [hrn_un "insert" rfl] at f6
    obtain ⟨hh1, hh2⟩ := hstrict.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhead_eq hprev_eq⟩
    obtain ⟨hv, hrv', hlt⟩ := hh1 ho i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv', hlt⟩
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hrn_un "lookahead" rfl] at f1; rw [hri_un "level" rfl] at f2
    rw [hri_un "last_flush" rfl] at f3; rw [hri_un "block_start" rfl] at f4
    rw [hrn_un "strstart" rfl] at f5
    exact hidle lk lv lf bs ss f1 f2 f3 f4 f5

theorem pendingOut_zero_of_invLz {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw : DeflateWitness} {pend : Nat}
    (hinv : DeflateStateInvLazy tags gEnv m strmPtr dw)
    (hp : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend) (h0 : pend = 0) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd : pd = pend := Option.some.inj (r5.symm.trans hp)
  rw [r4, k9 (by omega)]; rfl

end Zlib.Proof
