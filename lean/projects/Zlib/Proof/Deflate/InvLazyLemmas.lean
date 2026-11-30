import Zlib.Proof.Deflate.InvLazyLemmasBase

/-!
# Bit-stream lemmas for the Lazy deflate invariant (`Zlib.Proof.DeflateInvLazyLemmas`)

Copies (renamed `…Lazy`) of `TreesCore.lean`'s `BitStreamHeap.to_deflateStateInv` and
`deflateCore_bitStream_setup` over `DeflateStateInvLazy`; the congruence lemmas live in
`DeflateInvLazyLemmasBase.lean`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

namespace TreesCore

open Zlib.Trees Zlib.Proof.Math.Trees

set_option maxRecDepth 4096

private theorem not_mem_bs_of_bneLz {fld : String}
    (h : (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true) :
    fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl) <;> cases h

private theorem hrv_u16_loopLz {tags : TypeEnv} {mInit m : Mem} {b : BlockId}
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

private theorem deflateStateInvCoreLazy_bitStream_frame {tags : TypeEnv} {gEnv : Env}
    {mInit m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInvCoreLazy tags gEnv mInit (.ptr sb soff) dw)
    (hsb_eq : m.blocks sb = mInit.blocks sb)
    (hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid)
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hst_meta : ∀ s0, mInit.blocks dw.stBid = some s0 →
      ∃ s1, m.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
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
    DeflateStateInvCoreLazy tags gEnv m (.ptr sb soff) dw := by
  have hrn_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf_un fld hnf]
  have hri_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf_un fld hnf]
  refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf_new, ?_, ?_,
    hrv_u16_loopLz hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loopLz hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hrv_u16_loopLz hrv_u16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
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

private theorem symFreq_congr_bytesLz {pblk0 pblk1 : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk1.bytes (litBuf + j) = pblk0.bytes (litBuf + j)) →
      (∀ k < n, symDistAt pblk1 litBuf k = symDistAt pblk0 litBuf k) ∧
      (∀ i, symLtreeFreq pblk1 litBuf n i = symLtreeFreq pblk0 litBuf n i) ∧
      (∀ i, symDtreeFreq pblk1 litBuf n i = symDtreeFreq pblk0 litBuf n i)
  | 0, _ => ⟨fun _ hk => False.elim (Nat.not_lt_zero _ hk), fun _ => rfl, fun _ => rfl⟩
  | n + 1, hby => by
    obtain ⟨ihd, ihl, ihdt⟩ := symFreq_congr_bytesLz n (fun j hj => hby j (by omega))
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

/-- Lift a `BitStreamHeap` back into full `DeflateStateInvLazy` when only bit-stream fields
(`bi_buf`, `bi_valid`, `bi_used`, `pending`) and `pending_buf[pend0..pend)` were modified. -/
theorem BitStreamHeap.to_deflateStateInvLazy {prog : Prog} {gEnv : Env} {m0 mInit m : Mem} {os0 osInit os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat} {writtenSt : List String}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv mInit (.ptr sb soff) dw)
    (hrest : DeflateStateRestTailLazy prog.tags mInit dw)
    (hsb : sb ∉ dw.ownedList)
    (sh : BitStreamHeap prog.tags mInit osInit m os dw.stBid dw.pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hw : ∀ w ∈ writtenSt, w ∈ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String))
    (hpbsz : readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hpend0 : readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "pending" = some pend0)
    (hpo_write : pend0 < pend → readField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hsym_safe : pend0 < pend →
      readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∨
      ∃ litBuf, readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧ pend ≤ litBuf)
    (hbv8 : biValid < 8)
    (hbiUsed : "bi_used" ∈ writtenSt → ∃ bu, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_used" = some bu) :
    DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw := by
  have hcomp := internalStateSchemaComplete_of_init h
  have hsb_some := DeflateStateInvCoreLazy.strm_blk_some h hinv
  have hwin_some : (mInit.blocks dw.winBid).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, (hinv.owned_heap dw.winBid (by simp [DeflateWitness.ownedList])).choose_spec.1⟩
  have hprev_some : (mInit.blocks dw.prevBid).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, (hinv.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])).choose_spec.1⟩
  have hhead_some : (mInit.blocks dw.headBid).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, (hinv.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])).choose_spec.1⟩
  have hsblk0 : mInit.blocks dw.stBid = some hinv.2.1.choose := hinv.2.1.choose_spec.1
  have hnd' := hinv.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd'
  have hsb_ne : sb ≠ dw.stBid ∧ sb ≠ dw.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact ⟨hsb.1, hsb.2.2.2.2⟩
  have heff := sh.eff_blocks_both
  have hsb_eq : m.blocks sb = mInit.blocks sb :=
    heff.2.2.1 sb hsb_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hsb_ne.1 h1; exact hsb_ne.2 h2) id
  have hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid :=
    heff.2.2.1 dw.winBid hwin_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hnd'.1.1 h1.symm; exact hnd'.2.1.2.2 h2) id
  have hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid :=
    heff.2.2.1 dw.prevBid hprev_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hnd'.1.2.1 h1.symm; exact hnd'.2.2.1.2 h2) id
  have hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid :=
    heff.2.2.1 dw.headBid hhead_some (fun ht => touchesBlock_nil _ ht)
      (fun h => by rcases h with h1 | h2; exact hnd'.1.2.2.1 h1.symm; exact hnd'.2.2.2.1 h2) id
  have hrf_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => sh.readField?_unchanged hcomp hsblk0 (fun hfw => not_mem_bs_of_bneLz hnf (hw fld hfw))
  have hrn_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => by unfold readNatField?; rw [hrf_un fld hnf]
  have hrv_mid : ∀ off ty, 212 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    refine sh.readVal_st_unchanged_range hsblk0 (fun i hi => ?_)
    have hoff : (Int64.ofNat off).toInt = (off : Int) := by
      have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      change (BitVec.ofNat 64 off).toInt = (off : Int)
      rw [BitVec.toInt_eq_toNat_cond, h1, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [hoff, Int.toNat_natCast]
    exact outsideStFields_of_bitStream hw (by omega) (by omega)
  have hrv_ptr : ∀ off el, 212 ≤ off → off + 8 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.ptr el) :=
    fun off el h1 h2 => hrv_mid off (.ptr el) h1 (by rw [sizeofTy_ptr]; exact h2)
  have hrv_i32 : ∀ off, 212 ≤ off → off + 4 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .i32) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv_mid off (.int .i32) h1 (by rw [sizeofTy_int]; exact h2)
  have hrv_u16 : ∀ off, 212 ≤ off → off + 2 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv_mid off (.int .u16) h1 (by rw [sizeofTy_int]; exact h2)
  have hrv_u8 : ∀ off, 212 ≤ off → off + 1 ≤ 5900 →
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u8) =
        Sem.readVal prog.tags mInit dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv_mid off (.int .u8) h1 (by rw [sizeofTy_int]; exact h2)
  have hpend_lt64 : pend < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hpend_read : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt hpend_lt64]
  have hbb_read : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf.toNat :=
    TreesCore.StructAt.readNatField?_u16 sh.sAt rfl fd_bi_buf (by vc_field_vals_tac) rfl
  have hbv_i : (BitVec.ofInt IntKind.i32.bits (biValid : Int)).toInt = (biValid : Int) := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hbv_read : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some (biValid : Int) := by
    unfold readIntField?
    rw [sh.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    simp only [bind, Option.bind, hbv_i]
  refine ⟨deflateStateInvCoreLazy_bitStream_frame hinv hsb_eq hwin_eq hprev_eq hhead_eq
    (fun s0 hs0 => by obtain ⟨s1, hs1, h1, h2, h3, h4, _⟩ := sh.stBlk_meta hs0; exact ⟨s1, hs1, h1, h2, h3, h4⟩)
    hrf_un hrv_ptr hrv_i32 hrv_u16 hrv_u8 ?_ ?_, ?_⟩
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending0, symNext, symEnd, optLen, staticLen, matches_,
      biBuf0, biValid0, biUsed0, pblk0,
      hlb, hpbs0, hpbufp, hpout, hp0, hsbuf, hsnext, hsend, hopt, hstat, hmat, _, _, hbiu0,
      hl128, hl32k, hpbs_eq, hse_eq, hsn_le, hpo_le, _, _, hp0_po, _, _, _,
      hpblk0, hpk0, hprw0, hpsz0, hpal0, hpc0, hsc0⟩
    have hpbs_eq' : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz)
    rcases hpbs_eq'.symm with rfl
    have hpend0_eq : pending0 = pend0 := Option.some.inj (hp0.symm.trans hpend0)
    rcases hpend0_eq.symm with rfl
    have hbiu' : ∃ bu, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_used" = some bu := by
      by_cases hmem : "bi_used" ∈ writtenSt
      · exact hbiUsed hmem
      · exact ⟨biUsed0, by unfold readIntField?; rw [sh.readField?_unchanged hcomp hsblk0 hmem]; exact hbiu0⟩
    rcases hbiu' with ⟨biUsed', hbiUsed'⟩
    have hpo_zero_of_write : pend0 < pend → pOutOff = 0 := by
      intro hlt
      have heq := hpout.symm.trans (hpo_write hlt)
      injection heq with hptr; injection hptr with _ hoff
      have h1 : (Int64.ofNat pOutOff).toInt = (0 : Int64).toInt := congrArg Int64.toInt hoff
      have h2 : (Int64.ofNat pOutOff).toInt = (pOutOff : Int) := by
        have hnat : (BitVec.ofNat 64 pOutOff).toNat = pOutOff := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := sh.pbszLt; omega)
        change (BitVec.ofNat 64 pOutOff).toInt = (pOutOff : Int)
        rw [BitVec.toInt_eq_toNat_cond, hnat, ite_eq_left_of_eq_true _ _ (eq_true (by have := sh.pbszLt; omega))]
      rw [h2, show (0 : Int64).toInt = 0 from rfl] at h1; omega
    have hpo_pend : pOutOff + pend ≤ pbsz := by
      by_cases hlt : pend0 < pend
      · rw [hpo_zero_of_write hlt, Nat.zero_add]; exact sh.pendLe
      · have heq : pend = pend0 := by have := sh.pendMono; omega
        rw [heq]; exact hpo_le
    rcases sh.pbufBlk with ⟨pblk1, hpblk1, hprw1, hpsz1, hpcon1⟩
    obtain ⟨pblk1', hpblk1', hmeta_p, _⟩ := heff.2.2.2.1 dw.pbufBid pblk0 hpblk0 (Or.inr (Or.inr rfl)) id
    rw [hpblk1, Option.some.injEq] at hpblk1'; subst pblk1'
    have hbv_ge0 : (0 : Int) ≤ (biValid : Int) := Int.natCast_nonneg biValid
    have hbv_le16 : (biValid : Int) ≤ 16 := Int.ofNat_le.mpr (Nat.le_of_lt (Nat.lt_trans hbv8 (by decide)))
    have hp0_imp : pend = 0 → pOutOff = 0 := fun h0 => hp0_po (Nat.eq_zero_of_le_zero (h0 ▸ sh.pendMono))
    have h8_false : ¬ (8 : Int) ≤ (biValid : Int) := by omega
    have h16_false : ¬ (16 : Int) ≤ (biValid : Int) := by omega
    refine ⟨litBuf, pbsz, pOutOff, pend, symNext, symEnd, optLen, staticLen, matches_,
      biBuf.toNat, (biValid : Int), biUsed', pblk1,
      (hrn_un "lit_bufsize" rfl).trans hlb, (hrn_un "pending_buf_size" rfl).trans hpbs0,
      (hrf_un "pending_buf" rfl).trans hpbufp, (hrf_un "pending_out" rfl).trans hpout,
      hpend_read, (hrf_un "sym_buf" rfl).trans hsbuf,
      (hrn_un "sym_next" rfl).trans hsnext, (hrn_un "sym_end" rfl).trans hsend,
      (hrn_un "opt_len" rfl).trans hopt, (hrn_un "static_len" rfl).trans hstat,
      (hrn_un "matches" rfl).trans hmat, hbb_read, hbv_read, hbiUsed',
      hl128, hl32k, hpbs_eq, hse_eq, hsn_le, hpo_pend, hbv_ge0, hbv_le16, hp0_imp,
      fun h8 => False.elim (h8_false h8), fun h16 => False.elim (h16_false h16), fun h8 => False.elim (h8_false h8),
      hpblk1, hmeta_p.2.2.2.1.trans hpk0, hprw1, hpsz1, hmeta_p.2.1 ▸ hpal0, ?_, ?_⟩
    · intro j hj
      by_cases hlt : pend0 < pend
      · have hpo0 := hpo_zero_of_write hlt; rw [hpo0, Nat.zero_add]
        by_cases hj0 : j < pend0
        · have he := sh.eff; simp only [show pend0 ≠ pend from by omega, ↓reduceIte] at he
          obtain ⟨pb', hpb', _, hout⟩ := he.2.2.2.1 dw.pbufBid pblk0 hpblk0 (Or.inl ⟨(dw.pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
          rw [hpblk1, Option.some.injEq] at hpb'; subst pb'
          have hnot : ¬ InMutRanges [(dw.stBid, 0, 5968), (dw.pbufBid, pend0, pend)] dw.pbufBid j := by
            rintro ⟨r, hr, hrb, h1, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact sh.hne hrb
            · dsimp only at h1; omega
          rw [hout id j hnot]; simpa [hpo0] using hpc0 j hj0
        · exact hpcon1 j (by omega) hj
      · have heq : pend0 = pend := by have := sh.pendMono; omega
        have he := sh.eff; simp only [heq, ↓reduceIte] at he
        have hpeq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid :=
          he.2.2.1 dw.pbufBid (by simp [hpblk0])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
        rw [hpblk1, hpblk0, Option.some.injEq] at hpeq; subst hpeq
        exact hpc0 j (by omega)
    · intro j hj
      by_cases hlt : pend0 < pend
      · by_cases hin : pend0 ≤ litBuf + j ∧ litBuf + j < pend
        · exact hpcon1 (litBuf + j) hin.1 hin.2
        · have he := sh.eff; simp only [show pend0 ≠ pend from by omega, ↓reduceIte] at he
          obtain ⟨pb', hpb', _, hout⟩ := he.2.2.2.1 dw.pbufBid pblk0 hpblk0 (Or.inl ⟨(dw.pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
          rw [hpblk1, Option.some.injEq] at hpb'; subst pb'
          have hnot : ¬ InMutRanges [(dw.stBid, 0, 5968), (dw.pbufBid, pend0, pend)] dw.pbufBid (litBuf + j) := by
            rintro ⟨r, hr, hrb, h1, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact sh.hne hrb
            · dsimp only at h1 h2; omega
          rw [hout id (litBuf + j) hnot]; exact hsc0 j hj
      · have heq : pend0 = pend := by have := sh.pendMono; omega
        have he := sh.eff; simp only [heq, ↓reduceIte] at he
        have hpeq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid :=
          he.2.2.1 dw.pbufBid (by simp [hpblk0])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
        rw [hpblk1, hpblk0, Option.some.injEq] at hpeq; subst hpeq
        exact hsc0 j hj
  · rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with
      ⟨litBuf, symNext, optLen, staticLen, pblk0, f1, f2, f3, f4, hp0, ho, hs, hmod, hd, hlt1, hdt1, hbl1⟩
    rcases sh.pbufBlk with ⟨pblk1, hpblk1, _⟩
    have hby_sym : ∀ j < 3 * (symNext / 3), pblk1.bytes (litBuf + j) = pblk0.bytes (litBuf + j) := by
      intro j hj
      by_cases hlt : pend0 < pend
      · rcases hsym_safe hlt with hsn0 | ⟨lb', hlb', hple_lb⟩
        · have : symNext = 0 := Option.some.inj (f2.symm.trans hsn0)
          omega
        · have hlb_eq : lb' = litBuf := Option.some.inj (hlb'.symm.trans f1)
          rcases hlb_eq.symm with rfl
          have he := sh.eff; simp only [show pend0 ≠ pend from by omega, ↓reduceIte] at he
          obtain ⟨pb', hpb', _, hout⟩ := he.2.2.2.1 dw.pbufBid pblk0 hp0
            (Or.inl ⟨(dw.pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
          rw [hpblk1, Option.some.injEq] at hpb'; subst pb'
          have hnot : ¬ InMutRanges [(dw.stBid, 0, 5968), (dw.pbufBid, pend0, pend)] dw.pbufBid (litBuf + j) := by
            rintro ⟨r, hr, hrb, _, h2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact sh.hne hrb
            · dsimp only at h2; omega
          exact hout id (litBuf + j) hnot
      · have heq : pend0 = pend := by have := sh.pendMono; omega
        have he := sh.eff; simp only [heq, ↓reduceIte] at he
        have hpeq : m.blocks dw.pbufBid = mInit.blocks dw.pbufBid :=
          he.2.2.1 dw.pbufBid (by simp [hp0])
            (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
        rw [hpblk1, hp0, Option.some.injEq] at hpeq; subst hpeq; rfl
    obtain ⟨hd_eq, hlt_eq, hdt_eq⟩ := symFreq_congr_bytesLz (symNext / 3) hby_sym
    refine ⟨litBuf, symNext, optLen, staticLen, pblk1,
      (hrn_un "lit_bufsize" rfl).trans f1, (hrn_un "sym_next" rfl).trans f2,
      (hrn_un "opt_len" rfl).trans f3, (hrn_un "static_len" rfl).trans f4,
      hpblk1, ho, hs, hmod, fun k hk => hd_eq k hk ▸ hd k hk, ?_, ?_, ?_⟩
    · intro i hi; rw [hlt_eq i]; exact (hrv_u16 _ (by omega) (by omega)).trans (hlt1 i hi)
    · intro i hi; rw [hdt_eq i]; exact (hrv_u16 _ (by omega) (by omega)).trans (hdt1 i hi)
    · intro i hi; exact (hrv_u16 _ (by omega) (by omega)).trans (hbl1 i hi)
  · have hri_un : ∀ fld, (fld != "bi_buf" && fld != "bi_valid" && fld != "bi_used" && fld != "pending") = true →
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags mInit (.ptr dw.stBid 0) "internal_state" fld :=
      fun fld hnf => by unfold readIntField?; rw [hrf_un fld hnf]
    rcases hrest with ⟨⟨hgz, hmatch⟩, hhash, hidle⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro _ bv' _ hbv' _
      have heq := Option.some.inj (hbv_read.symm.trans hbv')
      omega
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


theorem deflateCoreLazy_bitStream_setup {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {pend bv pbsz : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hbv : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz) :
    ∃ (biBuf : BV16) (pblk : Block),
      dw.stBid ≠ dw.pbufBid ∧
      StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty ∧
      Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr dw.pbufBid 0) ∧
      Sem.readVal prog.tags m dw.stBid 40 (.typedef "ulg" (.int .u64)) =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) ∧
      Sem.readVal prog.tags m dw.stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf) ∧
      Sem.readVal prog.tags m dw.stBid 5940 (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))) ∧
      m.blocks dw.pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size ∧
      pend ≤ pbsz ∧ bv ≤ 16 ∧ pbsz < 2 ^ 63 := by
  have hok := internalStateLayoutOK_of_init h
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, pOutOff, pending0, _, _, _, _, _,
    biBuf0, biValid0, _, pblk,
    _, hpbs0, hpbufp, _, hp0, _, _, _, _, _, _, hbb0, hbv0, _,
    _, hl32k, hpbs_eq, _, _, hpo_le, hbv_lo, hbv_hi, _, _, _, _,
    hpblk, _, hprw, hpsz, _, _, _⟩
  have hpbs_eq' : pbufSize = pbsz := Option.some.inj (hpbs0.symm.trans hpbsz)
  rcases hpbs_eq'.symm with rfl
  have hpend_eq : pending0 = pend := Option.some.inj (hp0.symm.trans hpend)
  rcases hpend_eq.symm with rfl
  have hstAt := DeflateStateInvCoreLazy.to_structAt_empty h hinv
  have hne := DeflateStateInvCoreLazy.stBid_ne_pbufBid hinv
  have hpb_rv : Sem.readVal prog.tags m dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf hpbufp
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m dw.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hp0
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl hbb0
  let biBuf : BV16 := BitVec.ofNat IntKind.u16.bits biBuf0
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv
  have hbv_eq_nat : (bv : Int) = biValid0 := by
    unfold readIntField? readField? at hbv0
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem fd_bi_valid).1
    dsimp only [internalStateSchema] at hfl
    simp only [hfl, bind, Option.bind] at hbv0
    have hrv' : Sem.readVal prog.tags m dw.stBid (Int64.ofInt ((0 : Int64).toInt + (5940 : Nat))) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))) := hbv_rv
    rw [hrv'] at hbv0
    have hi := Option.some.inj hbv0
    have hlt31 : bv < 2 ^ 31 := (readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv).1
    simp only [IntKind.bits, BitVec.toInt_ofInt] at hi
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hi
    exact hi
  exact ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv,
    by simpa [bv_toInt_zero] using hbb_rv, by simpa [bv_toInt_zero] using hbv_rv,
    hpblk, hprw, hpsz, by omega, by omega, by omega⟩


end TreesCore

end Zlib.Proof
