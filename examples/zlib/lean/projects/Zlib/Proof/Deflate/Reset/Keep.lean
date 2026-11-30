import Zlib.Proof.Deflate.Reset.Spec

/-!
# Building blocks for `deflateResetKeep` (`Zlib.Proof.DeflateResetKeep`)

Pure post-assembly lemmas for the `deflateResetKeep` spec: transfer of `DeflateAllocInv` across the
field updates of `deflateResetKeep` + `_tr_init`, and the `DeflateSymTreeInv` established by `_tr_init`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `internal_state` fields written by `deflateResetKeep` (including its `_tr_init` call). -/
def resetKeepWritten : List String :=
  ["wrap", "gzhead", "last_flush", "status", "block_start", "lookahead", "match_length",
   "prev_length", "match_available", "matches", "pending", "pending_out", "bi_buf", "bi_valid",
   "bi_used", "opt_len", "static_len", "sym_next", "l_desc", "d_desc", "bl_desc", "dyn_ltree",
   "dyn_dtree", "bl_tree"]

/-- `DeflateAllocInv` transfer across the `deflateResetKeep` field updates. -/
theorem allocInv_resetKeep_frame {tags : TypeEnv} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (ha : DeflateAllocInv tags m (.ptr sb soff) dw)
    (hs_st : readField? tags m' (.ptr sb soff) "z_stream_s" "state" =
      readField? tags m (.ptr sb soff) "z_stream_s" "state")
    (hs_za : readField? tags m' (.ptr sb soff) "z_stream_s" "zalloc" =
      readField? tags m (.ptr sb soff) "z_stream_s" "zalloc")
    (hs_zf : readField? tags m' (.ptr sb soff) "z_stream_s" "zfree" =
      readField? tags m (.ptr sb soff) "z_stream_s" "zfree")
    (hs_op : readField? tags m' (.ptr sb soff) "z_stream_s" "opaque" =
      readField? tags m (.ptr sb soff) "z_stream_s" "opaque")
    (hst_meta : ∀ s0, m.blocks dw.stBid = some s0 →
      ∃ s1, m'.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hwin_eq : m'.blocks dw.winBid = m.blocks dw.winBid)
    (hprev_eq : m'.blocks dw.prevBid = m.blocks dw.prevBid)
    (hhead_eq : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hpbuf_eq : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hrf : ∀ fld, fld ∉ resetKeepWritten →
      readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hwrap : ∃ wrap, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap ∧
      -2 ≤ wrap ∧ wrap ≤ 2)
    (hgz : readField? tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null)
    (hlf : ∃ lf, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf)
    (hstat : ∃ status, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some status ∧
      status ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int))
    (hbs : ∃ v, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some v)
    (hla : ∃ v, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some v)
    (hml : ∃ v, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "match_length" = some v)
    (hpl : ∃ v, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "prev_length" = some v)
    (hma : ∃ v, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "match_available" = some v)
    (hmt : ∃ v, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some v)
    (hrv_i32 : ∀ off, off = 2912 ∨ off = 2936 ∨ off = 2960 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat off) (.int .i32) =
        Sem.readVal tags m dw.stBid (Int64.ofNat off) (.int .i32))
    (hlt : ∀ i < 573, ∃ fc dl : BitVec 16,
      Sem.readVal tags m' dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m' dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hdt : ∀ i < 61, ∃ fc dl : BitVec 16,
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hbt : ∀ i < 39, ∃ fc dl : BitVec 16,
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl))
    (hblc : ∀ i < 16, Sem.readVal tags m' dw.stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16) =
      Sem.readVal tags m dw.stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16))
    (hdep : ∀ i < 573, Sem.readVal tags m' dw.stBid (Int64.ofNat (5308 + i)) (.int .u8) =
      Sem.readVal tags m dw.stBid (Int64.ofNat (5308 + i)) (.int .u8)) :
    DeflateAllocInv tags m' (.ptr sb soff) dw := by
  have hrn : ∀ fld, fld ∉ resetKeepWritten →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readNatField?; rw [hrf fld hnf]
  have hri : ∀ fld, fld ∉ resetKeepWritten →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    unfold readIntField?; rw [hrf fld hnf]
  rcases ha with ⟨hnd, ⟨hsc_st, hsc_za, hsc_zf, hsc_heap, hsc_strm, _⟩, ⟨op, hop, hopok⟩, _, _,
    ⟨gi, me, _, lv, sg, h1, h2, h2e, _, h4, h4l, h4h, h5, h5l, h5h⟩,
    ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp, hprevH,
      hprevBA, hprevNP,
      ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        hhp, hhb, hhk, hhpr, hhsz, hhal, hhba⟩,
      ⟨_, _, pm, _, ss, ms, _, _, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        _, _, f3, _, f5, f6, _, _, f9, f10, f11, f12, f13, f14, f15,
        c1, c2, c3, c4, c5, hwb_eq, hwcon⟩⟩,
    ⟨lb, pbs, se, _, pblk, r1, r2, r3, r6, r8, _, k1, k2, k3, k4, pb1, pb2, pb3, pb4, pb5⟩,
    ⟨lm, dm, bm, hl, hmx, q1, q2, q3, q4, q5, d1, d2, d3, d4⟩, _, _, _, hblc0, hdep0⟩
  obtain ⟨bsv, hbsv⟩ := hbs
  obtain ⟨lav, hlav⟩ := hla
  obtain ⟨mlv, hmlv⟩ := hml
  obtain ⟨plv, hplv⟩ := hpl
  obtain ⟨mav, hmav⟩ := hma
  obtain ⟨mtv, hmtv⟩ := hmt
  obtain ⟨lfv, hlfv⟩ := hlf
  obtain ⟨stv, hstv, hstm⟩ := hstat
  have hst_heap : HeapRwBlock m' dw.stBid 5968 8 := by
    rcases hsc_heap with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
    obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
    exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
  refine ⟨hnd, ⟨hs_st.trans hsc_st, hs_za.trans hsc_za, hs_zf.trans hsc_zf, hst_heap,
      (hrf "strm" (by decide)).trans hsc_strm, stv, hstv, hstm⟩,
    ⟨op, hs_op.trans hop, hopok⟩, hwrap, ⟨.null, hgz, Or.inl rfl⟩,
    ⟨gi, me, lfv, lv, sg, (hrn "gzindex" (by decide)).trans h1, (hrn "method" (by decide)).trans h2, h2e,
      hlfv, (hri "level" (by decide)).trans h4, h4l, h4h, (hri "strategy" (by decide)).trans h5, h5l, h5h⟩,
    ⟨wb, ws, wm, wins, (hrn "w_bits" (by decide)).trans hw1, (hrn "w_size" (by decide)).trans hw2,
      (hrn "w_mask" (by decide)).trans hw3, (hrn "window_size" (by decide)).trans hw4,
      hwb1, hwb2, hws, hwm, hwins, (hrf "window" (by decide)).trans hwinp, hwinH.congr_blocks hwin_eq,
      (hrf "prev" (by decide)).trans hprevp, hprevH.congr_blocks hprev_eq,
      fun blk hb' => hprevBA blk (hprev_eq ▸ hb'), hprevNP.congr_block hprev_eq,
      ⟨ih, hb, hs, hm, hsh, hblk,
        (hrn "ins_h" (by decide)).trans hi1, (hrn "hash_bits" (by decide)).trans hi2,
        (hrn "hash_size" (by decide)).trans hi3, (hrn "hash_mask" (by decide)).trans hi4,
        (hrn "hash_shift" (by decide)).trans hi5,
        hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
        (hrf "head" (by decide)).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba⟩,
      ⟨bsv, mlv, pm, mav, ss, ms, lav, plv, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
        hbsv, hmlv, (hrn "prev_match" (by decide)).trans f3, hmav,
        (hrn "strstart" (by decide)).trans f5, (hrn "match_start" (by decide)).trans f6,
        hlav, hplv,
        (hrn "max_chain_length" (by decide)).trans f9, (hrn "max_lazy_match" (by decide)).trans f10,
        (hrn "good_match" (by decide)).trans f11, (hri "nice_match" (by decide)).trans f12,
        (hrn "insert" (by decide)).trans f13, (hri "slid" (by decide)).trans f14,
        (hrn "high_water" (by decide)).trans f15,
        c1, c2, c3, c4, c5, hwin_eq.trans hwb_eq, hwcon⟩⟩,
    ⟨lb, pbs, se, mtv, pblk, (hrn "lit_bufsize" (by decide)).trans r1,
      (hrn "pending_buf_size" (by decide)).trans r2, (hrf "pending_buf" (by decide)).trans r3,
      (hrf "sym_buf" (by decide)).trans r6, (hrn "sym_end" (by decide)).trans r8, hmtv,
      k1, k2, k3, k4, hpbuf_eq.trans pb1, pb2, pb3, pb4, pb5⟩,
    ⟨lm, dm, bm, hl, hmx, (hrv_i32 2912 (Or.inl rfl)).trans q1, (hrv_i32 2936 (Or.inr (Or.inl rfl))).trans q2,
      (hrv_i32 2960 (Or.inr (Or.inr rfl))).trans q3,
      (hri "heap_len" (by decide)).trans q4, (hri "heap_max" (by decide)).trans q5, d1, d2, d3, d4⟩,
    hlt, hdt, hbt, ?_, ?_⟩
  · intro i hi; rcases hblc0 i hi with ⟨bv, hbv⟩; exact ⟨bv, (hblc i hi).trans hbv⟩
  · intro i hi; rcases hdep0 i hi with ⟨bv, hbv⟩; exact ⟨bv, (hdep i hi).trans hbv⟩

/-- `DeflateSymTreeInv` right after `_tr_init` (`sym_next = opt_len = static_len = 0`, fresh frequencies). -/
theorem symTreeInv_of_trInit_dr {tags : TypeEnv} {m : Mem} {dw : DeflateWitness} {lb : Nat} {pblk : Block}
    (hlb : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lb)
    (hsn : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hol : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "opt_len" = some 0)
    (hsl : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "static_len" = some 0)
    (hpb : m.blocks dw.pbufBid = some pblk)
    (hlt : ∀ i < 286, Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (if i = 256 then 1 else 0))))
    (hdt : ∀ i < 30, Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) = some (.int .u16 0#16))
    (hbt : ∀ i < 19, Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 0#16)) :
    DeflateSymTreeInv tags m dw :=
  ⟨lb, 0, 0, 0, pblk, hlb, hsn, hol, hsl, hpb, rfl, rfl, rfl,
    fun _ hk => absurd hk (Nat.not_lt_zero _), fun i hi => hlt i hi, fun i hi => hdt i hi, hbt⟩

end Zlib.Proof
