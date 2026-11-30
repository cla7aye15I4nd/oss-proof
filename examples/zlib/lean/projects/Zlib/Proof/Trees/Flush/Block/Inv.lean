import Zlib.Proof.Trees.Flush.Block.Frame

/-!
# `_tr_flush_block` stage (vi) core: `DeflateStateInv` after the flush (`Zlib.Proof.TreesFlushBlockInv`)

`deflateStateInv_after_flush` rebuilds the full `DeflateStateInv` of the post-state of
`_tr_flush_block` from the pre-state invariant, when

* only the "flush" fields of `internal_state` changed (`bi_*`, `pending`, `opt_len`, `static_len`,
  `sym_next`, `matches`, `heap_len`, `heap_max`, and the tree / heap / depth region
  `[212, 5900)` except the six `tree_desc` pointers), so the 36 fields in `tfbCoreFields` are unchanged;
* the stream's `state`/`zalloc`/`zfree`/`opaque`/`adler` fields and the window/prev/head blocks are
  unchanged;
* the new tree-region shape facts, the new `pending_buf` part and the new `DeflateSymTreeInv`
  (established by `init_block`) are supplied;
* `matches = 0` afterwards and `level ≠ 0 ∨ matches = 0` before (so the hash-chain conjuncts transfer).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore

/-- Fields of `internal_state` read by `DeflateStateInv` that `_tr_flush_block` never writes. -/
def tfbCoreFields : List String :=
  ["strm", "status", "wrap", "gzhead", "gzindex", "method", "last_flush", "level", "strategy",
   "w_bits", "w_size", "w_mask", "window_size", "window", "prev", "ins_h", "hash_bits",
   "hash_size", "hash_mask", "hash_shift", "head", "block_start", "match_length", "prev_match",
   "match_available", "strstart", "match_start", "lookahead", "prev_length", "max_chain_length",
   "max_lazy_match", "good_match", "nice_match", "insert", "slid", "high_water"]

/-- The `pending_buf` conjunct of `DeflateStateInvCore`. -/
def TfbPbufPart (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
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
    (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u)

/-- The tree / heap / depth region conjuncts of `DeflateStateInvCore` (offsets `[212, 5900)`). -/
def TfbTreeRegion (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  (∃ lmc dmc blmc heapLen heapMax,
    Sem.readVal tags m dw.stBid 2912 (.int .i32) = some (.int .i32 lmc) ∧
    Sem.readVal tags m dw.stBid 2936 (.int .i32) = some (.int .i32 dmc) ∧
    Sem.readVal tags m dw.stBid 2960 (.int .i32) = some (.int .i32 blmc) ∧
    readIntField? tags m (.ptr dw.stBid 0) "internal_state" "heap_len" = some heapLen ∧
    readIntField? tags m (.ptr dw.stBid 0) "internal_state" "heap_max" = some heapMax ∧
    0 ≤ heapLen ∧ heapLen ≤ 572 ∧ 0 ≤ heapMax ∧ heapMax ≤ 573) ∧
  (∀ i < 573, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 61, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 39, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 16, ∃ bv : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16) = some (.int .u16 bv)) ∧
  (∀ i < 573, ∃ bv : BitVec 8,
    Sem.readVal tags m dw.stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 bv))

theorem deflateStateInv_after_flush {tags : TypeEnv} {gEnv : Env}
    {mInit m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv mInit (.ptr sb soff) dw)
    (hstrm : ∀ fld ∈ (["state", "zalloc", "zfree", "opaque", "adler"] : List String),
      readField? tags m (.ptr sb soff) "z_stream_s" fld = readField? tags mInit (.ptr sb soff) "z_stream_s" fld)
    (hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid)
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hst_meta : ∀ s0, mInit.blocks dw.stBid = some s0 →
      ∃ s1, m.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld ∈ tfbCoreFields,
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags mInit (.ptr dw.stBid 0) "internal_state" fld)
    (hrv_desc : ∀ off ∈ ([2904, 2920, 2928, 2944, 2952, 2968] : List Nat), ∀ el,
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.ptr el))
    (htree : TfbTreeRegion tags m dw)
    (hpbuf : TfbPbufPart tags m dw)
    (hsymt : DeflateSymTreeInv tags m dw)
    (hmatch0 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some 0)
    (hlvl_or : ∀ level matches0,
      readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hstat : ∃ st, readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st) :
    DeflateStateInv tags gEnv m (.ptr sb soff) dw := by
  have hrn_un : ∀ fld ∈ tfbCoreFields,
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hrf_un fld hf]
  have hri_un : ∀ fld ∈ tfbCoreFields,
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hrf_un fld hf]
  have hmatchesI : ∃ mt, readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hmt, _⟩
    exact ⟨mt, hmt⟩
  obtain ⟨mtI, hmtI⟩ := hmatchesI
  rcases htree with ⟨hmc, h573, h61, h39, h16, h5308⟩
  have hcore : DeflateStateInvCore tags gEnv m (.ptr sb soff) dw := by
    have hinv1 := hinv.1
    refine ⟨hinv1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf, ?_, hmc, h573, h61, h39,
      h16, h5308, ?_, hsymt⟩
    · rcases hinv1.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
      obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
      exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
    · exact (hstrm "state" (by simp)).trans hinv1.2.2.1
    · exact (hstrm "zalloc" (by simp)).trans hinv1.2.2.2.1
    · exact (hstrm "zfree" (by simp)).trans hinv1.2.2.2.2.1
    · rcases hinv1.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, (hstrm "opaque" (by simp)).trans hop, h⟩
    · rcases hinv1.2.2.2.2.2.2.1 with ⟨ad, had⟩
      refine ⟨ad, Eq.trans ?_ had⟩
      unfold readNatField?; rw [hstrm "adler" (by simp)]
    · exact (hrf_un "strm" (by simp [tfbCoreFields])).trans hinv1.2.2.2.2.2.2.2.1
    · rcases hinv1.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩
      exact ⟨st, (hri_un "status" (by simp [tfbCoreFields])).trans hst, hm⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi, hng⟩
      exact ⟨w, (hri_un "wrap" (by simp [tfbCoreFields])).trans hw1, hlo, hhi,
        fun h => (hri_un "status" (by simp [tfbCoreFields])).trans (hng h)⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩
      exact ⟨g, (hrf_un "gzhead" (by simp [tfbCoreFields])).trans hg, h⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
      exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" (by simp [tfbCoreFields])).trans h1,
        (hrn_un "method" (by simp [tfbCoreFields])).trans h2, h2e,
        (hri_un "last_flush" (by simp [tfbCoreFields])).trans h3,
        (hri_un "level" (by simp [tfbCoreFields])).trans h4, h4l, h4h,
        (hri_un "strategy" (by simp [tfbCoreFields])).trans h5, h5l, h5h⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm,
        hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
      refine ⟨wb, ws, wm, wins,
        (hrn_un "w_bits" (by simp [tfbCoreFields])).trans hw1, (hrn_un "w_size" (by simp [tfbCoreFields])).trans hw2,
        (hrn_un "w_mask" (by simp [tfbCoreFields])).trans hw3,
        (hrn_un "window_size" (by simp [tfbCoreFields])).trans hw4,
        hwb1, hwb2, hws, hwm, hwins,
        (hrf_un "window" (by simp [tfbCoreFields])).trans hwinp, hwinH.congr_blocks hwin_eq,
        (hrf_un "prev" (by simp [tfbCoreFields])).trans hprevp, hprevH.congr_blocks hprev_eq,
        fun blk hb => hprevBA blk (hprev_eq ▸ hb), hprevNP.congr_block hprev_eq, ?_, ?_⟩
      · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1,
          hhsh2, hih, hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
        refine ⟨ih, hb, hs, hm, hsh, hblk,
          (hrn_un "ins_h" (by simp [tfbCoreFields])).trans hi1,
          (hrn_un "hash_bits" (by simp [tfbCoreFields])).trans hi2,
          (hrn_un "hash_size" (by simp [tfbCoreFields])).trans hi3,
          (hrn_un "hash_mask" (by simp [tfbCoreFields])).trans hi4,
          (hrn_un "hash_shift" (by simp [tfbCoreFields])).trans hi5,
          hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
          (hrf_un "head" (by simp [tfbCoreFields])).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba, ?_⟩
        intro i hi; rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hhrd i hi
      · rcases hmatch with ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
          f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
          c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
        exact ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
          (hri_un "block_start" (by simp [tfbCoreFields])).trans f1,
          (hrn_un "match_length" (by simp [tfbCoreFields])).trans f2,
          (hrn_un "prev_match" (by simp [tfbCoreFields])).trans f3,
          (hri_un "match_available" (by simp [tfbCoreFields])).trans f4,
          (hrn_un "strstart" (by simp [tfbCoreFields])).trans f5,
          (hrn_un "match_start" (by simp [tfbCoreFields])).trans f6,
          (hrn_un "lookahead" (by simp [tfbCoreFields])).trans f7,
          (hrn_un "prev_length" (by simp [tfbCoreFields])).trans f8,
          (hrn_un "max_chain_length" (by simp [tfbCoreFields])).trans f9,
          (hrn_un "max_lazy_match" (by simp [tfbCoreFields])).trans f10,
          (hrn_un "good_match" (by simp [tfbCoreFields])).trans f11,
          (hri_un "nice_match" (by simp [tfbCoreFields])).trans f12,
          (hrn_un "insert" (by simp [tfbCoreFields])).trans f13,
          (hri_un "slid" (by simp [tfbCoreFields])).trans f14,
          (hrn_un "high_water" (by simp [tfbCoreFields])).trans f15,
          c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin_eq.trans hwb_eq, hwcon⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
      exact ⟨b1, b2, b3, g1, g2, g3,
        (hrv_desc 2904 (by simp) _).trans r1, (hrv_desc 2920 (by simp) _).trans r2,
        (hrv_desc 2928 (by simp) _).trans r3, (hrv_desc 2944 (by simp) _).trans r4,
        (hrv_desc 2952 (by simp) _).trans r5, (hrv_desc 2968 (by simp) _).trans r6⟩
    · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
      rw [hri_un "level" (by simp [tfbCoreFields])] at hl
      rw [hrn_un "w_size" (by simp [tfbCoreFields])] at hws
      rw [hrn_un "insert" (by simp [tfbCoreFields])] at hins
      rw [hrn_un "hash_size" (by simp [tfbCoreFields])] at hhs
      rw [hrn_un "strstart" (by simp [tfbCoreFields])] at hss
      have hm0 : matches_ = 0 := Option.some.inj (hm.symm.trans hmatch0)
      subst hm0
      rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level mtI wsize hsize strstart insert
        hl hmtI hws hhs hss hins with ⟨c2, _⟩
      exact ⟨fun _ => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 (hlvl_or level mtI hl hmtI)),
        fun h => absurd h.2 (by decide)⟩
  refine ⟨hcore, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro st bv h1 _ hlt
    rw [hri_un "status" (by simp [tfbCoreFields])] at h1
    obtain ⟨st0, hst0, hge⟩ := hstat
    have := Option.some.inj (h1.symm.trans hst0); omega
  · intro hn st h1
    rw [hrf_un "gzhead" (by simp [tfbCoreFields])] at hn
    rw [hri_un "status" (by simp [tfbCoreFields])] at h1
    exact hinv.2.1.2.1 hn st h1
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hrn_un "match_length" (by simp [tfbCoreFields])] at f1
    rw [hri_un "match_available" (by simp [tfbCoreFields])] at f2
    rw [hrn_un "lookahead" (by simp [tfbCoreFields])] at f3
    rw [hri_un "level" (by simp [tfbCoreFields])] at f4
    rw [hri_un "strategy" (by simp [tfbCoreFields])] at f5
    rw [hri_un "last_flush" (by simp [tfbCoreFields])] at f6
    rw [hri_un "block_start" (by simp [tfbCoreFields])] at f7
    rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f8
    rw [hrn_un "insert" (by simp [tfbCoreFields])] at f9
    exact hinv.2.1.2.2 ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, ?_⟩
    · intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      rw [hri_un "level" (by simp [tfbCoreFields])] at f1
      rw [hrn_un "hash_size" (by simp [tfbCoreFields])] at f3
      rw [hrn_un "w_size" (by simp [tfbCoreFields])] at f4
      rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f5
      rw [hrn_un "insert" (by simp [tfbCoreFields])] at f6
      have hm0 : mt = 0 := Option.some.inj (f2.symm.trans hmatch0)
      subst hm0
      obtain ⟨hh1, _⟩ := hinv.2.2.1.1 lv mtI hs ws ss ins f1 hmtI f3 f4 f5 f6
      refine ⟨fun _ i hi => ?_, fun h => absurd h.2 (by decide)⟩
      obtain ⟨hv, hrv, hlt⟩ := hh1 (hlvl_or lv mtI f1 hmtI) i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv, hlt⟩
    · intro lv mt hs ws ss lk f1 f2 f3 f4 f5 f6
      rw [hri_un "level" (by simp [tfbCoreFields])] at f1
      rw [hrn_un "hash_size" (by simp [tfbCoreFields])] at f3
      rw [hrn_un "w_size" (by simp [tfbCoreFields])] at f4
      rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f5
      rw [hrn_un "lookahead" (by simp [tfbCoreFields])] at f6
      have hm0 : mt = 0 := Option.some.inj (f2.symm.trans hmatch0)
      subst hm0
      obtain ⟨hh1, _⟩ := hinv.2.2.1.2 lv mtI hs ws ss lk f1 hmtI f3 f4 f5 f6
      refine ⟨fun _ i hi => ?_, fun h => absurd h.2 (by decide)⟩
      obtain ⟨hv, hrv, hlt⟩ := hh1 (hlvl_or lv mtI f1 hmtI) i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv, hlt⟩
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hrn_un "lookahead" (by simp [tfbCoreFields])] at f1
    rw [hri_un "level" (by simp [tfbCoreFields])] at f2
    rw [hri_un "last_flush" (by simp [tfbCoreFields])] at f3
    rw [hri_un "block_start" (by simp [tfbCoreFields])] at f4
    rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f5
    exact hinv.2.2.2 lk lv lf bs ss f1 f2 f3 f4 f5

end Zlib.Proof.TreesFlushBlock
