import Zlib.Proof.Deflate.Stored.SlideG

/-!
# `deflate_stored` A1bc end: invariant setter and frames (`Zlib.Proof.DeflateStoredA1bcX`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- M11 across the A1bc step: `strstart` grows, or the window slid (`strstart` lowered by `w_size`, `matches`
0 → 1, or `matches ≥ 2`); `head`, `level`, `hash_size`, `w_size`, `lookahead` unchanged. -/
theorem ds_hz_gen {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {ss1 ss2 mt1 mt2 w : Nat}
    (e1 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "level" =
      readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level")
    (e3 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" =
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size")
    (e4 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" =
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size")
    (e6 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" =
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead")
    (hlv : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (hw : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some w)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss1)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hmt1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some mt1)
    (hmt2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some mt2)
    (hcase : (mt2 = mt1 ∧ ss1 ≤ ss2) ∨ (mt2 ≠ 0 ∧ (mt2 = 1 → mt1 = 0) ∧ w ≤ ss1 ∧ ss1 - w ≤ ss2))
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (h : DeflateHeadHorizon tags m1 dw) : DeflateHeadHorizon tags m2 dw := by
  intro lv mt hs ws ss lk f1 f2 f3 f4 f5 f6
  rw [e1] at f1; rw [e3] at f3; rw [e4] at f4; rw [e6] at f6
  have elv : lv = 0 := Option.some.inj (f1.symm.trans hlv)
  have ews : ws = w := Option.some.inj (f4.symm.trans hw)
  have emt : mt = mt2 := Option.some.inj (f2.symm.trans hmt2)
  have ess : ss = ss2 := Option.some.inj (f5.symm.trans hss2)
  obtain ⟨hh1, hh2⟩ := h 0 mt1 hs w ss1 lk hlv hmt1 f3 hw hss1 f6
  rcases hcase with ⟨hm, hle⟩ | ⟨hne, h10, hwle, hle⟩
  · refine ⟨fun ho i hi => ?_, fun ha i hi => ?_⟩
    · have ho' : (0 : Int) ≠ 0 ∨ mt1 = 0 := by
        rcases ho with h' | h'
        · exact absurd elv h'
        · exact Or.inr (by omega)
      obtain ⟨hv, hrv, hlt⟩ := hh1 ho' i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩
    · obtain ⟨hv, hrv, hlt⟩ := hh2 ⟨rfl, by omega⟩ i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩
  · refine ⟨fun ho => ?_, fun ha i hi => ?_⟩
    · exfalso
      rcases ho with h' | h'
      · exact h' elv
      · exact hne (by omega)
    · have hm1 : mt1 = 0 := h10 (by omega)
      obtain ⟨hv, hrv, hlt⟩ := hh1 (Or.inr hm1) i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩

/-- `ds_inv_setA1` with the level-0 chain clauses supplied for every `matches` value. -/
theorem ds_inv_setGen {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness} {ss ins ss2 ins2 hw2 winS : Nat} {bs bs2 : Int} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hzs5 : ∀ fld, fld ∈ (["state", "zalloc", "zfree", "opaque", "adler"] : List String) →
      readField? tags m2 (.ptr sb soff) "z_stream_s" fld = readField? tags m1 (.ptr sb soff) "z_stream_s" fld)
    {wblk2 : Block} (hwh2 : HeapRwBlock m2 dw.winBid winS 1) (hwb2 : m2.blocks dw.winBid = some wblk2)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy tags ty ≤ 5888 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hins1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some ins)
    (hbs1 : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (hws1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "window_size" = some winS)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hins2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some ins2)
    (hhw2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw2)
    {mt2 : Nat} (hmt2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some mt2)
    (hch : ∀ hs ws, readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      (mt2 = 0 → ValidPrevChain tags m2 dw.headBid dw.prevBid hs ws ss2 ∧
        ∀ i < hs, ∃ hv : BitVec 16,
          Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
          (hv.toNat = 0 ∨ hv.toNat + ins2 < ss2)) ∧
      (mt2 = 1 → SlidOnceValid tags m2 dw.headBid dw.prevBid hs ws ss2 ins2))
    (hhz : DeflateHeadHorizon tags m2 dw)
    (hbs2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs2)
    (hinsle : ins2 ≤ ss2) (hssws : ss2 ≤ winS) (hbs20 : 0 ≤ bs2)
    (hhwws : hw2 ≤ winS) (hsshw : ss2 ≤ hw2) (hbsA : 0 ≤ (ss2 : Int) - bs2) (hbsB : (ss2 : Int) - bs2 ≤ 2 ^ 30)
    (hbytes2 : ∀ wblk, m2.blocks dw.winBid = some wblk → ∀ j < hw2, ∃ u : UInt8, wblk.bytes j = .byte u)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl = 0)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hstrict, hidl⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  have hsc' := hsc
  rcases hsc' with ⟨_, _, _, _, _, _, _, _, r3', _, _, _, r5', _, _⟩
  refine ⟨⟨hnd, hst2, (hzs5 _ (by simp)).trans hs1, (hzs5 _ (by simp)).trans hs2, (hzs5 _ (by simp)).trans hs3,
    by rw [hzs5 _ (by simp)]; exact hop, by unfold readNatField? at had ⊢; rw [hzs5 _ (by simp)]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by
      rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]
      · exact hlt i hi'
      all_goals ds_sz_tac,
    fun i hi' => by
      rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]
      · exact hdt i hi'
      all_goals ds_sz_tac,
    fun i hi' => by
      rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]
      · exact hblt i hi'
      all_goals ds_sz_tac,
    fun i hi' => by
      rw [hrv _ (by omega) (by omega)]
      · exact hblc i hi'
      all_goals ds_sz_tac,
    fun i hi' => by
      rw [hrv _ (by omega) (by omega)]
      · exact hdep i hi'
      all_goals ds_sz_tac,
    ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, e1, r3, r4, l1, l2, r5, l3, l4⟩
    exact ⟨a1, a2, a3, a4, a5, (hn "gzindex" (by decide)).trans r1, (hn "method" (by decide)).trans r2, e1,
      (hi "last_flush" (by decide)).trans r3, (hi "level" (by decide)).trans r4, l1, l2,
      (hi "strategy" (by decide)).trans r5, l3, l4⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwh, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (hn "w_bits" (by decide)).trans r1, (hn "w_size" (by decide)).trans r2,
      (hn "w_mask" (by decide)).trans r3, (hn "window_size" (by decide)).trans r4,
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, by rw [Option.some.inj (r4.symm.trans hws1)]; exact hwh2,
      (hrf "prev" (by decide)).trans r6, hpb.congr_blocks hprv,
      fun blk hb => hpba blk (hprv ▸ hb), hpnp.congr_block hprv, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      exact ⟨ih, hb, hs, hm, hsh, hblk,
        (hn "ins_h" (by decide)).trans f1, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, g7,
        (hrf "head" (by decide)).trans f6, hhd ▸ hmb, k1, k2, k3, k4, k5,
        fun i hi' => by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrd i hi'⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e1 : p1 = bs := Option.some.inj (q1.symm.trans hbs1)
      have e13 : p13 = ins := Option.some.inj (q13.symm.trans hins1)
      have e4 : wz = winS := Option.some.inj (r4.symm.trans hws1)
      subst e5 e1 e13 e4
      have hm := hmatch p2 p4 p7 lvl _ _ p1 p5 p13 q2 q4 q7 hlvl r5' r3' q1 q5 q13
      have hlk : p7 = 0 := ((hidl p7 lvl _ p1 p5 q7 hlvl r3' q1 q5).1 hlvl0).1
      exact ⟨bs2, p2, p3, p4, ss2, p6, p7, p8, p9, p10, p11, p12, ins2, p14, hw2, wblk2,
        hbs2, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        hss2, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        hins2, (hi "slid" (by decide)).trans q14, hhw2,
        hinsle, by omega, hhwws, by omega, hbsA, hbsB, c7, fun h => by have := c8 h; omega, c9, c10, c11,
        fun hh => absurd (hm.2.1 hh.1).1 (by omega), hwb2, hbytes2 wblk2 hwb2⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, rest⟩
    exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt2, bb, bv, bu, pblk,
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      (hn "sym_next" (by decide)).trans r7, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      hmt2, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbf ▸ hmpb, rest⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hrv 2904 (by omega) (by omega) _ (by ds_sz_tac)).trans d1, (hrv 2920 (by omega) (by omega) _ (by ds_sz_tac)).trans d2,
      (hrv 2928 (by omega) (by omega) _ (by ds_sz_tac)).trans d3, (hrv 2944 (by omega) (by omega) _ (by ds_sz_tac)).trans d4,
      (hrv 2952 (by omega) (by omega) _ (by ds_sz_tac)).trans d5, (hrv 2968 (by omega) (by omega) _ (by ds_sz_tac)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hrv 2912 (by omega) (by omega) _ (by ds_sz_tac)).trans v1, (hrv 2936 (by omega) (by omega) _ (by ds_sz_tac)).trans v2,
      (hrv 2960 (by omega) (by omega) _ (by ds_sz_tac)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws' hs ss' ins' f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1
    have elv := Option.some.inj (hlvl.symm.trans f1)
    have emt := Option.some.inj (hmt2.symm.trans f2)
    have es := Option.some.inj (hss2.symm.trans f6)
    have ei := Option.some.inj (hins2.symm.trans f7)
    subst es ei
    exact ⟨fun ho => ((hch hs ws' f5 f4).1 (by omega)).1, fun ha => (hch hs ws' f5 f4).2 (by omega)⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hlt' i hi' | ds_sz_tac | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hdt' i hi' | ds_sz_tac | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hblt' i hi' | ds_sz_tac | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes])⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1; exact hgz hz st h1
  · intro ml ma lk lv sg lf bs' ss' ins' f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    have hm := hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 hbs1 hss1 hins1
    have elv := Option.some.inj (hlvl.symm.trans f4)
    have hlk : lk = 0 := ((hidl lk lv lf bs ss f3 f4 f6 hbs1 hss1).1 (by omega)).1
    exact ⟨hm.1, fun h => absurd (hm.2.1 h).1 (by omega), fun h => absurd h (by omega)⟩
  · refine ⟨?_, hhz⟩
    intro lv mt hs ws' ss' ins' f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1
    have elv := Option.some.inj (hlvl.symm.trans f1)
    have emt := Option.some.inj (hmt2.symm.trans f2)
    have es := Option.some.inj (hss2.symm.trans f5)
    have ei := Option.some.inj (hins2.symm.trans f6)
    subst es ei
    exact ⟨fun ho => ((hch hs ws' f3 f4).1 (by omega)).2, fun ha => (hch hs ws' f3 f4).2 (by omega)⟩
  · intro lk lv lf bs' ss' f1 f2 f3 f4 f5
    rw [hn "lookahead" (by decide)] at f1
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elf := Option.some.inj (hlf0.symm.trans f3)
    have ebs := Option.some.inj (f4.symm.trans hbs2)
    have hidle := hidl lk lv lf bs ss f1 f2 f3 hbs1 hss1
    exact ⟨fun h0 => ⟨(hidle.1 h0).1, by rw [ebs]; exact hbs20⟩, fun h2 => absurd h2 (by omega)⟩

end Zlib.Proof
