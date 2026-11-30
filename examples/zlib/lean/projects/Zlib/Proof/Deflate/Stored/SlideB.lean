import Zlib.Proof.Deflate.Stored.Tail.Z

/-!
# `deflate_stored` window slide: hash-chain clause after the slide (`Zlib.Proof.DeflateStoredSlideB`)

The stored slide (`strstart -= w_size; zmemcpy(...); if (matches < 2) matches++; ... if (insert > strstart)
insert = strstart;`) leaves `head`/`prev` untouched. When `matches` goes from 0 to 1, the level-0 chain clause
changes from `ValidPrevChain` (bound `strstart`) and the strict head bound to `SlidOnceValid` at the new
`strstart - w_size` and the clamped `insert`: `ds_slidOnce_of_vpc`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_slidReach_prev {tags : TypeEnv} {m : Mem} {H P : BlockId} {hs w b : Nat} (hwb : w ≤ b) {p : Nat}
    (hp : SlidPrevReachable tags m H P hs w (b - w) p) :
    PrevReachable tags m H P hs w b (p + w) ∧ 0 < p := by
  induction hp with
  | @head i hv hi h1 h2 h3 hrv =>
    refine ⟨?_, by omega⟩
    have e : hv.toNat - w + w = hv.toNat := by omega
    rw [e]
    exact .head hi (by omega) (by omega) (by omega) hrv
  | @step q pv _ h1 h2 h3 hrv ih =>
    refine ⟨?_, by omega⟩
    have e : pv.toNat - w + w = pv.toNat := by omega
    rw [e]
    have hidx : (q + w) % w = q % w := Nat.add_mod_right q w
    exact .step ih.1 (by omega) (by omega) (by omega) (by rw [hidx]; exact hrv)

/-- `matches` 0 → 1 across the stored slide: `ValidPrevChain` and the strict head bound at `strstart = b`,
`insert = ins` give `SlidOnceValid` at `strstart = b - w`, `insert = ins' ≤ ins`. -/
theorem ds_slidOnce_of_vpc {tags : TypeEnv} {m : Mem} {H P : BlockId} {hs w b ins ins' : Nat}
    (hv : ValidPrevChain tags m H P hs w b)
    (hst : ∀ i < hs, ∃ hv : BitVec 16,
      Sem.readVal tags m H (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + ins < b))
    (hwb : w ≤ b) (hins : ins' ≤ ins) :
    SlidOnceValid tags m H P hs w (b - w) ins' := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hrv, hb⟩ := hst i hi
    exact ⟨x, hrv, by omega⟩
  · obtain ⟨hr, hpos⟩ := ds_slidReach_prev hwb hp
    obtain ⟨pv, hrv, hlt⟩ := hv.2 (p + w) hr
    rw [Nat.add_mod_right] at hrv
    refine ⟨pv, hrv, ?_⟩
    split <;> omega

/-- M11 at level 0 with `matches ≠ 0`: only the `matches = 1` (shifted) branch is live. -/
theorem ds_hz_of_matches {tags : TypeEnv} {m2 : Mem} {dw : DeflateWitness} {mt2 ss2 : Nat}
    (hlvl : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (hmt2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some mt2) (hmt12 : mt2 ≠ 0)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hhz : mt2 = 1 → ∀ hs ws lk, readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat ≤ ws ∨ hv.toNat - ws + 3 ≤ ss2 + lk)) :
    DeflateHeadHorizon tags m2 dw := by
  intro lv mt hs ws ss lk f1 f2 f3 f4 f5 f6
  have elv : lv = 0 := Option.some.inj (f1.symm.trans hlvl)
  have emt : mt = mt2 := Option.some.inj (f2.symm.trans hmt2)
  have es : ss = ss2 := Option.some.inj (f5.symm.trans hss2)
  rw [es]
  refine ⟨fun ho => ?_, fun ha => hhz (emt ▸ ha.2) hs ws lk f3 f4 f6⟩
  rcases ho with h | h
  · exact absurd elv h
  · exact absurd (emt ▸ h) hmt12

/-- `ds_inv_setA1` for the stored slide: `matches ≠ 0`, with `SlidOnceValid` supplied for `matches = 1`. -/
theorem ds_inv_setSl_core {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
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
    (hmt12 : mt2 ≠ 0)
    (hsov : mt2 = 1 → ∀ hs ws, readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      SlidOnceValid tags m2 dw.headBid dw.prevBid hs ws ss2 ins2)
    (hhz : mt2 = 1 → ∀ hs ws lk, readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat ≤ ws ∨ hv.toNat - ws + 3 ≤ ss2 + lk))
    (hbs2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs2)
    (hinsle : ins2 ≤ ss2) (hssws : ss2 ≤ winS) (_hbs20 : 0 ≤ bs2)
    (hhwws : hw2 ≤ winS) (hsshw : ss2 ≤ hw2) (hbsA : 0 ≤ (ss2 : Int) - bs2) (hbsB : (ss2 : Int) - bs2 ≤ 2 ^ 30)
    (hbytes2 : ∀ wblk, m2.blocks dw.winBid = some wblk → ∀ j < hw2, ∃ u : UInt8, wblk.bytes j = .byte u)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl = 0)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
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
  refine ⟨hnd, hst2, (hzs5 _ (by simp)).trans hs1, (hzs5 _ (by simp)).trans hs2, (hzs5 _ (by simp)).trans hs3,
    by rw [hzs5 _ (by simp)]; exact hop, by unfold readNatField? at had ⊢; rw [hzs5 _ (by simp)]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    (let ⟨w, r, lo, hi', hn⟩ := hwrap;
      ⟨w, (hi "wrap" (by decide)).trans r, lo, hi', fun h => (hi "status" (by decide)).trans (hn h)⟩),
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
    ?_, ?_⟩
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
    exact ⟨fun ho => absurd ho (by omega), fun ha => hsov (by omega) hs ws' f5 f4⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hlt' i hi' | ds_sz_tac | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hdt' i hi' | ds_sz_tac | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hblt' i hi' | ds_sz_tac | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes])⟩

set_option maxHeartbeats 3200000 in
/-- `ds_inv_setA1` for the stored slide: `matches ≠ 0`, with `SlidOnceValid` supplied for `matches = 1`. -/
theorem ds_inv_setSl {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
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
    (hmt12 : mt2 ≠ 0)
    (hsov : mt2 = 1 → ∀ hs ws, readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      SlidOnceValid tags m2 dw.headBid dw.prevBid hs ws ss2 ins2)
    (hhz : mt2 = 1 → ∀ hs ws lk, readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat ≤ ws ∨ hv.toNat - ws + 3 ≤ ss2 + lk))
    (hbs2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs2)
    (hinsle : ins2 ≤ ss2) (hssws : ss2 ≤ winS) (hbs20 : 0 ≤ bs2)
    (hhwws : hw2 ≤ winS) (hsshw : ss2 ≤ hw2) (hbsA : 0 ≤ (ss2 : Int) - bs2) (hbsB : (ss2 : Int) - bs2 ≤ 2 ^ 30)
    (hbytes2 : ∀ wblk, m2.blocks dw.winBid = some wblk → ∀ j < hw2, ∃ u : UInt8, wblk.bytes j = .byte u)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl = 0)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hcore' := ds_inv_setSl_core hinv hzs5 hwh2 hwb2 hprv hhd hpbf hst2 hrf hrv hss1 hins1 hbs1 hws1 hss2 hins2 hhw2 hmt2 hmt12 hsov hhz hbs2 hinsle hssws hbs20 hhwws hsshw hbsA hbsB hbytes2 hlvl hlvl0 hlf
  have hn : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  rcases hinv with ⟨_, ⟨hbi, hgz, hmatch⟩, _, hidl⟩
  refine ⟨hcore', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
  · refine ⟨?_, ?_⟩
    · intro lv mt hs ws' ss' ins' f1 f2 f3 f4 f5 f6
      rw [hi "level" (by decide)] at f1
      have elv := Option.some.inj (hlvl.symm.trans f1)
      have emt := Option.some.inj (hmt2.symm.trans f2)
      have es := Option.some.inj (hss2.symm.trans f5)
      have ei := Option.some.inj (hins2.symm.trans f6)
      subst es ei
      exact ⟨fun ho => absurd ho (by omega), fun ha => hsov (by omega) hs ws' f3 f4⟩
    · exact ds_hz_of_matches (by rw [hi "level" (by decide), hlvl, hlvl0]) hmt2 hmt12 hss2 hhz
  · intro lk lv lf bs' ss' f1 f2 f3 f4 f5
    rw [hn "lookahead" (by decide)] at f1
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elf := Option.some.inj (hlf0.symm.trans f3)
    have ebs := Option.some.inj (f4.symm.trans hbs2)
    have hidle := hidl lk lv lf bs ss f1 f2 f3 hbs1 hss1
    exact ⟨fun h0 => ⟨(hidle.1 h0).1, by rw [ebs]; exact hbs20⟩, fun h2 => absurd h2 (by omega)⟩

theorem ds_i64_zero_add (off : Nat) :
    Int64.ofInt ((0 : Int64).toInt + (off : Int)) = Int64.ofNat off := by
  rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 (off : Int)⟩ = Int64.ofUInt64 ⟨BitVec.ofNat 64 off⟩
  rw [BitVec.ofInt_natCast]

/-! ## Statement helpers for `if (matches < 2) matches++; have += w_size; if (insert > strstart) ...` -/

open Zlib.Proof.TreesBuild (BlkMut writeVal_int_blkMut) in
theorem ds_stField_postInc_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {oldV : BitVec IntKind.u32.bits} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 oldV))
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (oldV + BitVec.ofNat IntKind.u32.bits 1)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec .postInc (.arrow (.var "s") fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [dsSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [ds_i64_zero_add off, hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd' : Sem.readVal prog.tags m stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 oldV) := by
    simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hid : BitVec.ofInt IntKind.u32.bits (oldV.toNat : Int) = oldV := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits 1 := rfl
  rw [hid, h1]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (oldV + BitVec.ofNat IntKind.u32.bits 1) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

theorem ds_fl_state {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {fd : FieldDesc}
    (hf : internalStateSchema.field? fld = some fd) :
    fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld = some (fd.off, fd.ty) := by
  change fieldLayout? prog.tags internalStateSchema.ty fld = _
  rw [h.prog_tags_eq]
  have := internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at this; exact this

theorem ds_fl_state' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {fld : String} {fd : FieldDesc}
    (hf : internalStateSchema.field? fld = some fd) :
    fieldLayout? prog.tags (.structTy "internal_state") fld = some (fd.off, fd.ty) := by
  change fieldLayout? prog.tags internalStateSchema.ty fld = _
  rw [h.prog_tags_eq]
  have := internalStateLayoutOK.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at this; exact this

/-- A state field read is unchanged across a byte-range mutation of the state block disjoint from it. -/
theorem ds_rf_mm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {b : BlockId} {lo hi : Nat} {blk : Block}
    {fld : String} {fd : FieldDesc}
    (hf : internalStateSchema.field? fld = some fd) (hmut : MemMutRange m m' b lo hi)
    (hb : m.blocks b = some blk) (hsz : fd.off + sizeofTy prog.tags fd.ty ≤ blk.size)
    (hdisj : hi ≤ fd.off ∨ fd.off + sizeofTy prog.tags fd.ty ≤ lo) :
    readField? prog.tags m' (.ptr b 0) "internal_state" fld = readField? prog.tags m (.ptr b 0) "internal_state" fld := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  unfold readField?
  simp only [ds_fl_state' h hf, bind, Option.bind]
  have e : Int64.ofInt ((0 : Int64).toInt + (fd.off : Int)) = Int64.ofNat fd.off :=
    ds_i64_zero_add fd.off
  rw [e]
  have hto := int64_ofNat_toInt_dw (n := fd.off) (by omega)
  exact ds_readVal_memMut hmut hb (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; exact hsz)
    (by rw [hto, Int.toNat_natCast]; exact hdisj)

theorem ds_v_lt_lit (x : BitVec IntKind.u32.bits) :
    (vcIntBinOp .lt .u32 x .i32 (BitVec.ofInt IntKind.i32.bits 2)).2 =
      (.int .i32 (if x.toNat < 2 then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .lt (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 2))))
      then 1 else 0), CTy.int .i32) = _
  rw [ds_u32_cast_id, show valIntNum .u32 (BitVec.ofInt IntKind.u32.bits
    (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 2))) = 2 by decide]
  simp only [valIntNum, IntKind.signed, cmpOrd, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> split <;> first | rfl | (exfalso; omega)

/-- `x += e;` for an `unsigned` register `x` and a `u32` value of `e`. -/
theorem ds_addEq_u32_stmt {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {a b : BitVec IntKind.u32.bits} {t : CTy}
    {Kc : ContPost}
    (hx : r.lookup x = some (.int .u32 a, .int .u32))
    (he : DsEval prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } e (.int .u32 b) t)
    (ht : t.intKind? = some .u32)
    (hk : Kc.normal (SymState.mk (r.set x (.int .u32 (a + b)) (.int .u32)) stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .addEq (.var x) e)) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hx, vcDiscardAssignVarCont_some]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht'⟩ => ?_) he
  subst hs hmv hmh hv ht'
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only
  rw [hx, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨fun hc => Val.noConfusion hc, ?_⟩
  unfold vcBinary
  rw [show (CTy.int IntKind.u32).intKind? = some .u32 from rfl, ht]
  dsimp only
  refine ⟨ds_s_u32 .add a b (Or.inr rfl), ?_⟩
  rw [ds_v_add]
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  rw [ds_u32_cast_id] at *
  exact hk

end Zlib.Proof
