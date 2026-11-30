import Zlib.Proof.Deflate.Blocks.Slow.S2Q
import Zlib.Proof.Deflate.Blocks.BlockStart

/-!
# `strstart++; lookahead--` restores the full invariant (`Zlib.Proof.DeflateBlocksSlowS2U`)

After the lazy-literal arm's flush (`DeflateStateInvLazy`, `match_available = 1`), the two writes give
`DeflateStateInv`: the head clause becomes strict, the distance clause takes its frozen form (premise from the
`longest_match` distance), the chain clause is at `strstart + 1` (premise).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbS2_incEmit {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness} {ss look : Nat} {lvl : Int}
    (hinv : DeflateStateInvLazy tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + 1))
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1))
    (hlk : 1 ≤ look)
    (hdiff : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + 1 : Nat) : Int) - bks ≤ 2 ^ 30)
    (hc12 : ∀ ma ml ms ws, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws → ma = 1 ∧ 3 ≤ ml →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms).toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms).toNat ≤ ws - 262)
    (hvpc : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      ValidPrevChain tags m1 dw.headBid dw.prevBid hs ws (ss + 1))
    (hml : ∀ ml, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml → 3 ≤ ml →
      ml ≤ look)
    (hma1 : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  -- `block_start` in `m1` (for the lazy-match clause)
  obtain ⟨bs1, hbs1⟩ : ∃ bs1, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs1 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _⟩
    exact ⟨bsS, q1⟩
  rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hstrict, hidle⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hlt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hdt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hdep i hi',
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
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, hwh.congr_blocks hwin,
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
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, p2, p3, p4, p5 + 1, p6, p7 - 1, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        hss2, (hn "match_start" (by decide)).trans q6,
        hlk2, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, c7, fun _ => by omega, c9, c10, c11,
        fun h => hc12 p4 p2 p6 ws q4 q2 q6 r2 h, hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, rest⟩
    exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      (hn "sym_next" (by decide)).trans r7, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbf ▸ hmpb, rest⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hrv 2904 (by omega) (by omega) _).trans d1, (hrv 2920 (by omega) (by omega) _).trans d2,
      (hrv 2928 (by omega) (by omega) _).trans d3, (hrv 2944 (by omega) (by omega) _).trans d4,
      (hrv 2952 (by omega) (by omega) _).trans d5, (hrv 2968 (by omega) (by omega) _).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hrv 2912 (by omega) (by omega) _).trans v1, (hrv 2936 (by omega) (by omega) _).trans v2,
      (hrv 2960 (by omega) (by omega) _).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hss2] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj f6; subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    exact ⟨fun _ => (hvpc hs ws f5 f4).congr_blocks hhd hprv, fun ha => absurd ha.1 (by omega)⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hlt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hdt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hblt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes])⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1; exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide), hma1] at f2
    rw [hlk2] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7
    rw [hss2] at f8; rw [hn "insert" (by decide)] at f9
    have e2 := Option.some.inj f2; have e3 := Option.some.inj f3; have e8 := Option.some.inj f8
    subst e2 e3 e8
    have hm := hmatch ml 1 look lv sg lf bs ss ins f1 hma1 hlk1 f4 f5 f6 f7 hss1 f9
    obtain ⟨g1, g2, g3, g4, g5⟩ := hm.2.1 rfl
    exact ⟨fun h3 => ⟨rfl, by have := hml ml f1 h3; omega⟩, fun _ => ⟨g1, g2, g3, g4, by push_cast; omega⟩,
      fun h3 => hm.2.2 (by omega)⟩
  · refine ⟨?_, ?_⟩
    · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
      rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
      rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
      rw [hss2] at f5; rw [hn "insert" (by decide)] at f6
      have e5 := Option.some.inj f5; subst e5
      obtain ⟨hh1, _⟩ := hstrict.1 lv mt hs ws ss ins f1 f2 f3 f4 hss1 f6
      refine ⟨fun ho i hi' => ?_, fun ha => absurd ha.1 (by
        have elv := Option.some.inj (hlvl.symm.trans f1); omega)⟩
      obtain ⟨hv, hrv', hlt2⟩ := hh1 ho i hi'
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv', by omega⟩
    · intro lv mt hs ws ss' lk' f1 f2 f3 f4 f5 f6
      rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
      rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
      rw [hss2] at f5; rw [hlk2] at f6
      have e5 := Option.some.inj f5; have e6 := Option.some.inj f6; subst e5 e6
      obtain ⟨h1, h2⟩ := hstrict.2 lv mt hs ws ss look f1 f2 f3 f4 hss1 hlk1
      refine ⟨fun ho i hi' => ?_, fun ha i hi' => ?_⟩
      · obtain ⟨hv, hr, hc⟩ := h1 ho i hi'
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hr, by omega⟩
      · obtain ⟨hv, hr, hc⟩ := h2 ha i hi'
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hr, by omega⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

end Zlib.Proof
