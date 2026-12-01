import Zlib.Proof.Deflate.Blocks.Slow.S2E3
import Zlib.Proof.Deflate.Blocks.BlockStart
import Zlib.Proof.Deflate.Blocks.Flush

/-!
# `FLUSH_BLOCK_ONLY` steps over the relaxed invariant (`Zlib.Proof.DeflateBlocksSlowS2J`)

Copies of `flushBlock_trFlushBlockPre`, `deflateStateInv_setBlockStart` and `flushBlock_flushPendingPre2`
over `DeflateStateInvLazy` (the lazy-literal flush site), without the `match_available = 0` premise of the
block-start write (the relaxed base clause only needs `block_start ≤ strstart`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem dbS2_trFlushBlockPreL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {lvl : Int} {strstart : Nat} {bks : Int} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb : sb ∉ dw.ownedList)
    (hstatus : ∃ status, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status ∧
      113 ≤ status)
    (hlvl : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hdt : ∃ dt, readIntField? prog.tags m (.ptr sb soff) "z_stream_s" "data_type" = some dt)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart)
    (hbks : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (hlen : (storedLen.toNat : Int) = (strstart : Int) - bks)
    (hbuf : bufPtr = .null ∨ (0 ≤ bks ∧ bufPtr = .ptr dw.winBid (Int64.ofInt bks)))
    (hlast : last.toInt = 0 ∨ last.toInt = 1) :
    TrFlushBlockPreLazy prog gEnv m0 os0 m os
      [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] := by
  have core := hinv.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hssE : ssS = strstart := Option.some.inj (q5.symm.trans hss)
  have hbsE : bsS = bks := Option.some.inj (q1.symm.trans hbks)
  subst hssE hbsE
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wb] at hwb'; cases hwb'
  have hlim := wblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hnd := core.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  refine ⟨hlib, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, sb, soff, dw, lvl, 0, bv.toNat, pbs,
    rfl, hlast, rfl, rfl, hinv, htc, hstatus, hlvl, Or.inr hdt, hsb, hpo, hpend,
    readNatField?_of_readIntField?_nonneg r13 k7, r2, by omega, fun h => absurd hlvl0 (by omega),
    fun _ => rfl, ?_⟩
  rcases hbuf with rfl | ⟨hb0, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · right; right
    have hoff : (Int64.ofInt bsS).toInt = bsS := int64_ofInt_toInt (by omega) (by omega)
    refine ⟨⟨dw.winBid, Int64.ofInt bsS, wblk, rfl, wb, inBounds_iff.mpr ⟨by rw [hoff]; omega,
      by rw [hoff]; omega⟩, fun i hi => wbytes _ (by rw [hoff]; omega)⟩, ?_⟩
    intro b hb
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    rintro (h | h | h)
    · exact hnd.1.1 h.symm
    · exact hnd.2.1.2.2 h
    · exact hsb'.2.1 h.symm

theorem dbS2_setBlockStartL {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness} {ss : Nat} {lvl : Int}
    (hinv : DeflateStateInvLazy tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "block_start" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hbs2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int))
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInvLazy tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ≠ "block_start" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "block_start" →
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
  rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hstrict, _⟩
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
      subst e5
      exact ⟨(p5 : Int), p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        hbs2, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, by omega, by omega, c7, c8, c9, c10, c11, c12, hwin ▸ hmwb1, hbytes1⟩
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
    rw [hn "strstart" (by decide)] at f6; rw [hn "insert" (by decide)] at f7
    obtain ⟨c2, c3⟩ := hchain lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => (c3 ha).congr_blocks hhd hprv⟩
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
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hn "strstart" (by decide)] at f8; rw [hn "insert" (by decide)] at f9
    have hm := hmatch ml ma lk lv sg lf bs1 ss' ins f1 f2 f3 f4 f5 f6 hbs1 f8 f9
    rw [hbs2] at f7
    have ebs := Option.some.inj f7
    have ess := Option.some.inj (hss1.symm.trans f8)
    subst ebs ess
    exact ⟨hm.1, fun h => ⟨(hm.2.1 h).1, (hm.2.1 h).2.1, (hm.2.1 h).2.2.1, (hm.2.1 h).2.2.2.1, Int.le_refl _⟩, hm.2.2⟩
  · refine ⟨?_, DeflateHeadHorizon.of_fields (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hhd hstrict.2⟩
    intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5; rw [hn "insert" (by decide)] at f6
    obtain ⟨hh1, hh2⟩ := hstrict.1 lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
    obtain ⟨hv, hrv', hlt2⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv', hlt2⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

theorem dbS2_flushPendingPreL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {nO : Val} {aO : Nat} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb : sb ∉ dw.ownedList)
    (hacc : StreamAccumulatorsInit prog.tags m (.ptr sb soff))
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hout : aO = 0 ∨ (Writable m nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb)))
    (hpost : TrFlushBlockPostLazy prog gEnv m0 os0 m os
      [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void m1 os)
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (hinv2 : DeflateStateInvLazy prog.tags gEnv m2 (.ptr sb soff) dw)
    (hm2 : ∀ b, b ≠ dw.stBid → m2.blocks b = m1.blocks b)
    (hm2f : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld) :
    FlushPendingPreLazy prog gEnv m0 os0 m2 os [.ptr sb soff] := by
  rcases hpost with ⟨⟨⟨_, _, _, sP, bP, sL, lt, strmP, sb', soff', dw', hargs, hsp, hstrm, hinv0', _, hacc1,
    hsn1, _, hzs1, hpres1, hfp1, _, _⟩, _⟩, _⟩
  subst hsp hstrm
  have hst' : dw.stBid = dw'.stBid := by
    have e := (List.cons.inj hargs).1
    injection e with e1
  have hdw := (DeflateStateInvCoreLazy.witness_eq' hinv.1 hinv0'.1 hst').1
  subst hdw
  have e3 := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv0'.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hm2sb : m2.blocks sb = m1.blocks sb := hm2 sb hsb'.1
  have hzs : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
      "total_out", "adler", "msg"] : List String) →
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hm => (readField?_congr_block _ hm2sb).trans (hzs1 fld hm)
  refine ⟨hlib2, .ptr sb soff, sb, soff, dw, nO, aO, rfl, rfl, ?_, hinv2, ?_, hsb,
    (hzs "next_out" (by simp)).trans r_no,
    by unfold readNatField? at r_ao ⊢; rw [hzs "avail_out" (by simp)]; exact r_ao, ?_, ?_⟩
  · refine typedCell_of_meta_bl (fun blk hb => ?_) htc
    obtain ⟨blk', hb', h1, h2, h3, h4, h5⟩ := hpres1.1 blk hb
    exact ⟨blk', hm2sb.trans hb', h1, h2, h3, h4, h5⟩
  · obtain ⟨t, ht⟩ := (hacc1 hacc).2.1
    exact ⟨t, by rw [readNatField?_congr_block _ hm2sb]; exact ht⟩
  · rcases hout with h0 | ⟨hw, hd⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, (fun b hb hm => hd b hb (Or.inl hm)), ?_⟩
      · obtain ⟨ob, ooff, oblk, rfl, hob, hperm, hin⟩ := hw
        have hob_n := hd ob rfl
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
        have h1 : m1.blocks ob = m.blocks ob :=
          hfp1.1 ob (by simp [hob]) (by
            rintro (h | h | h)
            · exact hob_n.2 h
            · exact hob_n.1.1 h
            · exact hob_n.1.2.2.2.2 h)
        exact ⟨ob, ooff, oblk, rfl, ((hm2 ob hob_n.1.1).trans h1).trans hob, hperm, hin⟩
      · intro ob ooff hp
        exact Or.inl (fun he => hd ob (by rw [hp]; rfl) (Or.inr he))
  · intro _ _ _
    have := hm2f "sym_next" (by decide)
    unfold readNatField? at hsn1 ⊢
    rw [this]; exact hsn1

end Zlib.Proof
