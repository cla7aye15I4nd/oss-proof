import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Fast.LitIns
import Zlib.Proof.Deflate.Blocks.HuffTailVC
import Zlib.Proof.Deflate.Blocks.HuffTailGlue
import Zlib.Proof.Deflate.Blocks.BlockStart
import Zlib.Proof.Deflate.Blocks.Rle.S

/-!
# `deflate_fast`: the tail under the M11 clause (`Zlib.Proof.DeflateBlocksFastTail`)

`s->insert = s->strstart < MIN_MATCH-1 ? s->strstart : MIN_MATCH-1;` keeps `DeflateStateInv` at the
`break` state (`lookahead = 0`) given `M11HeadClause` there (`hv + 3 ≤ strstart` gives
`hv + min(strstart, 2) < strstart`). The flushes are the huff/rle tail machinery. `m11_of_insert` shows
the clause survives the `insert` write.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- M11 at the `deflate_fast` `break` state (from the strengthened local invariant). -/
def FastBreakM11 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ s0 s2, HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2 →
    ∀ stBid, s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s2.mem (.ptr sb soff) dw →
      M11HeadClause prog.tags s2.mem dw

theorem m11_of_insert {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hm : M11HeadClause tags m1 dw)
    (hrf : ∀ fld, fld ≠ "insert" → readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid) : M11HeadClause tags m2 dw := by
  intro ss look hs h1 h2 h3 i hi
  unfold readNatField? at h1 h2 h3
  rw [hrf _ (by decide)] at h1 h2 h3
  obtain ⟨hv, hr, hc⟩ := hm ss look hs h1 h2 h3 i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hr, hc⟩

theorem deflateStateInv_setInsertMin {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness} {lvl : Int} {ss v : Nat}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "insert" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5900 → ∀ (ty : CTy), sizeofTy tags ty ≤ 8 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hins2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some v)
    (hvle : v ≤ ss)
    (hv3 : ∀ lk, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk → 3 ≤ lk → v = 0)
    (hhead : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + v < ss))
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ≠ "insert" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "insert" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  -- `insert` in `m1`
  obtain ⟨ins1, hins1⟩ : ∃ ins1, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some ins1 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, insS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q13, _⟩
    exact ⟨insS, q13⟩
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
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)] <;> first | exact hlt i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)] <;> first | exact hdt i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)] <;> first | exact hblt i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
    fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hblc i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
    fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hdep i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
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
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, v, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        hins2, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        (by have := Option.some.inj (q5.symm.trans hss1); omega), c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin ▸ hmwb1, hbytes1⟩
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
      (hrv 2904 (by omega) (by omega) _ (by simp [sizeofTy])).trans d1, (hrv 2920 (by omega) (by omega) _ (by simp [sizeofTy])).trans d2,
      (hrv 2928 (by omega) (by omega) _ (by simp [sizeofTy])).trans d3, (hrv 2944 (by omega) (by omega) _ (by simp [sizeofTy])).trans d4,
      (hrv 2952 (by omega) (by omega) _ (by simp [sizeofTy])).trans d5, (hrv 2968 (by omega) (by omega) _ (by simp [sizeofTy])).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hrv 2912 (by omega) (by omega) _ (by simp [sizeofTy, IntKind.bytes, IntKind.bits])).trans v1, (hrv 2936 (by omega) (by omega) _ (by simp [sizeofTy, IntKind.bytes, IntKind.bits])).trans v2,
      (hrv 2960 (by omega) (by omega) _ (by simp [sizeofTy, IntKind.bytes, IntKind.bits])).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hn "strstart" (by decide)] at f6
    obtain ⟨c2, _⟩ := hchain lv mt ws hs ss' ins1 f1 f2 f4 f5 f6 hins1
    have elv := Option.some.inj (hlvl.symm.trans f1)
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => absurd ha.1 (by omega)⟩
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
    rw [hi "block_start" (by decide)] at f7; rw [hn "strstart" (by decide)] at f8; rw [hins2] at f9
    have hm := hmatch ml ma lk lv sg lf bs ss' ins1 f1 f2 f3 f4 f5 f6 f7 f8 hins1
    have eins := Option.some.inj f9
    exact ⟨hm.1, hm.2.1, fun h3 => by rw [← eins]; exact hv3 lk f3 h3⟩
  · refine ⟨?_, DeflateHeadHorizon.of_fields (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hhd hstrict.2⟩
    intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5; rw [hins2] at f6
    have eins := Option.some.inj f6; subst eins
    have elv := Option.some.inj (hlvl.symm.trans f1)
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv', hlt2⟩ := hhead hs f3 i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv', by
      have := Option.some.inj (f5.symm.trans hss1); omega⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
    rw [hi "last_flush" (by decide)] at f3; rw [hi "block_start" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5
    exact hidle lk lv lf bs ss' f1 f2 f3 f4 f5


theorem insertMin_step_and_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {ss : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hlk0 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some 0)
    (hM11 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      M11HeadClause prog.tags m1 dw)
    (hbm : BlkMut m1 m2 stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4))
    (hrd : Sem.readVal prog.tags m2 stBid (Int64.ofNat 5932) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (min ss 2)))) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    DeflateFastPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] ∧
    (∀ fld, fld ≠ "insert" → readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld) ∧
    (∀ b, b ≠ stBid → m2.blocks b = m1.blocks b) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrm
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨s0, hs0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hrf : ∀ fld, fld ≠ "insert" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm.readField?_unchanged hok hcs hs0 (insert_field_untouched hf)
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5900 → ∀ (ty : CTy), sizeofTy prog.tags ty ≤ 8 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off h1 h2 ty hsz => hbm.readVal_nat_unchanged hs0 (by omega) (fun j hj hP => by omega)
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbm.blkRel s0 hs0
  have hst2 : HeapRwBlock m2 dw.stBid 5968 8 :=
    ⟨s2, hs2, hmeta2.2.2.2.1.trans hk0, hmeta2.2.2.1.trans hrw0, by rw [hmeta2.1]; exact hsz0,
      by rw [hmeta2.2.1]; exact hal0⟩
  have hins2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some (min ss 2) :=
    readNatField?_of_readVal_u32_bl (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) hok rfl rfl hrd
      (by omega)
  have hM := hM11 sb soff dw rfl hinv
  have hunch : ∀ b, b ≠ dw.stBid → m2.blocks b = m1.blocks b := fun b hb => hbm.otherEq b hb
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb hsb'.1
  have hinvM2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw :=
    deflateStateInv_setInsertMin hinv hsb2 (hunch _ (fun e => hnd.1.1 e.symm)) (hunch _ (fun e => hnd.1.2.1 e.symm))
      (hunch _ (fun e => hnd.1.2.2.1 e.symm)) (hunch _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf hrv hss1 hins2
      (by omega) (fun lk hlk h3 => by rw [hlk0] at hlk; cases hlk; omega)
      (fun hs hhs i hi => by
        obtain ⟨hv, hr, hc⟩ := hM ss 0 hs hss1 hlk0 hhs i hi
        exact ⟨hv, hr, by omega⟩) hlvl hlvl0
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := hbm.libGlobalsOk hs0 hk0 hlib
  have heff' : LocalEffect m1 m2 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
    hbm.to_localEffect hs0
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ≠ "insert" →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "insert" →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hS : ∀ b, b = dw.stBid → (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b h; subst h; simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff' (allowed := fun b => b = dw.stBid)
    (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id)
  have hfpS' : FramePreserved m1 m2 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfpS.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfpS.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  refine ⟨⟨hlib2, flush, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO, rfl, hinv, hinvM2,
    fun h => h.congr_block hsb2, hzs "msg", r_ni, r_ai, r_no, r_ao,
    (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no, (hzsN _).trans r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), Or.inr ⟨?_, rfl⟩, fun fld hm => hrf fld ?_,
    PreservesOutsideRange.of_blocks_eq hsb2, ?_, localEffect_tighten_gen heff' hfpS'⟩, ?_, hrf, hunch⟩
  · unfold deflateEmitTuple
    simp only [hn "lookahead" (by decide), hn "match_available" (by decide), hi "level" (by decide),
      hn "strstart" (by decide), hi "block_start" (by decide), hn "sym_next" (by decide),
      hi "status" (by decide), hi "wrap" (by decide), hn "pending" (by decide), hi "last_flush" (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨heff'.1, fun b blk hb hk => ?_⟩
    have hnst : b ≠ dw.stBid := by
      rintro rfl; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have := hunch b hnst
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  -- `DeflateFastPre2` at `m2`
  have hwr2 : aO = 0 ∨ Writable m2 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob hob_n.1.1
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0,
      (hi "match_available" (by decide)).trans hma⟩
    · obtain ⟨st, h1, h2⟩ := hstatus
      exact ⟨st, (hi "status" (by decide)).trans h1, h2⟩
    · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hzsN _).trans ht⟩
    · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hzsN _).trans ht⟩
    · rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
      · exact Or.inl ⟨l, (hi "level" (by decide)).trans hl, hl0⟩
      · exact Or.inr ⟨dt, (hzsI _).trans hdt⟩
    · rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩, hdI, hne⟩
      · exact Or.inl h0
      · subst hpi
        have hib_n := hdI ib rfl
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib hib_n.1.1
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  refine ⟨hFP, dw.stBid, flush, rfl, ?_⟩
  obtain ⟨⟨lf, hlf, hlf2⟩, hx2, hx3, hx4, hx5⟩ := hx
  refine ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
    fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv (by rw [hi "bi_valid" (by decide)] at hb; exact hb),
    dbA2_LoopX.of_fields (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hx5⟩
  · rw [hn "sym_next" (by decide)] at h1; rw [hn "sym_end" (by decide)] at h2
    exact hx2 sn' se' h1 h2
  · rw [hn "strstart" (by decide)] at h1; rw [hi "block_start" (by decide)] at h2
    rw [hn "sym_next" (by decide)] at h3; rw [hn "sym_end" (by decide)] at h4
    obtain ⟨ma, hm, hm0, hm1, hI⟩ := hx3 ss' bs sn' se' h1 h2 h3 h4
    exact ⟨ma, (hi "match_available" (by decide)).trans hm, hm0, hm1, hI⟩


theorem fastTail0_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastTail0S prog gEnv m0 os0 insInv insMeas =
      .expr (.assign .eq ((CExpr.var "s").arrow "insert")
        (.cond (.binary .lt ((CExpr.var "s").arrow "strstart") (.binary .sub (.lit 3) (.lit 1)))
          ((CExpr.var "s").arrow "strstart") (.binary .sub (.lit 3) (.lit 1)))) := rfl

theorem huffTailRest_shapeF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffTailRest prog gEnv m0 os0 =
      [.ifStmt (.binary .eq (.var "flush") (.lit 4))
         (.block [flushBlockAnn 1, .returnStmt (some (.var "finish_done"))]) none,
       .ifStmt ((CExpr.var "s").arrow "sym_next") (flushBlockAnn 0) none,
       .returnStmt (some (.var "block_done"))] := rfl

theorem vc_insertMin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {stBid : BlockId} {sblk : Block} {ss : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (hss32 : ss < 2 ^ 32)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (min ss 2))) →
      K { regs := r, stack := stk, mem := m', os := os } [] [(stBid, Int64.ofNat 5932, 4)]) :
    vcExprDiscard prog zlibPointerConfig contracts gEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.assign .eq ((CExpr.var "s").arrow "insert")
        (.cond (.binary .lt ((CExpr.var "s").arrow "strstart") (.binary .sub (.lit 3) (.lit 1)))
          ((CExpr.var "s").arrow "strstart") (.binary .sub (.lit 3) (.lit 1)))) K := by
  have hok := internalStateLayoutOK_of_init h
  have hfl := fl_state_bl h (fld := "insert") (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) rfl
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cond_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i32.usualArith IntKind.i32 = .i32 from rfl, show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  have e2 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32
      (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)) -
        BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1))))) = 2 := by decide
  have e1 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ss))) =
      (ss : Int) := by
    rw [fi_val32 hss32]
    show ((BitVec.ofInt 32 (ss : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32]
  rw [e1, e2]
  refine ⟨fun _ => by decide, trivial, ?_⟩
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have hlt : ss < 2 := by unfold Sem.cmpOrd at hc; simp at hc; omega
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) r_ss ?_
    have hw : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ss)) =
        BitVec.ofNat 32 (min ss 2) := by
      rw [fi_val32 hss32, Nat.min_eq_left (by omega)]; exact BitVec.ofInt_natCast _ _
    have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
      rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
    unfold vcAssignPlaceFinish
    rw [hsz4]
    refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, ?_⟩
    rw [hw]
    obtain ⟨m', hwr, hbm, hrd1⟩ :=
      writeVal_int_blkMut (tags := prog.tags) (off := 5932) (ty := .typedef "uInt" (.int .u32))
        (k := .u32) (BitVec.ofNat 32 (min ss 2)) rfl rfl hsb hsrw
        (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
        (by show (5932 : Nat) % 4 = 0; rfl)
        (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
    change Sem.writeVal m stBid (Int64.ofNat 5932) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1
  · have hge : 2 ≤ ss := by unfold Sem.cmpOrd at hc; simp at hc; omega
    rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
    rw [show IntKind.i32.usualArith IntKind.i32 = .i32 from rfl]
    refine ⟨fun _ => by decide, ?_⟩
    have hw : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32
        (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)) -
          BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) =
        BitVec.ofNat 32 (min ss 2) := by
      rw [Nat.min_eq_right hge]; rfl
    have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
      rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
    unfold vcAssignPlaceFinish
    rw [hsz4]
    refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, ?_⟩
    rw [hw]
    obtain ⟨m', hwr, hbm, hrd1⟩ :=
      writeVal_int_blkMut (tags := prog.tags) (off := 5932) (ty := .typedef "uInt" (.int .u32))
        (k := .u32) (BitVec.ofNat 32 (min ss 2)) rfl rfl hsb hsrw
        (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
        (by show (5932 : Nat) % 4 = 0; rfl)
        (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
    change Sem.writeVal m stBid (Int64.ofNat 5932) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

/-- Narrowed semantic obligation of the tail: after `insert = 0`, the `FLUSH_BLOCK` obligations for
both sites (for any continuation accepting the corresponding block post), and the `block_done` post
when `sym_next == 0`. -/
def FastTailGlueS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffBreakStateS fastScratch prog gEnv m0 os0 s0 { regs := r, stack := [], mem := m, os := os } →
    ∃ sblk ss, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧ ss < 2 ^ 32 ∧
    ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (min ss 2))) →
      (valIntNum .i32 flush = 4 → ∀ K' : ContPost,
        (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
        (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          rv m3 os3 → K'.onReturn rv m3 os3) →
        FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 1) ∧
      (valIntNum .i32 flush ≠ 4 → ∃ sn, readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧
        (sn ≠ 0 → ∀ K' : ContPost,
          (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            (.int .u32 1) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
          (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            rv m3 os3 → K'.onReturn rv m3 os3) →
          FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 0) ∧
        (sn = 0 → dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 1) m' os))

theorem fastTailVC_of_glueS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hG : FastTailGlueS prog gEnv m0 os0) :
    FastTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, ssq, hsb, hrw, hsz, hal, hssq, hss32, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  have hok0 := internalStateLayoutOK_of_init h
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok0 rfl (by deflate_schema_field_tac) rfl hssq
  rw [show fastTailS prog gEnv m0 os0 insInv insMeas =
      fastTail0S prog gEnv m0 os0 insInv insMeas :: huffTailRest prog gEnv m0 os0 from rfl,
    huffTailRest_shapeF, vcStmtListGen_cons_mk, fastTail0_shape, vcStmtGen_expr_mk]
  refine vc_insertMin h hs_r r_ss hss32 hsb hrw hsz hal (fun m' hbm hrd => ?_)
  obtain ⟨hfin, hnfin⟩ := hk m' hbm hrd
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [i32_rt_bl]
  by_cases hf4 : valIntNum .i32 flush = 4
  · rw [cmpOrd_eq_true (by rw [hf4]; decide)]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine flushBlock_vc h (hfin hf4 _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hn_fd rfl (by decide)
      enumConst_finish_done ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact hR _ _ _ hp
  · rw [cmpOrd_eq_false (by rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4) = 4 from by decide]; exact hf4)]
    refine vcBranch_zero_fb ?_
    obtain ⟨sn, hsn, hsn1, hsn0⟩ := hnfin hf4
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hsn
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hsn_rf ?_
    by_cases hz : sn = 0
    · subst hz
      unfold vcBranch vcTruthy
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hn_bd rfl (by decide)
        enumConst_block_done ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact hR _ _ _ (hsn0 rfl)
    · unfold vcBranch vcTruthy
      refine ⟨fun _ => ?_, fun hc => False.elim (hc ?_)⟩
      · refine flushBlock_vc h (hsn1 hz _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
        try dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hn_bd rfl (by decide)
          enumConst_block_done ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR _ _ _ hp
      · intro hc0
        apply hz
        have := congrArg BitVec.toNat hc0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn32] at this
        omega


/-- Narrowed obligation for the `flush == Z_FINISH` tail site (`FLUSH_BLOCK(s, 1)`; `sym_next` may be 0
here, so the flush is not a `DeflateBlockStep`). -/
def FastFinishOblS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    (∀ x, x ∉ fastScratch → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem fastTailGlue_of_finishS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hM : FastBreakM11 prog gEnv m0 os0)
    (hF : FastFinishOblS prog gEnv m0 os0) :
    FastTailGlueS prog gEnv m0 os0 := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  intro s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  have hM' := hM s0 _ hbrk stBid hl1
  obtain ⟨hos, _, hregs, stBid', flush', sb, soff, hl1', hl2', hpre2, hcomp, hlk0, hstrm0, hai0, hfl0, -⟩ := hbrk
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpre2 hcomp hlk0 hstrm0 hai0
  subst hos
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _, _, _, _, _, _,
    hsbq, _⟩, _⟩, _⟩ := hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have es0 := hstrm0.symm.trans hinvq.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es0
  obtain ⟨rfl, rfl⟩ := es0
  have hsbne : sb ≠ dwq.stBid := by
    intro e; subst e; exact hsbq (by simp [DeflateWitness.ownedList])
  obtain ⟨sblk, hsb, hk0, hrw, hsz, _⟩ := hinvq.1.2.1
  have hba : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb (DeflateStateInvCore.to_structAt_empty h hinvq.1).toTypedCell
  rcases hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q5, _⟩
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema (internalStateLayoutOK_of_init h) rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  refine ⟨sblk, ssS, hsb, hrw, hsz, hba, q5, hss32, fun m' hbm hrd => ?_⟩
  obtain ⟨hstep1, hpre2', hrf', hun'⟩ := insertMin_step_and_pre2 h hpre2 q5 hlk0 hM' hbm hrd
  have hcomp' := blockPostComposes_step hcomp hpre2 hstep1
  have hlk' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
    unfold readNatField? at hlk0 ⊢; rw [hrf' _ (by decide)]; exact hlk0
  have hai' : ∀ sb' soff', readField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags m' (.ptr sb' soff') "z_stream_s" "avail_in" = some 0 := by
    intro sb' soff' h'
    have e := ((hrf' "strm" (by decide)).symm.trans h').symm.trans hstrm0
    simp only [Option.some.injEq, Val.ptr.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [readNatField?_congr_block _ (hun' sb' hsbne)]; exact hai0
  have hfl0' : flush.toInt ≠ 0 := hfl0
  refine ⟨fun hf4 K' hKn hKr => hF s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2' hcomp' hlk' hai' hf4 K'
    hKn hKr, fun hf4 => ?_⟩
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsn' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "sym_next" = some snS := by
    unfold readNatField? at rsn ⊢; rw [hrf' _ (by decide)]; exact rsn
  refine ⟨snS, hsn', fun hsn0 K' hKn hKr => ?_, fun hz => ?_⟩
  · have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
    have hpre2'' := hpre2'
    obtain ⟨_, stB, fl, hargsX, hx⟩ := hpre2''
    have eB : stB = dwq.stBid := by
      have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
    subst eB
    refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hpre2'.1 hsn' (by omega) ⟨hx.1, hx.2.2.2.2⟩
      (fun m3 hstep hpre3 hlk hsn3 => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
      (fun _ _ _ hl => absurd hl (by decide))
    · exact hKn m3 s0.os (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre3) hpre3.1 hsn3.1 (hlk.trans hlk') (step_availIn_zero hstep hai') hfl0' hf4)))
    · exact hKr _ _ _ (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)))))
  · subst hz
    exact hcomp' _ _ _ (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre2') hpre2'.1 hsn' hlk' hai' hfl0' hf4)


/-- Remaining narrowed obligation: the `flush == Z_FINISH` site when nothing is buffered
(`sym_next = 0`), where `FLUSH_BLOCK(s, 1)` is not a `DeflateBlockStep`. -/
def FastFinishEmptyOblS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    (∀ x, x ∉ fastScratch → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem fastFinishObl_of_emptyS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hE : FastFinishEmptyOblS prog gEnv m0 os0) :
    FastFinishOblS prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hz : snS = 0
  · subst hz
    exact hE s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai rsn hf4 K' hKn hKr
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn (by omega) ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hlkE hsl => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zero hstep hai) hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hlkE.trans hlk))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zero hstep hai) hf4')))


theorem fastFinishEmptyObl_holdsS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    FastFinishEmptyOblS prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hsn0 hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine flushBlockObl_of_fastPreW h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hlkE hsl => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zeroW hstep hai) hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inl rfl)
      (blockPost_refl_of_stepW (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hlkE.trans hlk))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zeroW hstep hai) hf4')))




theorem fastTailVC_of_M11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hM : FastBreakM11 prog gEnv m0 os0) :
    FastTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas :=
  fastTailVC_of_glueS h userExt ffw ftfb ffp flm
    (fastTailGlue_of_finishS h hM (fastFinishObl_of_emptyS h (fastFinishEmptyObl_holdsS h)))

/-- `deflate_fast` with the finished callees; remaining: the non-`NIL` chain-head emission and M11 at
the `break` state. -/
noncomputable def deflateFastSpec_closedAll8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hNZ : FastAfterInsNZVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hM : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedAll6 h userExt insInv insMeas hNZ (fastTailVC_of_M11 h userExt _ _ _ _ hM)

end Zlib.Proof
