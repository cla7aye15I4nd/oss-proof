import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Slow.Top
import Zlib.Proof.Deflate.Blocks.EmitK
import Zlib.Proof.Deflate.Blocks.HuffTallyVC
import Zlib.Proof.Deflate.Reset.Basic
import Zlib.Proof.Deflate.Blocks.Fast.Lit

/-!
# `deflate_slow` tail: the pending lazy literal (`Zlib.Proof.DeflateBlocksSlowPending`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000


theorem emit_step_and_pre2MA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {look ss k sn se : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (heff : ∀ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), dw.stBid = stBid →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False))
    (hinv2 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_end" = some se)
    (hk2 : k ≤ look) (hk3 : k ≤ 257)
    (hma1 : readIntField? prog.tags m1 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (hma2 : readIntField? prog.tags m2 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hA2pl : ∀ pl, readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "prev_length" = some pl → pl < 3) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] ∧
    (sn + 6 ≤ se → DeflateFastPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush]) := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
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
  have hinvM2 := hinv2 sb soff dw rfl hinv
  have heff' := heff sb soff dw rfl hinv
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hunch : ∀ b, (m1.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid →
      m2.blocks b = m1.blocks b := fun b hs h1 h2 =>
    heff'.2.2.1 b hs (touchesBlock_nil _) (by rintro (e | e) <;> contradiction) id
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb (by simp [hsblk]) hsb'.1 hsb'.2.2.2.2
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have hS : ∀ b, (b = dw.stBid ∨ b = dw.pbufBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff' (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid)
    (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id)
  have hfpS' : FramePreserved m1 m2 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfpS.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfpS.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  refine ⟨⟨hlib2, flush, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO, rfl, hinv, hinvM2,
    fun h => h.congr_block hsb2, hzs "msg", r_ni, r_ai, r_no, r_ao,
    (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no, (hzsN _).trans r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), Or.inl (Or.inl ?_), fun fld hm => hrf fld ?_,
    PreservesOutsideRange.of_blocks_eq hsb2, ?_, localEffect_tighten_gen heff' hfpS'⟩, ?_⟩
  · unfold deflateEmitTuple
    simp only [readNatField?_of_readIntField?_nonneg hma1 (by decide),
      readNatField?_of_readIntField?_nonneg hma2 (by decide), hi "level" (by decide),
      hlk1, hlk2, hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨heff'.1, fun b blk hb hk => ?_⟩
    have hnst : b ≠ dw.stBid := by
      rintro rfl; obtain ⟨s0, hs0, hk0, _⟩ := hinv.1.2.1; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnpb : b ≠ dw.pbufBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have := hunch b (by simp [hb]) hnst hnpb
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
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob (by simp [hob]) hob_n.1.1 hob_n.1.2.2.2.2
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0,
      hma2⟩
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
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib (by simp [hib]) hib_n.1.1 hib_n.1.2.2.2.2
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  refine ⟨hFP, fun hnoflush => ⟨hFP, dw.stBid, flush, rfl, ?_⟩⟩
  · obtain ⟨⟨lf, hlf, hlf2⟩, _, hx3, hx4, hx5⟩ := hx
    refine ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
      fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hi "bi_valid" (by decide)).symm.trans hb),
      dbA2_loopX_emitMA hx5 (fun fld hm => hrf fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide)) hsn1 hsn2 hss1 hss2 hma1 hma2 hA2pl
        (by obtain ⟨st, h1, h2⟩ := hstatus; exact ⟨st, h1, h2⟩)⟩
    · rw [hsn2] at h1; rw [hn "sym_end" (by decide)] at h2
      have := Option.some.inj h1; have := Option.some.inj (hse.symm.trans h2); omega
    · rw [hss2] at h1; rw [hi "block_start" (by decide)] at h2; rw [hsn2] at h3
      rw [hn "sym_end" (by decide)] at h4
      have e1 := Option.some.inj h1; have e3 := Option.some.inj h3
      have e4 := Option.some.inj (hse.symm.trans h4)
      subst e1 e3 e4
      obtain ⟨ma, hm, _, _, this⟩ := hx3 ss bs sn se hss1 h2 hsn1 hse
      obtain rfl := Option.some.inj (hm.symm.trans hma1)
      refine ⟨0, hma2, by decide, by decide, ?_⟩
      push_cast
      omega


/-- `s->match_available = 0` (with `match_length ≤ 2`) preserves `DeflateStateInv`. -/
theorem deflateStateInv_setMa0 {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "match_available" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hma2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hmlS : ∀ ml, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml → ml ≤ 2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ≠ "match_available" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "match_available" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  obtain ⟨ml1, hml1⟩ : ∃ ml1, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, mlS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q2, _⟩
    exact ⟨mlS, q2⟩
  obtain ⟨ma1, hma1⟩ : ∃ ma1, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma1 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q4, _⟩
    exact ⟨maS, q4⟩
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
      exact ⟨p1, p2, p3, 0, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, hma2,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, c5, c6, Or.inl rfl, fun h => absurd h (by decide), c9, c10, c11,
        fun h => absurd h.1 (by decide), hwin ▸ hmwb1, hbytes1⟩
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
      fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hlt' i hi',
      fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hdt' i hi',
      fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hblt' i hi'⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1; exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hma2] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "strstart" (by decide)] at f8; rw [hn "insert" (by decide)] at f9
    have hm := hmatch ml ma1 lk lv sg lf bs ss' ins f1 hma1 f3 f4 f5 f6 f7 f8 f9
    have ema : ma = 0 := (Option.some.inj f2).symm
    have hml := hmlS ml f1
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), hm.2.2⟩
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
    rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
    rw [hi "last_flush" (by decide)] at f3; rw [hi "block_start" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5
    exact hidle lk lv lf bs ss' f1 f2 f3 f4 f5



theorem deflateStateRestExtra_tally0 {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss ml1 : Nat} {lvl : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateRestExtra tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, hstrict, _⟩
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2
    exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1
    exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hml2] at f1; rw [hlk2] at f3; rw [hss2] at f8
    rw [hi "match_available" (by decide)] at f2; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "insert" (by decide)] at f9
    have e1 := Option.some.inj f1; have e3 := Option.some.inj f3; have e8 := Option.some.inj f8
    subst e1 e3 e8
    exact hmatch ml1 ma look lv sg lf bs ss ins hml1 f2 hlk1 f4 f5 f6 f7 hss1 f9
  · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hss2] at f5
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "insert" (by decide)] at f6
    have e5 := Option.some.inj f5; subst e5
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    obtain ⟨hh1, _⟩ := hstrict.1 lvl mt hs ws ss ins f1 f2 f3 f4 hss1 f6
    refine ⟨fun ho i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩
  · exact dbA2_hz_shift hstrict.2 (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> decide)) hhd hss1 hlk1 hss2 hlk2 (by omega)
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩



def slowCcInit : CExpr :=
  .paren (((CExpr.var "s").arrow "window").index (.binary .sub ((CExpr.var "s").arrow "strstart") (.lit 1)))

def slowCcDecl : VarDecl := { name := "cc", ty := .typedef "uch" (.int .u8), init? := some (.expr slowCcInit) }

def slowTallyBlock : AnnStmt :=
  .block [.decl slowCcDecl,
    .expr (.assign .eq (((CExpr.var "s").arrow "sym_buf").index (.incDec .postInc ((CExpr.var "s").arrow "sym_next")))
      (.lit 0)),
    .expr (.assign .eq (((CExpr.var "s").arrow "sym_buf").index (.incDec .postInc ((CExpr.var "s").arrow "sym_next")))
      (.lit 0)),
    .expr (.assign .eq (((CExpr.var "s").arrow "sym_buf").index (.incDec .postInc ((CExpr.var "s").arrow "sym_next")))
      (.var "cc")),
    .expr (.incDec .postInc (((((CExpr.var "s").arrow "dyn_ltree").index (.var "cc")).member "fc").member "freq")),
    .expr (.assign .eq (.var "bflush")
      (.paren (.binary .eq ((CExpr.var "s").arrow "sym_next") ((CExpr.var "s").arrow "sym_end"))))]

theorem slowTail0T_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowTail0T prog gEnv m0 os0 insInv insMeas =
      .block [slowTallyBlock, .expr (.assign .eq ((CExpr.var "s").arrow "match_available") (.lit 0))] := rfl

theorem slow_tally_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {sn se ss look : Nat}
    (hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy))
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hsn : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hse : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hroom : sn + 3 ≤ se)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hss1 : 1 ≤ ss)
    (hres : ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : Machine.Block),
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
      m.blocks dw.pbufBid = some pblk0 →
      TwoBlkMut m m4 dw.stBid dw.pbufBid
        (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
      (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
        pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
        pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv huffRetTy
        { normal := fun s' => K.normal (s'.exitBlock r.length 0),
          onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
          onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
        { regs := ("cc", .int .u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r, stack := [], mem := m4, os := os }
        [.expr (.assign .eq (.var "bflush")
          (.paren (.binary .eq (.arrow (.var "s") "sym_next") (.arrow (.var "s") "sym_end"))))]) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } slowTallyBlock := by
  have hok := internalStateLayoutOK_of_init h
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  -- window read
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, _, _, _, _, _, _, r_win, hwinrw,
    _, _, _, _, _,
    _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk, _, _, _, _, q5, _, q7, _, _, _, _, _, _, _, q15,
    _, e2, e3, e4, _, _, _, _, _, _, _, _, hwb, hwbytes⟩
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e5 e7
  obtain ⟨hss32, hss_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  unfold slowTallyBlock
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  unfold slowCcDecl slowCcInit
  rw [vcDeclList_reg_expr_mk, vcExprR_paren_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_win ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwinrw
  rw [hwb] at hwb'; cases hwb'
  obtain ⟨u, hu⟩ := hwbytes (ssS - 1) (by omega)
  have hS1 : (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits ssS)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1))).toNat = ssS - 1 := by
    rw [show valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 from by decide]
    show (BitVec.ofInt 32 ((BitVec.ofNat 32 ssS).toNat : Int) - BitVec.ofInt 32 1).toNat = ssS - 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32, BitVec.ofInt_natCast, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (BitVec.ofInt 32 1).toNat = 1 from rfl, Nat.mod_eq_of_lt hss32]
    omega
  have hss_tn : (BitVec.ofNat IntKind.u32.bits ssS).toNat = ssS := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hss32
  simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, hS1]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ssS - 1) (by omega) hu
  rw [show (((0 : Nat) : Int) + ((ssS - 1 : Nat) : Int)).toNat = ssS - 1 by omega, hrv]
  dsimp only
  have hsz1 : max 1 (sizeofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int, ptrDiffLimit_val]; decide
  have hal1 : 0 < max 1 (alignofTy prog.tags (CTy.typedef "uch" (CTy.int IntKind.u8))) := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide
  refine vcCast_int_pure (k2 := .u8) rfl ⟨hsz1, hal1, rfl, ⟨_, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  generalize hccv : BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u8 v) = ccv
  -- facts for the three `sym_buf` pushes (as in `_tr_tally`)
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, matches0, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn0_m, hse0_m, _, _, hma0_m, _, _, _,
     hlb_lo, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, hprw0, hpsz0, _, _, _⟩
  rw [hsn, Option.some.injEq] at hsn0_m; subst sn0; rw [hse, Option.some.injEq] at hse0_m; subst se0
  have hsymBuf_rd0 : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf hsymBuf_f
  obtain ⟨_, hsn_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl hsn
  have hsn_rd0 : Sem.readVal prog.tags m dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd0_t
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_symBuf_push_byte_bl (u := 0) (k := .i32) (w := BitVec.ofInt 32 0) (by rfl) h.prog_tags_eq hne hs_r'
    hsb0 hrw0 hsz0 hba0 hp0 hprw0 (by omega) (by omega) (by omega) hsymBuf_rd0 hsn_rd0
    (fun _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m1 pblk1 htbm01 hsn_rd1 hp1 hb0_1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨sblk1, hsb1, hms1, _⟩ := htbm01.blk1Rel sblk0 hsb0
  obtain ⟨_, hp1_r, hmp1, _⟩ := htbm01.blk2Rel pblk0 hp0; rw [hp1, Option.some.injEq] at hp1_r; subst hp1_r
  have hsymBuf_rd1 : Sem.readVal prog.tags m1 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm01.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  refine vcD_symBuf_push_byte_bl (u := 0) (k := .i32) (w := BitVec.ofInt 32 0) (by rfl) h.prog_tags_eq hne hs_r'
    hsb1 (hms1.2.2.1.trans hrw0) (hms1.1.symm ▸ hsz0) (hms1.2.2.2.2.symm ▸ hba0)
    hp1 (hmp1.2.2.1.trans hprw0) (by rw [hmp1.1]; omega) (by omega) (by omega) hsymBuf_rd1 hsn_rd1
    (fun _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun m2 pblk2 htbm12 hsn_rd2 hp2 hb1_2 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm02 := htbm01.trans htbm12
  obtain ⟨sblk2, hsb2, hms2, _⟩ := htbm02.blk1Rel sblk0 hsb0
  obtain ⟨_, hp2_r, hmp2, _⟩ := htbm02.blk2Rel pblk0 hp0; rw [hp2, Option.some.injEq] at hp2_r; subst hp2_r
  have hsymBuf_rd2 : Sem.readVal prog.tags m2 dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    rw [htbm02.readVal1_unchanged hsb0 (fun j hj => by
      rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 from rfl]; omega)]; exact hsymBuf_rd0
  have hcc_l : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "cc" =
      some (.int .u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) := by
    simp only [RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte]
  refine vcD_symBuf_push_byte_bl (u := ccv) (k := .u8) (w := ccv)
    (by rw [show valIntNum IntKind.u8 ccv = (ccv.toNat : Int) from rfl, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]) h.prog_tags_eq hne hs_r'
    hsb2 (hms2.2.2.1.trans hrw0) (hms2.1.symm ▸ hsz0) (hms2.2.2.2.2.symm ▸ hba0)
    hp2 (hmp2.2.2.1.trans hprw0) (by rw [hmp2.1]; omega) (by omega) (by omega) hsymBuf_rd2 hsn_rd2
    (fun _ => by
      dsimp only
      exact vcR_var_gen_bl hcc_l rfl List.not_mem_nil Val.noConfusion ⟨rfl, rfl, rfl, rfl⟩)
    (fun m3 pblk3 htbm23 hsn_rd3 hp3 hb2_3 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have htbm03 := htbm02.trans htbm23
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm03.blk1Rel sblk0 hsb0
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [DeflateSymTreeInv] at hsym_inv
  rcases hsym_inv with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [hsn, Option.some.injEq] at hsn_s; subst sn_s
  rw [hp0, Option.some.injEq] at hpb_s; subst pb_s
  have hcc_lt : ccv.toNat < 256 := ccv.isLt
  have hsz_ct : sizeofTy prog.tags (.structTy "ct_data_s") = 4 := by rw [h.prog_tags_eq]; exact sizeofTy_ct_data_s
  have hF_le := symLtreeFreq_le_bl pblk0 litBuf (sn / 3) ccv.toNat
  have hrd3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat))) := by
    rw [Nat.add_zero, htbm03.readVal1_nat_unchanged hsb0 (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
      rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)]
    exact hlt_rd0 _ (by omega)
  refine vcD_ctData_inc_u16 (baseOff := 212) (idx := ccv.toNat) (foff := 0)
    (oldV := symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat)
    h.prog_tags_eq rfl hsz_ct hsb3 (hms3.2.2.1.trans hrw0)
    (by rw [hms3.2.2.2.2]; omega) (by decide)
    (by rw [hms3.1]; omega) (by omega)
    (Or.inl ⟨rfl, Or.inr rfl, rfl⟩) (by omega)
    (vcExprR_arrow_array h.prog_tags_eq hs_r' hsb3 fd_dyn_ltree rfl (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var_gen_bl hcc_l rfl List.not_mem_nil Val.noConfusion
      ⟨rfl, rfl, rfl, .u8, ccv, rfl, by simp [IntKind.signed]⟩)
    hrd3 (fun m4 hbm34 hrd4 => ?_)
  have htbm04 := htbm03.trans (TwoBlkMut.of_blkMut1 hne hbm34)
  obtain ⟨_, hp3_2, _, hbp23⟩ := htbm23.blk2Rel pblk2 hp2; rw [hp3, Option.some.injEq] at hp3_2; subst hp3_2
  obtain ⟨_, hp2_1, _, hbp12⟩ := htbm12.blk2Rel pblk1 hp1; rw [hp2, Option.some.injEq] at hp2_1; subst hp2_1
  refine hres m4 ccv litBuf pblk0 hlb_m hp0 (htbm04.mono ?_ ?_) ?_ hrd4 ?_
  · rintro i (((h1 | h1) | h1) | h1)
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h1
    · obtain ⟨a1, a2⟩ := h1; exact Or.inr ⟨by omega, by omega⟩
  · rintro i (((h1 | h1) | h1) | h1)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact h1.elim
  · rw [hbm34.readVal_unchanged hsb3 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn_rd3
  · intro pblk4 hp4
    obtain ⟨_, hp4_3, _, hbp34⟩ := (TwoBlkMut.of_blkMut1 hne hbm34).blk2Rel pblk3 hp3
    rw [hp4, Option.some.injEq] at hp4_3; subst hp4_3
    refine ⟨?_, ?_, ?_⟩
    · rw [hbp34 _ id, hbp23 _ (by omega), hbp12 _ (by omega)]; simpa using hb0_1
    · rw [hbp34 _ id, show litBuf + sn + 1 = litBuf + (sn + 1) by omega, hbp23 _ (by omega)]; simpa using hb1_2
    · rw [hbp34 _ id, show litBuf + sn + 2 = litBuf + (sn + 1 + 1) by omega]; simpa using hb2_3


theorem vc_ma0 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "match_available" =
      some (168, .int .i32))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat 168, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] []
      (.assign .eq (.arrow (.var "s") "match_available") (.lit 0)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := 168) (ty := .int .i32)
      (k := .i32) (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0))) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega) (by decide)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat 168) _ _ = some m' at hwr; rw [hwr]
  exact hk m' hbm (by rw [hrd1]; rfl)

theorem ma_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "match_available") || decide (f.off + f.sz ≤ 168) || decide (172 ≤ f.off)) = true := by
  decide

theorem ma_field_untouched {fld : String} (hnf : fld ≠ "match_available") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (168 ≤ fd.off + j ∧ fd.off + j < 168 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp ma_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

/-- (A2) Narrowed: at a loop break (`lookahead = 0`) with a pending literal (`match_available = 1`),
`prev_length < MIN_MATCH`. True in zlib (the last else/lazy arm ran with `lookahead = 1`, so
`match_length ≤ 1`, and `prev_length ≥ 3` would have taken the match branch), but it needs the loop
invariant `match_available = 1 → 3 ≤ prev_length → prev_length < match_length ≤ lookahead + 1`, not yet
carried; required for RestSlack I8 after the final `match_available = 0`. -/
def dbA2_SlowBreakPl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ s0 s2, SlowBreakStateS prog gEnv m0 os0 s0 s2 → ∀ stBid,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "match_available" = some 1 →
    ∀ pl, readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "prev_length" = some pl → pl < 3

/-- Narrowed: break states record the `bflush` register (as `ScratchTyped` does inside the loop;
`SlowBreakStateS` does not carry it). -/
def SlowBreakBflush (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ s0 s2, SlowBreakStateS prog gEnv m0 os0 s0 s2 → ∃ v, s2.regs.lookup "bflush" = some (v, .int .i32)

/-- Narrowed: the pending literal fills the symbol buffer exactly (`sym_next + 3 = sym_end`); then the
post-literal state violates `DeflateBlockLoopExtra`'s room clause, which the fast tail machinery
(`HuffBreakStateS` over `DeflateFastPre2`) demands although the tail never adds another symbol. -/
def SlowPendingFullVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (sn : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    SlowBreakStateS prog gEnv m0 os0 s0 s2 →
    readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "match_available" = some 1 →
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "sym_next" = some sn →
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "sym_end" = some (sn + 3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (slowTailS prog gEnv m0 os0 insInv insMeas)

theorem slowPendingLit_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hB : SlowBreakBflush prog gEnv m0 os0)
    (hFull : SlowPendingFullVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0) :
    SlowPendingLitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hma1 hR
  have hA2pl := hA2 s0 s2 hbrk stBid hl1 hma1
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨vbf, hbf⟩ := hB s0 s2 hbrk
  obtain ⟨r, stk, m, os⟩ := s2
  have hbrk' := hbrk
  obtain ⟨hos, hstk, hregs, stBid', flush', sbS, soffS, hl1', hl2', hpre, hcomp, hlk0, hstrm0, hai0, hfl0, hext, _⟩ :=
    hbrk'
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hstk hregs hpre hcomp hlk0 hstrm0 hai0 hext hbf hma1
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, c8, _⟩
  have e7 : lkS = 0 := Option.some.inj (q7.symm.trans hlk0)
  subst e7
  have ema : maS = 1 := Option.some.inj (q4.symm.trans hma1)
  have hss1 : 1 ≤ ssS := c8 ema
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  by_cases hfull : seS = snS + 3
  · subst hfull
    exact hFull K s0 _ dw.stBid flush snS hl1 hl2 hr0 hs0 hbrk hma1 r7 r8 hR
  have hroom6 : snS + 6 ≤ seS := by
    have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [DeflateSymTreeInv] at hsym_inv
    rcases hsym_inv with ⟨lb_s, sn_s, _, _, _, hlb_s, hsn_s, _, _, _, _, _, hsn_mod, _⟩
    rw [rlb, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
    omega
  -- `match_length ≤ 2` (`3 ≤ ml → ml ≤ lookahead + 1 = 1`)
  have hml2 : mlS ≤ 2 := by
    rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, insS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q13, _⟩
    have hm3 := (hmatch mlS maS 0 level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
    rcases Nat.lt_or_ge 2 mlS with hc | hc
    · have := (hm3 (by omega)).2
      omega
    · exact hc
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hma_rf := st_rf_i32_of_rif (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) hok rfl
    (by deflate_schema_field_tac) rfl hma1
  -- `if (s->match_available)`: true
  rw [show slowTailS prog gEnv m0 os0 insInv insMeas =
      slowTail0S prog gEnv m0 os0 insInv insMeas :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
        fastTailRestS prog gEnv m0 os0 insInv insMeas from rfl,
    vcStmtListGen_cons_mk, slowTail0_shape, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hma_rf ?_
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  rw [slowTail0T_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine slow_tally_vc h hs_r hinv r7 r8 hroom q5 q7 hss1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    htbm.readField?1_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  first | rw [hex] | (dsimp only; rw [hex])
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- `s->match_available = 0`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sblk0 hsb0
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_ma0 hs_rB (fl_state_bl h (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) rfl)
    hs4 (hm4.2.2.1.trans hrw0) (by rw [hm4.1]; exact hsz0) (by rw [hm4.2.2.2.2]; exact hba0)
    (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  -- leave both blocks
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy K
    (SymState.exitBlock { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os }
      r.length 0) (fastTail0S prog gEnv m0 os0 insInv insMeas :: fastTailRestS prog gEnv m0 os0 insInv insMeas)
  rw [SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  -- frames `m → m4 → m5`
  have Tt := htbm.trans (TwoBlkMut.of_blkMut1 hne hbm5)
  have hpb0m : m.blocks dw.pbufBid = some pblk0 := hpb0
  have hlb_m := hlb
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => htbm.readField?1_unchanged hok hcs hsb0
      (fun fd hmem hname j hj hP => huffEmit_field_untouched hcc573 hnf fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hml4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_length" = some mlS := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 160) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (0 - 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 180) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hss4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 172) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => htbm.readVal1_nat_unchanged hsb0 hlt (fun j hj hP => hd j hj (by
      unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨p4, hp4, hmp4, hbp4⟩ := htbm.blk2Rel pblk0 hpb0m
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p4 hp4
  have hfreq4' : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m4 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn4n ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp4
      (fun j hj => hbp4 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq4', bv16_ofNat_succ]
  have hst4 : HeapRwBlock m4 dw.stBid 5968 8 :=
    ⟨s4, hs4, hm4.2.2.2.1.trans hk0, hm4.2.2.1.trans hrw0, by rw [hm4.1]; exact hsz0, by rw [hm4.2.1]; exact hal0⟩
  have hsb4 : m4.blocks sb = m.blocks sb := htbm.otherEq sb hsb'.1 hsb'.2.2.2.2
  have hcore : DeflateStateInvCore prog.tags gEnv m4 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitK (k := 0) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb4
      (htbm.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2) (htbm.otherEq _ (Ne.symm hnd.1.2.1) hnd.2.2.1.2)
      (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) hst4 hrfE q2 hml4 hml2 q7 hlk4 q5 hss4 r7 hsn4n r8 hroom
      (Nat.zero_le _)
      (fun bks hb => by obtain ⟨_, _, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc256
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      ⟨_, hfreq4'⟩ hsym2
    rw [hpb0m, Option.some.injEq] at hp; subst hp
    refine ⟨p4, hp4, hmp4.2.2.2.1, hmp4.2.2.1, hmp4.1, hmp4.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp4 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ⟨hcore, deflateStateRestExtra_tally0 hinv.2 hrfE (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
      q2 hml4 q7 (by simpa using hlk4) q5 (by simpa using hss4) hlvl hlvl0 hx.1⟩
  -- `match_available = 0`
  have hrf45 : ∀ fld, fld ≠ "match_available" →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm5.readField?_unchanged hok hcs hs4 (ma_field_untouched hf)
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hma5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    have hf : internalStateSchema.field? "match_available" = some ⟨"match_available", 168, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
    rw [(StructSchema.field?_mem hf).2] at hfl
    unfold readIntField? readField?
    rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
    simp only [bind, Option.bind, i64_ofInt_zero_add_bl]
    rw [hrd5]; rfl
  have hinv5 : DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw :=
    deflateStateInv_setMa0 hinv4 (hbm5.otherEq _ hsb'.1) (hbm5.otherEq _ (Ne.symm hnd.1.1))
      (hbm5.otherEq _ (Ne.symm hnd.1.2.1)) (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)) (hbm5.otherEq _ (Ne.symm hne))
      ⟨s5, hs5, hm5.2.2.2.1.trans (hm4.2.2.2.1.trans hk0), hm5.2.2.1.trans (hm4.2.2.1.trans hrw0),
        by rw [hm5.1, hm4.1]; exact hsz0, by rw [hm5.2.1, hm4.2.1]; exact hal0⟩ hrf45
      (fun off h1 _ ty => hbm5.readVal_nat_unchanged hs4 (by omega) (fun j _ hP => by omega))
      hma5 (fun ml hml => by rw [hml4, Option.some.injEq] at hml; omega)
  -- the step `m → m5` and the fast precondition at `m5`
  have hrfE5 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hrf45 fld (fun e => hf (by rw [e]; decide))).trans (hrfE fld (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h | h <;> simp [h])))
  have hnE5 : ∀ fld, fld ≠ "match_available" →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf45 fld hf]
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5 os := Tt.libGlobalsOk hsb0 hk0 hpb0m hpk0 hlibm
  obtain ⟨hstep, _, hP2⟩ := emit_step_and_pre2MA (k := 0) hpre hlib5
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact Tt.to_localEffect hsb0 hpb0m)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv5)
    hrfE5 q7 ((hnE5 _ (by decide)).trans hlk4) q5 ((hnE5 _ (by decide)).trans hss4) r7
    ((hnE5 _ (by decide)).trans hsn4n) r8 (Nat.le_refl _) (by decide) hma1 hma5 hA2pl
  have hFP2 := hP2 hroom6
  have hsb5 : m5.blocks sb = m.blocks sb := (hbm5.otherEq _ hsb'.1).trans hsb4
  have hlk5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 :=
    (hnE5 _ (by decide)).trans hlk4
  -- M11 at `m5`: head, `strstart`, `lookahead`, `hash_size` unchanged
  have hM11 : ∀ sb' soff' dw', dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m5 (.ptr sb' soff') dw' →
      M11HeadClause prog.tags m5 dw' := by
    intro sb' soff' dw' hst' hinv'
    have := deflateWitness_eq_of_inv hinv5 hinv' hst'.symm; subst this
    have hhd5 : m5.blocks dw.headBid = m.blocks dw.headBid :=
      (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)).trans (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
    have hFB := (hext sb soff dw rfl hinv).2
    intro ss' look' hs' h1 h2 h3 i hi
    have hss5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS :=
      (hnE5 _ (by decide)).trans (by simpa using hss4)
    have e1 : ss' = ssS := Option.some.inj (h1.symm.trans hss5)
    have e2 : look' = 0 := Option.some.inj (h2.symm.trans hlk5)
    subst ss' look'
    rw [(hnE5 _ (by decide)).trans (hnE _ (by decide))] at h3
    obtain ⟨hv, hrv, hc⟩ := hFB ssS 0 hs' q5 q7 h3 i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhd5]; exact hrv, hc⟩
  have esb := Option.some.inj (hstrm0.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, _⟩ := esb
  have hai5 : readNatField? prog.tags m5 (.ptr sbS soffS) "z_stream_s" "avail_in" = some 0 := by
    rw [readNatField?_congr_block _ (show m5.blocks sbS = m.blocks sbS by rw [e1]; exact hsb5)]; exact hai0
  exact fastTailVCM h userExt ffw ftfb ffp flm
    (fastTailGlue_of_finishM h (fastFinishObl_of_emptyS h (fastFinishEmptyObl_holdsS h)))
    K s0 _ dw.stBid flush hl1 hl2 (hr0.trans rfl) hs0
    ⟨hos, hs0.symm, fun x hx' => (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans
      (hregs x hx'), dw.stBid, flush, sbS, soffS, hl1, hl2, hFP2,
      slowBlockPostComposes_step hcomp (hos ▸ hpre) (hos ▸ hstep), hlk5,
      (hrfE5 _ (by decide)).trans hstrm0, hai5, hfl0, fun _ _ _ => by
        obtain ⟨sblkK, hsbK, hkK, _⟩ := hinv5.1.2.1
        rcases hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hhashK, _⟩
        obtain ⟨_, _, _, _, _, hblkK, _, _, _, _, _, _, _, _, _, _, _, _, f6K, hmbK, k1K, _⟩ := hhashK
        exact ⟨dw.headBid, sblkK, hblkK, f6K, hsbK, hkK, hmbK, k1K, hM11 sb soff dw rfl hinv5⟩⟩
    hM11 hR

/-- `deflate_slow` with the pending-literal tail proved (up to the full-buffer corner and the `bflush`
register record of break states). -/
noncomputable def deflateSlowSpec_closedS7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hB : SlowBreakBflush prog gEnv m0 os0)
    (hFull : SlowPendingFullVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS6 h userExt insInv insMeas hH hfw hA (slowPendingLit_of h userExt _ _ _ _ hB hFull hA2)

end Zlib.Proof
