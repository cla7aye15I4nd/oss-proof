import Zlib.Proof.Deflate.Blocks.BlockStart

/-!
# `FLUSH_BLOCK` fall-through is a `DeflateBlockStep` (`Zlib.Proof.DeflateBlocksFlushStep`)

From the state `me` right after the symbol that set `bflush` (`dbA1_FastPreO` holds there, the
corrected `DeflateBlockLoopExtra` does not, since `sym_next = sym_end`), the three effects of
`FLUSH_BLOCK_ONLY` — the frozen `_tr_flush_block` post (`me → m1`), the `block_start` write
(`m1 → m2`, only the state block changes) and the frozen `flush_pending` post (`m2 → m3`) — form a
`DeflateBlockStep me m3`; the emitted tuple strictly decreases because `sym_next` drops from a
positive value to `0`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem flushBlock_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {me m1 m2 m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {sb : BlockId} {soff : Int64} {sn : Nat} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hp : dbA1_FastPreO prog gEnv m0 os0 me os [.ptr stBid 0, .int .i32 flush])
    (hstrm : readField? prog.tags me (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hsn : readNatField? prog.tags me (.ptr stBid 0) "internal_state" "sym_next" = some sn) (hsn0 : 0 < sn)
    (htfb : FrozenTrFlushBlockPost prog gEnv m0 os0 me os
      [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void m1 os)
    (heff12 : LocalEffect m1 m2 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False))
    (hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hinv2 : ∀ dw : DeflateWitness, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hfpp : FrozenFlushPendingPost prog gEnv m0 os0 m2 os [.ptr sb soff] .void m3 os) :
    DeflateBlockStep prog gEnv m0 os0 me os [.ptr stBid 0, .int .i32 flush] m3 := by
  rcases hp with ⟨⟨hlibE, sPtr, flush', strmPtr, sbp, soffp, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, _, _, _, _, _, _, hsb, hfreshE, _, hsberrE, r_ni, r_ai, r_no, r_ao, _, hwr, hdisj, _⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0, _⟩
  subst hsp hstrmp
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hstrm
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbp soffp
  -- `_tr_flush_block`
  rcases htfb with ⟨⟨_, _, _, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _, _, _, _, _, heff1⟩
  subst hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  have hdw1 : dw = dw1 := deflateWitness_eq_of_inv hinv hinv1a ed1
  subst dw1
  have es1' := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv1a.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es1'
  obtain ⟨es11, es12⟩ := es1'
  subst sb1 soff1
  have hinvM2 := hinv2 dw rfl hinv1b
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsb2 : m2.blocks sb = m1.blocks sb := by
    obtain ⟨_, _, sblk, hpeq, hsblk, _⟩ := htc
    cases hpeq
    obtain ⟨sblk', hsblk', _⟩ := hpres1.1 sblk hsblk
    exact heff12.2.2.1 sb (by simp [hsblk']) (touchesBlock_nil _) (fun h => hsb'.1 h) id
  -- `flush_pending`
  rcases hfpp with ⟨⟨_, _, hlib3, strmP3, sb3, soff3, dw3, nO2, nO3, aO2, aO3, pd2, pd3, bv2, bv3, hargs3,
    hstrm3, hinv3a, hinv3b, hacc3, hzs3, hint3, r_no2, r_ao2, r_no3, r_ao3, _, _, _, _, _, _, hrest⟩,
    _, _, _, _, _, _, _, mr3, mb3, _, _, _, _, _, _, heff3, _, hErr3⟩
  have e3 : strmP3 = .ptr sb soff := (List.cons.inj hargs3).1.symm
  subst e3
  simp only [Val.ptr.injEq] at hstrm3
  obtain ⟨e31, e32⟩ := hstrm3
  subst sb3 soff3
  have ed3 : dw.stBid = dw3.stBid := by
    have h1 := hinvM2.1.2.2.1; have h2 := hinv3a.1.2.2.1
    rw [h1] at h2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at h2; exact h2
  have hdw3 : dw = dw3 := deflateWitness_eq_of_inv hinvM2 hinv3a ed3
  subst dw3
  dsimp only at hrest
  obtain ⟨ha3, hpd3, _, hlen0, hlenpos, hpres3, hfp3, hspp3, _⟩ := hrest
  -- z_stream reads through the three effects
  have hZ : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "msg"] : List String) →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags me (.ptr sb soff) "z_stream_s" fld := by
    intro fld hm
    have h1 : fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]
    have h2 : fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
        "total_out", "adler", "msg"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]
    exact (hzs3 fld h1).trans ((readField?_congr_block _ hsb2).trans (hzs1 fld h2))
  have e_no2 : nO2 = nO := Option.some.inj (r_no2.symm.trans
    ((readField?_congr_block _ hsb2).trans ((hzs1 "next_out" (by simp)).trans r_no)))
  have e_ao2 : aO2 = aO := Option.some.inj (r_ao2.symm.trans (by
    unfold readNatField?; rw [readField?_congr_block _ hsb2, hzs1 "avail_out" (by simp)]; exact r_ao))
  subst nO2 aO2
  -- internal-state reads through the three effects
  have hF : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
        "block_start", "lookahead", "match_available", "match_length", "prev_length",
        "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
        "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end",
        "strm"] : List String) → fld ≠ "block_start" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags me (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => (hint3 fld h3).trans ((hrf2 fld h2).trans (hint1 fld (dbA2_mem_sub h1)))
  have hFN : ∀ fld, fld ∈ (["level", "lookahead", "match_available", "strstart"] : List String) →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags me (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm; unfold readNatField?
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rw [hF _ (by decide) (by decide) (by decide)]
  have hFI : ∀ fld, fld ∈ (["level", "lookahead", "match_available", "strstart"] : List String) →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags me (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm; unfold readIntField?
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> rw [hF _ (by decide) (by decide) (by decide)]
  have hsn3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField? at hsn1 ⊢
    rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  -- the output buffer
  -- the composed footprint
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO3 < aO ∧ PtrBlock nO = some b)
  have L1 := localEffect_tighten_gen heff1 hfp1
  have L3 := localEffect_tighten_gen heff3 hfp3
  have hlenE : ∀ b, (min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO > 0 ∧
      PtrBlock nO = some b) → aO3 < aO ∧ PtrBlock nO = some b :=
    fun b ⟨h1, h2⟩ => ⟨by omega, h2⟩
  have L12 : LocalEffect me m2 os os [] S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc L1 heff12 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (by rintro b (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl (by subst h; simp [DeflateWitness.ownedList]))
          · exact Or.inr (Or.inl (by subst h; simp [DeflateWitness.ownedList])))
      (fun b h => Or.inr (Or.inl (by subst h; simp [DeflateWitness.ownedList])))
  have Lall : LocalEffect me m3 os os [] S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc L12 L3 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h)
      (by rintro b (h | h | ⟨_, h⟩ | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl (by subst h; simp [DeflateWitness.ownedList]))
          · exact Or.inr (Or.inl (by subst h; simp [DeflateWitness.ownedList]))
          · exact Or.inr (Or.inr (hlenE b h)))
  have hst_heap1 : ∀ blk, m1.blocks dw.stBid = some blk → blk.kind = .heap := by
    intro blk hb; obtain ⟨b0, hb0, hk0, _⟩ := hinv1b.1.2.1; rw [hb0] at hb; cases hb; exact hk0
  have hspp12 : StackPostPreserved m1 m2 (fun _ => False) := by
    refine ⟨heff12.1, fun b blk hb hk => ?_⟩
    have hne : b ≠ dw.stBid := by rintro rfl; rw [hst_heap1 blk hb] at hk; cases hk
    have := heff12.2.2.1 b (by simp [hb]) (touchesBlock_nil _) hne id
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  have key1 : (deflateEmitTuple prog.tags m3 dw aI flush.toInt).1 =
      (deflateEmitTuple prog.tags me dw aI flush.toInt).1 := by
    simp only [deflateEmitTuple, hFN "lookahead" (by simp), hFN "match_available" (by simp),
      hFI "level" (by simp), hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have key2 : (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.1 = 0 := by
    simp only [deflateEmitTuple, hsn3, Option.getD_some]
  have key3 : (deflateEmitTuple prog.tags me dw aI flush.toInt).2.1 = sn := by
    simp only [deflateEmitTuple, hsn, Option.getD_some]
  refine ⟨hlib3, flush, sb, soff, dw, nI, nI, nO, nO3, aI, aI, aO, aO3, rfl, hinv, hinv3b,
    fun h => hacc3 ((hacc1 h).congr_block hsb2), hZ "msg" (by simp), r_ni, r_ai, r_no, r_ao,
    (hZ "next_in" (by simp)).trans r_ni, by unfold readNatField? at r_ai ⊢; rw [hZ "avail_in" (by simp)]; exact r_ai,
    r_no3, r_ao3, Nat.le_refl _, by omega, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
    fun h => hlen0 (by omega), fun h => ?_, Or.inl (Or.inr ⟨key1, Or.inl (by rw [key2, key3]; exact hsn0)⟩),
    fun fld hm => ?_,
    (hpres1.trans (PreservesOutsideRange.of_blocks_eq hsb2)).trans hpres3,
    stackPost_trans_bl (stackPost_trans_bl hspp1 hspp12 (fun b h => h) (fun b h => h.elim)) hspp3
      (fun b h => Or.inl h) (fun b h => h.elim Or.inl (fun h' => Or.inr (hlenE b h'))), Lall⟩
  · obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwr.resolve_left (by omega)
    subst hnOeq
    have hob_n := (hdisj.resolve_left (by omega)) ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    have hob1 : m1.blocks ob = me.blocks ob := hfp1.1 ob (by simp [hob]) (by
      rintro (h | h | h)
      · exact hob_n.2 h
      · exact hob_n.1.1 h
      · exact hob_n.1.2.2.2.2 h)
    have hob2 : m2.blocks ob = m1.blocks ob :=
      heff12.2.2.1 ob (by rw [hob1, hob]; rfl) (touchesBlock_nil _) (fun h => hob_n.1.1 h) id
    have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO → (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d := by
      obtain ⟨h0, hsz⟩ := inBounds_iff.mp hoin
      have hlim := oblk.sizeLt; rw [ptrDiffLimit_val] at hlim
      exact fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
    obtain ⟨ob', ooff', g1, g2, g3, g4, g5⟩ := hlenpos (by omega)
    simp only [Val.ptr.injEq] at g1
    obtain ⟨rfl, rfl⟩ := g1
    have hlen : ((min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO : Nat) : Int) =
        (aO : Int) - (aO3 : Int) := by omega
    have hlenN : aO - aO3 = min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO := by omega
    have hEN := dbE_errno_ne hlibE hfreshE hsberrE
    have hnst : os.errnoBlk ≠ dw.stBid := fun h => hEN.2 (by rw [h]; simp [DeflateWitness.ownedList])
    have hnpb : os.errnoBlk ≠ dw.pbufBid := fun h => hEN.2 (by rw [h]; simp [DeflateWitness.ownedList])
    have hE1 : ErrnoReadable me os → ErrnoReadable m1 os := dbE_errno_of_frame hfp1 (by
      rintro (h | h | h)
      · exact hEN.1 h
      · exact hnst h
      · exact hnpb h)
    have hE2 : ErrnoReadable m1 os → ErrnoReadable m2 os := dbE_errno_of_localEffect heff12 hnst
    refine ⟨ob, ooff, rfl, by rw [g2, hlen], by rw [hlenN]; exact g3, ?_, g5, fun h0 => hErr3 (hE2 (hE1 h0))⟩
    exact (PreservesOutsideRange.of_blocks_eq (hob2.trans hob1)).trans g4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hF _ (by decide) (by decide) (by decide)

theorem flushBlock_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {me m1 m2 m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {sb : BlockId} {soff : Int64} {sn : Nat} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hp : dbA1_FastPreO prog gEnv m0 os0 me os [.ptr stBid 0, .int .i32 flush])
    (hstrm : readField? prog.tags me (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hsn : readNatField? prog.tags me (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (htfb : FrozenTrFlushBlockPost prog gEnv m0 os0 me os
      [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void m1 os)
    (heff12 : LocalEffect m1 m2 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False))
    (hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hinv2 : ∀ dw : DeflateWitness, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hfpp : FrozenFlushPendingPost prog gEnv m0 os0 m2 os [.ptr sb soff] .void m3 os)
    {ss aO3' : Nat}
    (hss : readNatField? prog.tags me (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hbs2 : readIntField? prog.tags m2 (.ptr stBid 0) "internal_state" "block_start" = some (ss : Int))
    (hlf : dbA2_LF prog.tags me stBid)
    (hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3') (hpos : 0 < aO3') :
    DeflateFastPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] := by
  rcases hp with ⟨⟨_, sPtr, flush', strmPtr, sbp, soffp, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, _, _, hsb, hfresh, hm0sb, hsberr, r_ni, r_ai, r_no, r_ao, _, hwr,
      hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩
  subst hsp hstrmp
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hstrm
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbp soffp
  -- `_tr_flush_block`
  rcases htfb with ⟨⟨_, _, _, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _, _, _, _, _, heff1⟩
  subst hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  have hdw1 : dw = dw1 := deflateWitness_eq_of_inv hinv hinv1a ed1
  subst dw1
  have es1' := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv1a.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es1'
  obtain ⟨es11, es12⟩ := es1'
  subst sb1 soff1
  have hinvM2 := hinv2 dw rfl hinv1b
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsb2 : m2.blocks sb = m1.blocks sb := by
    obtain ⟨_, _, sblk, hpeq, hsblk, _⟩ := htc
    cases hpeq
    obtain ⟨sblk', hsblk', _⟩ := hpres1.1 sblk hsblk
    exact heff12.2.2.1 sb (by simp [hsblk']) (touchesBlock_nil _) (fun h => hsb'.1 h) id
  -- `flush_pending`
  rcases hfpp with ⟨⟨_, _, hlib3, strmP3, sb3, soff3, dw3, nO2, nO3, aO2, aO3, pd2, pd3, bv2, bv3, hargs3,
    hstrm3, hinv3a, hinv3b, hacc3, hzs3, hint3, r_no2, r_ao2, r_no3, r_ao3, _, r_pd3, r_bv2, r_bv3, hbvf, _, hrest⟩,
    _, _, _, _, _, _, _, mr3, mb3, _, _, _, _, _, _, heff3, _⟩
  have e3 : strmP3 = .ptr sb soff := (List.cons.inj hargs3).1.symm
  subst e3
  simp only [Val.ptr.injEq] at hstrm3
  obtain ⟨e31, e32⟩ := hstrm3
  subst sb3 soff3
  have ed3 : dw.stBid = dw3.stBid := by
    have h1 := hinvM2.1.2.2.1; have h2 := hinv3a.1.2.2.1
    rw [h1] at h2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at h2; exact h2
  have hdw3 : dw = dw3 := deflateWitness_eq_of_inv hinvM2 hinv3a ed3
  subst dw3
  dsimp only at hrest
  obtain ⟨ha3, hpd3, hpo3, hlen0, hlenpos, hpres3, hfp3, _, _⟩ := hrest
  -- z_stream reads through the three effects
  have hZ : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "msg"] : List String) →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags me (.ptr sb soff) "z_stream_s" fld := by
    intro fld hm
    have h1 : fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]
    have h2 : fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
        "total_out", "adler", "msg"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]
    exact (hzs3 fld h1).trans ((readField?_congr_block _ hsb2).trans (hzs1 fld h2))
  have e_no2 : nO2 = nO := Option.some.inj (r_no2.symm.trans
    ((readField?_congr_block _ hsb2).trans ((hzs1 "next_out" (by simp)).trans r_no)))
  have e_ao2 : aO2 = aO := Option.some.inj (r_ao2.symm.trans (by
    unfold readNatField?; rw [readField?_congr_block _ hsb2, hzs1 "avail_out" (by simp)]; exact r_ao))
  subst nO2 aO2
  -- internal-state reads through the three effects
  have hF : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
        "block_start", "lookahead", "match_available", "match_length", "prev_length",
        "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
        "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end",
        "strm"] : List String) → fld ≠ "block_start" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags me (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => (hint3 fld h3).trans ((hrf2 fld h2).trans (hint1 fld (dbA2_mem_sub h1)))
  have hsn3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField? at hsn1 ⊢
    rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
  -- the output buffer
  have e_ao3 : aO3 = aO3' := Option.some.inj (r_ao3.symm.trans hao3)
  subst aO3'
  have haOpos : 0 < aO := by omega
  replace hdisj := hdisj.resolve_left (by omega)
  obtain ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩ := hwr.resolve_left (by omega)
  subst hnOeq
  have hob_n := hdisj ob rfl
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
  have hob1 : m1.blocks ob = me.blocks ob := hfp1.1 ob (by simp [hob]) (by
    rintro (h | h | h)
    · exact hob_n.2 h
    · exact hob_n.1.1 h
    · exact hob_n.1.2.2.2.2 h)
  have hob2 : m2.blocks ob = m1.blocks ob :=
    heff12.2.2.1 ob (by rw [hob1, hob]; rfl) (touchesBlock_nil _) (fun h => hob_n.1.1 h) id
  have hlenlt : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO =
      pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0) := by omega
  have hpd0 : pd3 = 0 := by omega
  subst hpd0
  have hpres13 : PreservesOutsideRange me m3 sb soff 112 :=
    (hpres1.trans (PreservesOutsideRange.of_blocks_eq hsb2)).trans hpres3
  have hnO3 : ∀ b, PtrBlock nO3 = some b → b = ob := by
    intro b hb
    by_cases hl : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO > 0
    · obtain ⟨ob', ooff', g1, g2, _⟩ := hlenpos hl
      simp only [Val.ptr.injEq] at g1
      rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb; rw [← hb, g1.1]
    · rw [hlen0 (by omega)] at hb; simp only [PtrBlock, Option.some.injEq] at hb; exact hb.symm
  have hblk3 : ∀ b, (me.blocks b).isSome = true → b ≠ sb → b ∉ dw.ownedList → b ≠ ob →
      m3.blocks b = me.blocks b := by
    intro b hs h1 h2 h3
    have hn : ¬ (b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) := by
      rintro (h | h | h)
      · exact h1 h
      · exact h2 (by subst h; simp [DeflateWitness.ownedList])
      · exact h2 (by subst h; simp [DeflateWitness.ownedList])
    have e1 := hfp1.1 b hs hn
    have e2 := heff12.2.2.1 b (by rw [e1]; exact hs) (touchesBlock_nil _)
      (fun h => h2 (by subst h; simp [DeflateWitness.ownedList])) id
    have e3 := hfp3.1 b (by rw [e2, e1]; exact hs) (by
      rintro (h | h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact h1 h
      · exact h2 (by subst h; simp [DeflateWitness.ownedList])
      · exact h2 (by subst h; simp [DeflateWitness.ownedList])
      · simp only [PtrBlock, Option.some.injEq] at h; exact h3 h.symm)
    rw [e3, e2, e1]
  have hob3 : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO = 0 →
      m3.blocks ob = me.blocks ob := by
    intro hl0
    have e3 := hfp3.1 ob (by rw [hob2, hob1, hob]; rfl) (by
      rintro (h | h | ⟨_, h⟩ | ⟨hlp, _⟩)
      · exact hob_n.2 h
      · exact hob_n.1.1 h
      · exact hob_n.1.2.2.2.2 h
      · omega)
    rw [e3, hob2, hob1]
  have hacc_me : StreamAccumulatorsInit prog.tags me (.ptr sb soff) := by
    refine ⟨hti, hto, hinv.1.2.2.2.2.2.2.1, ?_⟩
    rcases hlvl_or with ⟨l, hl, hl0⟩ | hdt
    · rw [hl] at hlvl; cases hlvl; omega
    · exact hdt
  obtain ⟨⟨ti, hti'⟩, ⟨to_, hto'⟩, _, ⟨dt, hdt'⟩⟩ := hacc3 ((hacc1 hacc_me).congr_block hsb2)
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨sblk', hsblk', hsz', _, hperm', _, hbase'⟩ := hpres13.1 sblk hsblk
  refine ⟨⟨⟨hlib3, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO3, aI, aO3,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk', rfl, hsblk', hperm'.trans hsperm, ?_, ?_⟩, hinv3b,
      ?_, ⟨ti, hti'⟩, ⟨to_, hto'⟩, Or.inr ⟨dt, hdt'⟩, hpo3 rfl, r_pd3, hsb, hfresh, hm0sb, hsberr,
      (hZ "next_in" (by simp)).trans r_ni,
      by unfold readNatField? at r_ai ⊢; rw [hZ "avail_in" (by simp)]; exact r_ai,
      r_no3, r_ao3, Nat.zero_le _, Or.inr ?_, Or.inr (fun b hb => by rw [hnO3 b hb]; exact hdisj ob rfl), ?_⟩,
    .ptr dw.stBid 0, flush, lvl, rfl,
    by unfold readIntField? at hlvl ⊢; rw [hF "level" (by decide) (by decide) (by decide)]; exact hlvl, hlvl0,
    by unfold readIntField? at hma ⊢; rw [hF "match_available" (by decide) (by decide) (by decide)]; exact hma⟩,
    dw.stBid, flush, rfl, ?_⟩
  · simp only [Mem.inBounds, hsz'] at hsin ⊢; exact hsin
  · simp only [Mem.isAligned, hbase'] at hsal ⊢; exact hsal
  · obtain ⟨st, h1, h2⟩ := hstatus
    exact ⟨st, by unfold readIntField? at h1 ⊢; rw [hF "status" (by decide) (by decide) (by decide)]; exact h1, h2⟩
  · by_cases hl : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO > 0
    · obtain ⟨_, _, _, _, _, _, g5⟩ := hlenpos hl
      exact g5.resolve_left (by omega)
    · have hl0 : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO = 0 := by omega
      rw [hlen0 hl0, show aO3 = aO by omega]
      exact ⟨ob, ooff, oblk, rfl, (hob3 hl0).trans hob, hoperm, hoin⟩
  · rcases hin_or with h0 | ⟨hrdI, hdI, hsep⟩
    · exact Or.inl h0
    · rcases hrdI with ⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩
      subst hpi
      right
      have hib_n := hdI ib rfl
      by_cases hl : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO > 0
      · obtain ⟨ob', ooff', g1, g2, _, g4, _⟩ := hlenpos hl
        simp only [Val.ptr.injEq] at g1
        obtain ⟨rfl, rfl⟩ := g1
        have hsep3 : SeparatedSlices (.ptr ib ioff) aI nO3 aO3 := by
          rw [g2]
          obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
          have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
          have hti : (Int64.ofInt (ooff.toInt + (min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO : Nat))).toInt =
              ooff.toInt + (min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO : Nat) :=
            int64_ofInt_toInt (by omega) (by omega)
          exact separatedSlices_subranges' hsep (Int.le_refl _) (Int.le_refl _) (by rw [hti]; omega) (by rw [hti]; omega)
        have hrdI3 : Readable m3 (.ptr ib ioff) aI := by
          have hpresO : PreservesOutsideRange me m3 ob ooff aO :=
            (PreservesOutsideRange.of_blocks_eq (hob2.trans hob1)).trans g4
          exact readable_of_preservesOutsideRange ⟨ib, ioff, iblk, rfl, hib, hiin, hiby⟩ hpresO
            (fun heq => hblk3 ib (by simp [hib]) (fun h => hib_n (Or.inr h)) (fun h => hib_n (Or.inl h)) heq)
            hsep
        exact ⟨hrdI3, hdI, hsep3⟩
      · have hl0 : min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO = 0 := by omega
        have hsep3 : SeparatedSlices (.ptr ib ioff) aI nO3 aO3 := by
          rw [hlen0 hl0, show aO3 = aO by omega]; exact hsep
        have hib3 : m3.blocks ib = me.blocks ib := by
          by_cases heq : ib = ob
          · subst heq; exact hob3 hl0
          · exact hblk3 ib (by simp [hib]) (fun h => hib_n (Or.inr h)) (fun h => hib_n (Or.inl h)) heq
        exact ⟨⟨ib, ioff, iblk, rfl, hib3.trans hib, hiin, hiby⟩, hdI, hsep3⟩
  · -- `DeflateBlockLoopExtra` at `m3`
    rcases hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, _, _, _, _, se3, _, _, _, _, _, _, _,
      r1, _, _, _, _, _, _, r8, _, _, _, _, _, _, k1, k2, _, k4, _⟩
    obtain ⟨⟨lf, hlf1, hlf2⟩, hlfX⟩ := hlf
    have hA2X : dbA2_LoopX prog.tags m3 dw.stBid := by
      rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
      refine dbA2_loopX_flush hlfX (fun fld hm => hF fld (dbA2_mem_sub hm) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) hsn3 (fun ss' bs' h1 h2 => ?_) hma ⟨sn, hsn⟩ ⟨bsS, q1⟩
      have hss3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
        unfold readNatField? at hss ⊢; rw [hF "strstart" (by decide) (by decide) (by decide)]; exact hss
      have hbs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int) := by
        unfold readIntField? at hbs2 ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2
      rw [hss3] at h1; rw [hbs3] at h2
      rw [← Option.some.inj h1]; exact (Option.some.inj h2).symm
    refine ⟨⟨lf, by unfold readIntField? at hlf1 ⊢; rw [hF "last_flush" (by decide) (by decide) (by decide)]; exact hlf1,
      hlf2⟩, fun sn' se' h1 h2 => ?_, fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bvx hbx => ?_, hA2X⟩
    · rw [hsn3] at h1; rw [r8] at h2
      have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
      subst e1 e2; omega
    · have hss3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
        unfold readNatField? at hss ⊢; rw [hF "strstart" (by decide) (by decide) (by decide)]; exact hss
      have hbs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int) := by
        unfold readIntField? at hbs2 ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2
      rw [hss3] at h1; rw [hbs3] at h2; rw [hsn3] at h3; rw [r8] at h4
      have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
      have e3 := Option.some.inj h3; have e4 := Option.some.inj h4
      subst e1 e2 e3 e4
      obtain ⟨ma, hm, hm0, hm1⟩ := dbM1_ma_of_core hinv3b.1
      refine ⟨ma, hm, hm0, hm1, ?_⟩
      push_cast
      omega
    · rcases hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rB13, _, _, _, _, _, _, _, kB7, kB8, _⟩
      rcases hinv3a.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rA13, _, _, _, _, _, _, _, kA7, kA8, _⟩
      have e1 : bvx = bvB := Option.some.inj (hbx.symm.trans rB13)
      have hn3 := readNatField?_of_readIntField?_nonneg rB13 kB7
      have hn2 := readNatField?_of_readIntField?_nonneg rA13 kA7
      have e3 : bv3 = bvB.toNat := Option.some.inj (r_bv3.symm.trans hn3)
      have e2 : bv2 = bvA.toNat := Option.some.inj (r_bv2.symm.trans hn2)
      subst e1
      have hb3 : bv3 < 8 := by
        rw [hbvf]; split
        · omega
        · split <;> omega
      omega

theorem dbD1_flushBlock_extra {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {me m1 m2 m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {sb : BlockId} {soff : Int64} {sn : Nat} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hp : dbA1_FastPreO prog gEnv m0 os0 me os [.ptr stBid 0, .int .i32 flush])
    (hstrm : readField? prog.tags me (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hsn : readNatField? prog.tags me (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (htfb : FrozenTrFlushBlockPost prog gEnv m0 os0 me os
      [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void m1 os)
    (heff12 : LocalEffect m1 m2 os os [] (fun b => b = stBid) (fun _ => False) (fun _ => False))
    (hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hinv2 : ∀ dw : DeflateWitness, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hfpp : FrozenFlushPendingPost prog gEnv m0 os0 m2 os [.ptr sb soff] .void m3 os)
    {ss aO3' : Nat}
    (hss : readNatField? prog.tags me (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hbs2 : readIntField? prog.tags m2 (.ptr stBid 0) "internal_state" "block_start" = some (ss : Int))
    (hlf : dbA2_LF prog.tags me stBid)
    (hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3') :
    DeflateBlockLoopExtra prog.tags m3 stBid ∧
      ∃ lv, readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "level" = some lv ∧ 0 < lv := by
  rcases hp with ⟨⟨_, sPtr, flush', strmPtr, sbp, soffp, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, _, _, hsb, hfresh, hm0sb, hsberr, r_ni, r_ai, r_no, r_ao, _, hwr,
      hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩
  subst hsp hstrmp
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hstrm
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbp soffp
  -- `_tr_flush_block`
  rcases htfb with ⟨⟨_, _, _, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _, _, _, _, _, heff1⟩
  subst hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  have hdw1 : dw = dw1 := deflateWitness_eq_of_inv hinv hinv1a ed1
  subst dw1
  have es1' := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv1a.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es1'
  obtain ⟨es11, es12⟩ := es1'
  subst sb1 soff1
  have hinvM2 := hinv2 dw rfl hinv1b
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsb2 : m2.blocks sb = m1.blocks sb := by
    obtain ⟨_, _, sblk, hpeq, hsblk, _⟩ := htc
    cases hpeq
    obtain ⟨sblk', hsblk', _⟩ := hpres1.1 sblk hsblk
    exact heff12.2.2.1 sb (by simp [hsblk']) (touchesBlock_nil _) (fun h => hsb'.1 h) id
  -- `flush_pending`
  rcases hfpp with ⟨⟨_, _, hlib3, strmP3, sb3, soff3, dw3, nO2, nO3, aO2, aO3, pd2, pd3, bv2, bv3, hargs3,
    hstrm3, hinv3a, hinv3b, hacc3, hzs3, hint3, r_no2, r_ao2, r_no3, r_ao3, _, r_pd3, r_bv2, r_bv3, hbvf, _, hrest⟩,
    _, _, _, _, _, _, _, mr3, mb3, _, _, _, _, _, _, heff3, _⟩
  have e3 : strmP3 = .ptr sb soff := (List.cons.inj hargs3).1.symm
  subst e3
  simp only [Val.ptr.injEq] at hstrm3
  obtain ⟨e31, e32⟩ := hstrm3
  subst sb3 soff3
  have ed3 : dw.stBid = dw3.stBid := by
    have h1 := hinvM2.1.2.2.1; have h2 := hinv3a.1.2.2.1
    rw [h1] at h2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at h2; exact h2
  have hdw3 : dw = dw3 := deflateWitness_eq_of_inv hinvM2 hinv3a ed3
  subst dw3
  dsimp only at hrest
  obtain ⟨ha3, hpd3, hpo3, hlen0, hlenpos, hpres3, hfp3, _, _⟩ := hrest
  -- z_stream reads through the three effects
  have hZ : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "msg"] : List String) →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags me (.ptr sb soff) "z_stream_s" fld := by
    intro fld hm
    have h1 : fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]
    have h2 : fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
        "total_out", "adler", "msg"] : List String) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h <;> simp [h]
    exact (hzs3 fld h1).trans ((readField?_congr_block _ hsb2).trans (hzs1 fld h2))
  have e_no2 : nO2 = nO := Option.some.inj (r_no2.symm.trans
    ((readField?_congr_block _ hsb2).trans ((hzs1 "next_out" (by simp)).trans r_no)))
  have e_ao2 : aO2 = aO := Option.some.inj (r_ao2.symm.trans (by
    unfold readNatField?; rw [readField?_congr_block _ hsb2, hzs1 "avail_out" (by simp)]; exact r_ao))
  subst nO2 aO2
  -- internal-state reads through the three effects
  have hF : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
        "block_start", "lookahead", "match_available", "match_length", "prev_length",
        "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
        "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end",
        "strm"] : List String) → fld ≠ "block_start" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags me (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => (hint3 fld h3).trans ((hrf2 fld h2).trans (hint1 fld (dbA2_mem_sub h1)))
  have hsn3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField? at hsn1 ⊢
    rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
  have e_ao3 : aO3 = aO3' := Option.some.inj (r_ao3.symm.trans hao3)
  subst aO3'
  refine ⟨?_, lvl, by unfold readIntField? at hlvl ⊢; rw [hF "level" (by decide) (by decide) (by decide)]; exact hlvl, hlvl0⟩
  rcases hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, _, _, _, _, se3, _, _, _, _, _, _, _,
    r1, _, _, _, _, _, _, r8, _, _, _, _, _, _, k1, k2, _, k4, _⟩
  obtain ⟨⟨lf, hlf1, hlf2⟩, hlfX⟩ := hlf
  have hA2X : dbA2_LoopX prog.tags m3 dw.stBid := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
    refine dbA2_loopX_flush hlfX (fun fld hm => hF fld (dbA2_mem_sub hm) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) hsn3 (fun ss' bs' h1 h2 => ?_) hma ⟨sn, hsn⟩ ⟨bsS, q1⟩
    have hss3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
      unfold readNatField? at hss ⊢; rw [hF "strstart" (by decide) (by decide) (by decide)]; exact hss
    have hbs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int) := by
      unfold readIntField? at hbs2 ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2
    rw [hss3] at h1; rw [hbs3] at h2
    rw [← Option.some.inj h1]; exact (Option.some.inj h2).symm
  refine ⟨⟨lf, by unfold readIntField? at hlf1 ⊢; rw [hF "last_flush" (by decide) (by decide) (by decide)]; exact hlf1,
    hlf2⟩, fun sn' se' h1 h2 => ?_, fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bvx hbx => ?_, hA2X⟩
  · rw [hsn3] at h1; rw [r8] at h2
    have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
    subst e1 e2; omega
  · have hss3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
      unfold readNatField? at hss ⊢; rw [hF "strstart" (by decide) (by decide) (by decide)]; exact hss
    have hbs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int) := by
      unfold readIntField? at hbs2 ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2
    rw [hss3] at h1; rw [hbs3] at h2; rw [hsn3] at h3; rw [r8] at h4
    have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
    have e3 := Option.some.inj h3; have e4 := Option.some.inj h4
    subst e1 e2 e3 e4
    obtain ⟨ma, hm, hm0, hm1⟩ := dbM1_ma_of_core hinv3b.1
    refine ⟨ma, hm, hm0, hm1, ?_⟩
    push_cast
    omega
  · rcases hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rB13, _, _, _, _, _, _, _, kB7, kB8, _⟩
    rcases hinv3a.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rA13, _, _, _, _, _, _, _, kA7, kA8, _⟩
    have e1 : bvx = bvB := Option.some.inj (hbx.symm.trans rB13)
    have hn3 := readNatField?_of_readIntField?_nonneg rB13 kB7
    have hn2 := readNatField?_of_readIntField?_nonneg rA13 kA7
    have e3 : bv3 = bvB.toNat := Option.some.inj (r_bv3.symm.trans hn3)
    have e2 : bv2 = bvA.toNat := Option.some.inj (r_bv2.symm.trans hn2)
    subst e1
    have hb3 : bv3 < 8 := by
      rw [hbvf]; split
      · omega
      · split <;> omega
    omega


end Zlib.Proof
