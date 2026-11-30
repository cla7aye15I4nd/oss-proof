import Zlib.Proof.Deflate.Blocks.Flush

/-!
# Block-function exit after `fill_window`: `return need_more` (`Zlib.Proof.DeflateBlocksExit`)

All four lazy/greedy block functions start their loop with
`if (lookahead < K) { fill_window(s); if (lookahead < K && flush == Z_NO_FLUSH) return need_more; … }`
(`K = 1` for `deflate_huff`, `K = MAX_MATCH + 1` for `deflate_rle`, `K = MIN_LOOKAHEAD` for
`deflate_fast` / `deflate_slow`). `block_fill_needMore_post` shows that this exit satisfies the frozen
`dbA1_FrozenBlockPostO` from the loop-head memory, using exactly the corrected callee post
`FillWindowPost2` (M4 gives `avail_in' = 0`) and the corrected precondition `DeflateFastPre2`
(M2 gives `DeflateStateInv` after `fill_window`). The emitted 5-tuple is unchanged.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem block_fill_needMore_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look1 : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hfw : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os)
    (hp1 : DeflateFastPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look1)
    (hlt : look1 < 262) (hfl : flush.toInt = 0) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m1 os := by
  suffices hY : dbN1_FrozenBlockPostOld prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m1 os ∧
      dbP1x_Y prog m [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m1 from
    ⟨hY.1, fun h => absurd h (by decide), hY.2⟩
  rcases hp with ⟨⟨⟨_, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      _, hinv, _, _, _, _, _, hpend, _, _, _, _, r_ni, r_ai, r_no, r_ao, _, _, _, _⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩, stB3, fl3, hargs3, hx⟩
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
  rcases hfw with ⟨⟨⟨_, _, hlib1, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, _, hinvc, haccf, r_nif, r_aif, r_nif', r_aif', r_lkf, r_lkf', haI_le, haI_sum, hni_eq,
      hni_lt, hzs, hint, _, _, hpres, hfp, hspp, ⟨hnhl, -⟩⟩, dw4, sb4, soff4, hargs4, hstrm4, hwin4, heff⟩,
    stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
  subst hspf hstrmf
  have ef : dw.stBid = dwf.stBid := by
    have := (List.cons.inj hargsf).1; injection this
  have hdwf : dw = dwf := deflateWitness_eq_of_core hinv.1 hwin.1 ef
  subst dwf
  have hstrmE := hinv.1.2.2.2.2.2.2.2.1
  have es := hstrmE.symm.trans hwin.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbf sofff
  have e4 : dw.stBid = dw4.stBid := by
    have := (List.cons.inj hargs4).1; injection this
  have hdw4 : dw = dw4 := deflateWitness_eq_of_core hinv.1 hwin4.1 e4
  subst dw4
  have es4 := hstrmE.symm.trans hstrm4
  simp only [Option.some.injEq, Val.ptr.injEq] at es4
  obtain ⟨es41, es42⟩ := es4
  subst sb4 soff4
  have e5 : dw.stBid = stB5 := by
    have := (List.cons.inj hargs5).1; injection this
  subst stB5
  have es5 := hstrmE.symm.trans hstrm5
  simp only [Option.some.injEq, Val.ptr.injEq] at es5
  obtain ⟨es51, es52⟩ := es5
  subst sb5 soff5
  have el5 : look5 = look1 := Option.some.inj (hlk5.symm.trans hlk1)
  have elf : lkf' = look1 := Option.some.inj (r_lkf'.symm.trans hlk1)
  have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
  have enI : nIf = nI := Option.some.inj (r_nif.symm.trans r_ni)
  have eaI : aIf = aI := Option.some.inj (r_aif.symm.trans r_ai)
  subst look5 lkf' aI5 nIf aIf
  have hai0 : aIf' = 0 := hprog.resolve_left (by omega)
  have hN : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readNatField?; rw [hint fld hm]
  have hI : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hint fld hm]
  have hinvS1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw :=
    hinvc lvl hlvl (by omega) (Or.inl hx.1)
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have key : deflateEmitTuple prog.tags m1 dw aIf' flush.toInt = deflateEmitTuple prog.tags m dw aI flush.toInt := by
    unfold deflateEmitTuple
    simp only [hN "match_available" (by simp), hN "sym_next" (by simp), hN "pending" (by simp),
      hI "level" (by simp), hI "status" (by simp), hI "wrap" (by simp), hI "last_flush" (by simp),
      r_lkf, hlk1, hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  have hS : ∀ b, (b = sb ∨ b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have ao1 : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
    unfold readNatField? at r_ao ⊢; rw [hzs "avail_out" (by simp)]; exact r_ao
  refine ⟨⟨⟨rfl, hlib1, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nIf', nO, nO, aI, aIf', aO, aO,
    look1, 0, 0, 0, rfl, rfl, rfl, rfl, Or.inl (by decide), hinv, hinvS1, haccf, hzs "msg" (by simp),
    r_ni, r_ai, r_no, r_ao, r_nif', r_aif', (hzs "next_out" (by simp)).trans r_no, ao1,
    hlk1, by rw [hN "match_available" (by simp)]; exact readNatField?_of_readIntField?_nonneg hma (Int.le_refl _),
    by rw [hN "pending" (by simp)]; exact hpend, haI_le, Nat.le_refl _, hni_eq, hni_lt, fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inr ⟨hai0, hfl⟩,
    fun _ _ => ?_, fun fld hm => hint fld ?_, hpres, ?_, ?_, hnhl, dbD1_slack_of_pre2 hp1 dw rfl⟩,
    dw, sb, soff, nO, aO, aO, _, _, rfl, hstrmE, r_no, r_ao, ao1, heff, ?_⟩, ?_⟩
  · dsimp only
    rw [key]
    exact ⟨Or.inr ⟨rfl, Nat.le_refl _⟩, fun _ => ⟨Or.inl rfl, fun h => absurd h (Nat.lt_irrefl _)⟩,
      fun _ h => absurd h (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨fun b hs hna => hfp.1 b hs (fun h => hna (hS b h)),
      fun b blk h0 h1 hna => hfp.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  · exact ⟨hspp.1, fun b blk hb hk =>
      ⟨fun hn => (hspp.2 b blk hb hk).1 (fun h => hn (Or.inl h)), (hspp.2 b blk hb hk).2⟩⟩
  · rintro b (⟨r, hr, hrb⟩ | h)
    · simp only [List.mem_singleton] at hr
      subst hr
      exact Or.inl hrb.symm
    · exact hS b (Or.inr h)
  · exact dbP1x_Y_mk hinvS1.1.2.2.2.2.2.2.2.1 (fun h => absurd h (by decide))
      (fun _ _ _ _ hp _ => Option.some.inj (hp.symm.trans (by rw [hN "pending" (by simp)]; exact hpend)))
      (ao1.trans r_ao.symm)


end Zlib.Proof
