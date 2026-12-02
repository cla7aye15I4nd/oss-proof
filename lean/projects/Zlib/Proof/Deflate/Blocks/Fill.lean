import Zlib.Proof.Deflate.Blocks.Step

/-!
# `fill_window` inside a block loop (`Zlib.Proof.DeflateBlocksFill`)

`fill_step`: a `fill_window` call from a loop head satisfying `DeflateFastPre2` is a (tuple-preserving,
output-free) `DeflateBlockStep`, and `fill_pre2`: the corrected block precondition holds again after it
(this is where (M2) `last_flush ≠ -2` and (M5) the preserved `sym_end` are consumed).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem fill_step_and_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hfw : FillWindowPost2 prog gEnv m0 os0 m os [.ptr stBid 0] .void m1 os) :
    DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m1 ∧
    DeflateFastPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] := by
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
  rcases hfw with ⟨⟨⟨_, _, hlib1, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, _, hinvc, haccf, r_nif, r_aif, r_nif', r_aif', r_lkf, r_lkf', haI_le, haI_sum, hni_eq,
      hni_lt, hzs, hint, hdiff, _, hpres, hfp, hspp, ⟨hnhl, -⟩⟩, dw4, sb4, soff4, hargs4, hstrm4, hwin4, heff⟩,
    stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, _, hflds5⟩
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
  have enI : nIf = nI := Option.some.inj (r_nif.symm.trans r_ni)
  have eaI : aIf = aI := Option.some.inj (r_aif.symm.trans r_ai)
  subst nIf aIf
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
  have key : deflateEmitTuple prog.tags m1 dw aIf' flush.toInt =
      deflateEmitTuple prog.tags m dw aI flush.toInt := by
    unfold deflateEmitTuple
    simp only [hN "match_available" (by simp), hN "sym_next" (by simp), hN "pending" (by simp),
      hI "level" (by simp), hI "status" (by simp), hI "wrap" (by simp), hI "last_flush" (by simp),
      r_lkf, r_lkf', hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  have hS : ∀ b, (b = sb ∨ b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS : FramePreserved m m1 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfp.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfp.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  have ao1 : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
    unfold readNatField? at r_ao ⊢; rw [hzs "avail_out" (by simp)]; exact r_ao
  have no1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (hzs "next_out" (by simp)).trans r_no
  refine ⟨⟨hlib1, flush, sb, soff, dw, nI, nIf', nO, nO, aI, aIf', aO, aO, rfl, hinv, hinvS1, haccf,
    hzs "msg" (by simp), r_ni, r_ai, r_no, r_ao, r_nif', r_aif', no1, ao1, haI_le, Nat.le_refl _,
    hni_eq, hni_lt, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), Or.inr ⟨key, rfl⟩,
    fun fld hm => hint fld ?_, hpres,
    ⟨hspp.1, fun b blk hb hk =>
      ⟨fun hn => (hspp.2 b blk hb hk).1 (fun h => hn (Or.inl h)), (hspp.2 b blk hb hk).2⟩⟩,
    localEffect_tighten_gen heff hfpS⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  -- `DeflateFastPre2` at `m1`
  have hwr2 : aO = 0 ∨ Writable m1 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    have hob1 : m1.blocks ob = m.blocks ob := hfpS.1 ob (by simp [hob]) (by
      rintro (h | h | ⟨h, _⟩)
      · exact hob_n (Or.inr h)
      · exact hob_n (Or.inl h)
      · omega)
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob1.trans hob, hoperm, hoin⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨sblk', hsblk', hsz', hal', hperm', _, hbase'⟩ := hpres.1 sblk hsblk
  have hrd : ∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
      "pending_buf_size", "last_flush", "match_available", "level", "strategy",
      "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
      "bi_valid", "bi_used"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := hint
  obtain ⟨⟨ti, hti'⟩, ⟨to_, hto'⟩, _, ⟨dt, hdt'⟩⟩ : StreamAccumulatorsInit prog.tags m1 (.ptr sb soff) := by
    refine haccf ⟨hti, hto, hinv.1.2.2.2.2.2.2.1, ?_⟩
    rcases hlvl_or with ⟨l, hl, hl0⟩ | hdt
    · rw [hl] at hlvl; cases hlvl; omega
    · exact hdt
  refine ⟨⟨⟨hlib1, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nIf', nO, aIf', aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk', rfl, hsblk', hperm'.trans hsperm, ?_, ?_⟩, hinvS1,
      ?_, ⟨ti, hti'⟩, ⟨to_, hto'⟩, Or.inr ⟨dt, hdt'⟩, (hrd "pending_out" (by simp)).trans hpo,
      (hN "pending" (by simp)).trans hpend, hsb, hfresh, hm0sb, hsberr, r_nif', r_aif', no1, ao1, haO,
      hwr2, hdisj, ?_⟩,
    .ptr dw.stBid 0, flush, lvl, rfl, (hI "level" (by simp)).trans hlvl, hlvl0,
    (hI "match_available" (by simp)).trans hma⟩, dw.stBid, flush, rfl, ?_⟩
  · simp only [Mem.inBounds, hsz'] at hsin ⊢; exact hsin
  · simp only [Mem.isAligned, hbase'] at hsal ⊢; exact hsal
  · obtain ⟨st, h1, h2⟩ := hstatus
    exact ⟨st, (hI "status" (by simp)).trans h1, h2⟩
  · by_cases hz : aIf' = 0
    · exact Or.inl hz
    · right
      rcases hin_or with h0 | ⟨hrd0, hdI, hne⟩
      · omega
      · by_cases hle : aIf' = aI
        · rw [hni_eq hle, hle]
          refine ⟨?_, hdI, hne⟩
          rcases hrd0 with ⟨ib, ioff, iblk, rfl, hib, hiin, hiby⟩
          have hib_n := hdI ib rfl
          have hib1 : m1.blocks ib = m.blocks ib := hfpS.1 ib (by simp [hib]) (by
            rintro (h | h | ⟨h, _⟩)
            · exact hib_n (Or.inr h)
            · exact hib_n (Or.inl h)
            · omega)
          exact ⟨ib, ioff, iblk, rfl, hib1.trans hib, hiin, hiby⟩
        · obtain ⟨ib, ioff, g1, g2, g3⟩ := hni_lt (by omega)
          subst g1
          refine ⟨g3.resolve_left hz, fun b hb => ?_, ?_⟩
          · rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
            exact hdI _ rfl
          · rw [g2]
            obtain ⟨_, _, iblk, hpi, _, hiin, _⟩ := hrd0
            simp only [Val.ptr.injEq] at hpi; obtain ⟨rfl, rfl⟩ := hpi
            obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hiin
            have hlimI := iblk.sizeLt; rw [ptrDiffLimit_val] at hlimI
            have hti : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aIf' : Int)))).toInt =
                ioff.toInt + ((aI : Int) - (aIf' : Int)) :=
              int64_ofInt_toInt (by omega) (by omega)
            exact (by
              cases hnOv : nO with
              | ptr ob oo =>
                rw [hnOv] at hne
                exact separatedSlices_subranges' hne (by rw [hti]; omega) (by rw [hti]; omega) (Int.le_refl _) (Int.le_refl _)
              | _ => simp [SeparatedSlices])
  · -- `DeflateBlockLoopExtra` at `m1`
    have hse := hflds5 "sym_end" (by simp)
    have hseN : ∀ x, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_end" = some x →
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some x := by
      intro x h; unfold readNatField? at h ⊢; rw [← hse]; exact h
    obtain ⟨⟨lf, hlf, hlf2⟩, hx2, hx3, hx4, hx5⟩ := hx
    have hpN : ∀ fld, fld ∈ (["prev_length", "match_length"] : List String) →
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hm => by
      unfold readNatField?; rw [hflds5 fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> simp)]
    refine ⟨⟨lf, (hI "last_flush" (by simp)).trans hlf, hlf2⟩, fun sn se h1 h2 => ?_,
      fun ss bs sn se h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hI "bi_valid" (by simp)).symm.trans hb),
      fun sn ss bs ma pl st lf' h1 h2 h3 h4 h5 h7 h8 => ?_⟩
    rotate_left 2
    · rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
      obtain ⟨str1, bks1, k1, k2, k3⟩ := hdiff ssS bsS q5 q1
      have e1 : str1 = ss := Option.some.inj (k1.symm.trans h2)
      have e2 : bks1 = bs := Option.some.inj (k2.symm.trans h3)
      subst e1 e2
      obtain ⟨x0, xle, x5, x6, x7, x8, x9, x10⟩ := hx5 sn ssS bsS ma pl st lf'
        ((hN "sym_next" (by simp)).symm.trans h1) q5 q1 ((hI "match_available" (by simp)).symm.trans h4)
        ((hpN "prev_length" (by simp)).symm.trans h5)
        ((hI "status" (by simp)).symm.trans h7) ((hI "last_flush" (by simp)).symm.trans h8)
      exact ⟨x0, by omega, fun h => by have := x5 h; omega, fun h => by have := x6 h; omega, x7, x8,
        fun q1 q2 ml hm => x9 q1 q2 ml ((hpN "match_length" (by simp)).symm.trans hm), x10⟩
    · exact hx2 sn se ((hN "sym_next" (by simp)).symm.trans h1) (hseN se h2)
    · -- `strstart - block_start` is preserved
      rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
      obtain ⟨str1, bks1, k1, k2, k3⟩ := hdiff ssS bsS q5 q1
      have e1 : str1 = ss := Option.some.inj (k1.symm.trans h1)
      have e2 : bks1 = bs := Option.some.inj (k2.symm.trans h2)
      subst e1 e2
      obtain ⟨ma, hm, hm0, hm1, this⟩ := hx3 ssS bsS sn se q5 q1 ((hN "sym_next" (by simp)).symm.trans h3) (hseN se h4)
      exact ⟨ma, (hI "match_available" (by simp)).trans hm, hm0, hm1, by omega⟩

end Zlib.Proof
