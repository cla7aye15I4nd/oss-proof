import Zlib.Proof.DeflateBlocksHuffTailGlue

/-!
# `Z_FINISH` with an empty symbol buffer (`Zlib.Proof.DeflateBlocksFinishW`)

`FLUSH_BLOCK(s, 1)` with `sym_next = 0` is not a `DeflateBlockStep` (the emit tuple does not drop while
output is written), but it satisfies the weak progress `DeflateBlockStepW`, which suffices before the
`finish_started` / `finish_done` returns.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- A non-returning step with only the weak progress needed before a `finish_*` return. -/
def DeflateBlockStepW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (m' : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m' os ∧
  ∃ flush sb soff dw nI nI' nO nO' aI aI' aO aO',
    args = [.ptr dw.stBid 0, .int .i32 flush] ∧
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "msg" =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nI' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nO' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧
    aI' ≤ aI ∧ aO' ≤ aO ∧
    (aI' = aI → nI' = nI) ∧
    (aI' < aI → ∃ ib ioff, nI = .ptr ib ioff ∧
      nI' = .ptr ib (Int64.ofInt (ioff.toInt + (aI - aI'))) ∧ (aI' = 0 ∨ Readable m' nI' aI')) ∧
    (aO' = aO → nO' = nO) ∧
    (aO' < aO → ∃ ob ooff, nO = .ptr ob ooff ∧
      nO' = .ptr ob (Int64.ofInt (ooff.toInt + (aO - aO'))) ∧
      Readable m' nO (aO - aO') ∧ PreservesOutsideRange m m' ob ooff aO ∧
      (aO' = 0 ∨ Writable m' nO' aO')) ∧
    ((deflateEmitTuple prog.tags m' dw aI' flush.toInt).1 < (deflateEmitTuple prog.tags m dw aI flush.toInt).1 ∨
      ((deflateEmitTuple prog.tags m' dw aI' flush.toInt).1 = (deflateEmitTuple prog.tags m dw aI flush.toInt).1 ∧
        (deflateEmitTuple prog.tags m' dw aI' flush.toInt).2.1 ≤ (deflateEmitTuple prog.tags m dw aI flush.toInt).2.1)) ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (aO' < aO ∧ PtrBlock nO = some b)) ∧
    LocalEffect m m' os os [] (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b))
      (fun _ => False) (fun _ => False)

theorem deflateBlockPost_of_stepW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os args)
    (hst : DeflateBlockStepW prog gEnv m0 os0 m os args m1)
    (hrr : rv = .int .u32 2 ∨ rv = .int .u32 3)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m1 os args rv m2 os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hpo, dbM3_hx⟩ := hpo
  refine ⟨?_, dbM3_hx⟩
  rcases hst with ⟨_, flush, sb, soff, dw, nI, nI1, nO, nO1, aI, aI1, aO, aO1, hargs, hinv0, hinv1, haccS,
    hmsgS, s_ni, s_ai, s_no, s_ao, s_ni1, s_ai1, s_no1, s_ao1, haIS, haOS, hniS_eq, hniS_lt, hnoS_eq, hnoS_lt,
    hprogS, hfldS, hpresS, hsppS, heffS⟩
  subst hargs
  rcases hp with ⟨⟨_, sPp, flp, strmPp, sbp, soffp, dwp, nIp, nOp, aIp, aOp, hargsp, hspp_, hstrmp, _, _,
      _, hinvp, _, _, _, _, _, _, _, _, _, _, r_nip, r_aip, r_nop, r_aop, _, hwrp, hdisjOp, hin_orp⟩, _⟩
  subst hspp_ hstrmp
  have ep : dwp.stBid = dw.stBid := by
    have := (List.cons.inj hargsp).1; injection this with e; exact e.symm
  have hdwp : dwp = dw := deflateWitness_eq_of_inv hinvp hinv0 ep
  subst dwp
  have hstrm0 := hinv0.1.2.2.2.2.2.2.2.1
  have es := hinvp.1.2.2.2.2.2.2.2.1.symm.trans hstrm0
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sbp soffp
  have e1 : nIp = nI := Option.some.inj (r_nip.symm.trans s_ni)
  have e2 : aIp = aI := Option.some.inj (r_aip.symm.trans s_ai)
  have e3 : nOp = nO := Option.some.inj (r_nop.symm.trans s_no)
  have e4 : aOp = aO := Option.some.inj (r_aop.symm.trans s_ao)
  subst nIp aIp nOp aOp
  rcases hpo with ⟨⟨hos, hlib2, sP', fl', stP', sb', soff', dw', nI1', nI2, nO1', nO2, aI1', aI2, aO1', aO2,
      look2, mav2, pend2, r, hargs2, hsp2, hst2, hret, hr, hinv1', hinv2, hacc2, hmsg2, r_ni1, r_ai1, r_no1,
      r_ao1, r_ni2, r_ai2, r_no2, r_ao2, r_lk2, r_mav2, r_pd2, haI2, haO2, hni2_eq, hni2_lt, hno2_eq, hno2_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds2, hpres2, hfp2, hspp2, _, hslk2⟩, fz⟩
  subst hsp2 hst2
  subst os'
  have hA : dw.stBid = dw'.stBid ∧ flush = fl' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs2
    exact hargs2
  obtain ⟨hA1, hA2⟩ := hA
  subst fl'
  have hdw' : dw = dw' := deflateWitness_eq_of_inv hinv1 hinv1' hA1
  subst dw'
  have es' := hinv1.1.2.2.2.2.2.2.2.1.symm.trans hinv1'.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es'
  obtain ⟨es1', es2'⟩ := es'
  subst sb' soff'
  have f1 : nI1' = nI1 := Option.some.inj (r_ni1.symm.trans s_ni1)
  have f2 : aI1' = aI1 := Option.some.inj (r_ai1.symm.trans s_ai1)
  have f3 : nO1' = nO1 := Option.some.inj (r_no1.symm.trans s_no1)
  have f4 : aO1' = aO1 := Option.some.inj (r_ao1.symm.trans s_ao1)
  subst nI1' aI1' nO1' aO1'
  rcases fz with ⟨_, _, _, _, _, _, mr2, mb2, _, _, _, _, _, heff2, _⟩
  have heff2' := localEffect_tighten_gen heff2 hfp2
  -- the output buffer
  obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwrp
  subst hnOeq
  have hob_n := hdisjOp ob rfl
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
  obtain ⟨ho0, hosz⟩ := inBounds_iff.mp hoin
  have hlimO := oblk.sizeLt; rw [ptrDiffLimit_val] at hlimO
  have hnO1blk : ∀ b, PtrBlock nO1 = some b → b = ob := by
    intro b hb
    by_cases h10 : aO1 = aO
    · rw [hnoS_eq h10] at hb; simp only [PtrBlock, Option.some.injEq] at hb; exact hb.symm
    · obtain ⟨ob1, ooff1, g1, g2, _⟩ := hnoS_lt (by omega)
      rw [g2] at hb; simp only [PtrBlock, Option.some.injEq] at hb
      simp only [Val.ptr.injEq] at g1
      rw [← hb]; exact g1.1.symm
  have hob_isS : (m.blocks ob).isSome = true := by simp [hob]
  have hm1ob_of : aO1 = aO → m1.blocks ob = m.blocks ob := fun h10 =>
    heffS.2.2.1 ob hob_isS (touchesBlock_nil _) (by
      rintro (h | h | ⟨h, _⟩)
      · exact hob_n.2 h
      · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        · exact hob_n.1.1 h
        · exact hob_n.1.2.1 h
        · exact hob_n.1.2.2.1 h
        · exact hob_n.1.2.2.2.1 h
        · exact hob_n.1.2.2.2.2 h
      · omega) id
  have hm2ob_of : aO2 = aO1 → (m1.blocks ob).isSome = true → m2.blocks ob = m1.blocks ob := fun h21 hs =>
    hfp2.1 ob hs (by
      rintro (h | h | ⟨h, _⟩)
      · exact hob_n.2 h
      · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        · exact hob_n.1.1 h
        · exact hob_n.1.2.1 h
        · exact hob_n.1.2.2.1 h
        · exact hob_n.1.2.2.2.1 h
        · exact hob_n.1.2.2.2.2 h
      · omega)
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO ∧ PtrBlock (.ptr ob ooff) = some b)
  have hs1 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO1 < aO ∧ PtrBlock (.ptr ob ooff) = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have hs2 : ∀ b, (b = sb ∨ b ∈ dw.ownedList ∨ (aO2 < aO1 ∧ PtrBlock nO1 = some b)) → S b := by
    rintro b (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rw [hnO1blk b h2]; rfl
  have heffAll : LocalEffect m m2 os os [] S (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heffS heff2' (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      hs1 hs2
  refine ⟨⟨rfl, hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nI2, .ptr ob ooff, nO2,
    aI, aI2, aO, aO2, look2, mav2, pend2, r, rfl, rfl, rfl, hret, hr, hinv0, hinv2,
    fun h => hacc2 (haccS h), hmsg2.trans hmsgS, s_ni, s_ai, s_no, s_ao, r_ni2, r_ai2, r_no2, r_ao2,
    r_lk2, r_mav2, r_pd2, by omega, by omega,
    fun h => (hni2_eq (by omega)).trans (hniS_eq (by omega)), fun h => ?_,
    fun h => (hno2_eq (by omega)).trans (hnoS_eq (by omega)), fun h => ?_,
    hr13, hr1, hr2, hr23, hr0, fun h1 h2 => ?_, fun fld hm => (hflds2 fld hm).trans (hfldS fld hm),
    hpresS.trans hpres2,
    LocalEffect.to_framePreserved heffAll (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id),
    stackPost_trans_bl hsppS hspp2 (fun b hb => ?_) (fun b hb => ?_),
    LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim), hslk2⟩,
    dw, sb, soff, .ptr ob ooff, aO, aO2, [], S, rfl, hstrm0, s_no, s_ao, r_ao2, heffAll,
    fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) id⟩
  · -- input advance
    obtain ⟨⟨ib, ioff, iblk, hnIeq, hib, hiin, _⟩, hdisjI, hneIO⟩ := hin_orp.resolve_left (by omega)
    subst hnIeq
    have hib_n := hdisjI ib rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
    obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hiin
    have hlimI := iblk.sizeLt; rw [ptrDiffLimit_val] at hlimI
    have hnI1 : nI1 = .ptr ib (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))) := by
      by_cases h10 : aI1 = aI
      · rw [hniS_eq h10, h10, Int.sub_self, Int.add_zero, int64_ofInt_toInt_self]
      · obtain ⟨ib1, ioff1, g1, g2, _⟩ := hniS_lt (by omega)
        simp only [Val.ptr.injEq] at g1
        obtain ⟨rfl, rfl⟩ := g1
        exact g2
    have hRI : (Int64.ofInt (ioff.toInt + ((aI : Int) - (aI1 : Int)))).toInt = ioff.toInt + ((aI : Int) - (aI1 : Int)) :=
      int64_ofInt_toInt (by omega) (by omega)
    by_cases h21 : aI2 = aI1
    · refine ⟨ib, ioff, rfl, by rw [hni2_eq h21, hnI1, h21], ?_⟩
      by_cases hz : aI2 = 0
      · exact Or.inl hz
      · right
        obtain ⟨ib1, ioff1, g1, g2, g3⟩ := hniS_lt (by omega)
        have hr1 := g3.resolve_left (by omega)
        rw [hni2_eq h21, h21]
        refine readable_congr_dr (fun b hb => ?_) hr1
        rw [hnI1] at hb; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
        have hs1' : (m1.blocks ib).isSome = true := by
          rcases hr1 with ⟨_, _, blk, hp1, hb1, _⟩; rw [hnI1] at hp1
          simp only [Val.ptr.injEq] at hp1; rw [← hp1.1] at hb1; simp [hb1]
        refine hfp2.1 ib hs1' ?_
        rintro (h | h | ⟨_, h⟩)
        · exact hib_n.2 h
        · simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h
          · exact hib_n.1.1 h
          · exact hib_n.1.2.1 h
          · exact hib_n.1.2.2.1 h
          · exact hib_n.1.2.2.2.1 h
          · exact hib_n.1.2.2.2.2 h
        · exact hneIO (by rw [hnO1blk _ h]; rfl)
    · obtain ⟨ib2, ioff2, g1, g2, g3⟩ := hni2_lt (by omega)
      rw [hnI1] at g1
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ib, ioff, rfl, ?_, g3⟩
      rw [g2, hRI]
      congr 2
      omega
  · -- output advance
    have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO →
        (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d :=
      fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
    by_cases h10 : aO1 = aO
    · have hnO1' : nO1 = .ptr ob ooff := hnoS_eq h10
      subst hnO1'
      obtain ⟨ob2, ooff2, g1, g2, g3, g4, g5⟩ := hno2_lt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      refine ⟨ob, ooff, rfl, by rw [g2, h10], by rw [h10] at g3; exact g3, ?_, g5⟩
      exact (PreservesOutsideRange.of_blocks_eq (hm1ob_of h10)).trans (h10 ▸ g4)
    · obtain ⟨ob1, ooff1, g1, g2, g3, g4, g5⟩ := hnoS_lt (by omega)
      simp only [Val.ptr.injEq] at g1
      obtain ⟨rfl, rfl⟩ := g1
      by_cases h21 : aO2 = aO1
      · have hs1' : (m1.blocks ob).isSome = true := by
          obtain ⟨blk1, hb1, _⟩ := g4.1 oblk hob; simp [hb1]
        have hm2ob := hm2ob_of h21 hs1'
        refine ⟨ob, ooff, rfl, by rw [hno2_eq h21, g2, h21], ?_, ?_, ?_⟩
        · rw [h21]; exact readable_congr_dr (fun b hb => by cases hb; exact hm2ob) g3
        · exact g4.trans (PreservesOutsideRange.of_blocks_eq hm2ob)
        · rcases g5 with h0 | hw
          · exact Or.inl (by omega)
          · right; rw [hno2_eq h21, h21]
            exact writable_congr_dr (fun b hb => by rw [g2] at hb; cases hb; exact hm2ob) hw
      · obtain ⟨ob2, ooff2, k1, k2, k3, k4, k5⟩ := hno2_lt (by omega)
        rw [g2] at k1
        simp only [Val.ptr.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rw [g2] at k3
        have hR1 := hRO ((aO : Int) - (aO1 : Int)) (by omega) (by omega)
        refine ⟨ob, ooff, rfl, ?_, ?_, ?_, k5⟩
        · rw [k2, hR1]; congr 2; omega
        · have hr1 : Readable m2 (.ptr ob ooff) (aO - aO1) :=
            readable_of_pres_bl g3 k4 (by rw [hR1]; omega)
          have k3' : Readable m2 (.ptr ob (Int64.ofInt (ooff.toInt + ((aO - aO1 : Nat) : Int)))) (aO1 - aO2) := by
            rw [show ((aO - aO1 : Nat) : Int) = (aO : Int) - (aO1 : Int) by omega]; exact k3
          have := readable_concat_bl hr1 k3'
          rwa [show aO - aO1 + (aO1 - aO2) = aO - aO2 by omega] at this
        · exact g4.trans (pres_widen_bl k4 (by rw [hR1]; omega) (by rw [hR1]; omega))
  · -- emit tuple
    have hp2 := htup h1 h2
    dsimp only at hp2 ⊢
    obtain ⟨c1, c2, c3⟩ := hp2
    have hr23' : r.toInt = 2 ∨ r.toInt = 3 := by
      rw [hret] at hrr
      simp only [Val.int.injEq, heq_eq_eq, true_and] at hrr
      rcases hrr with rfl | rfl <;> decide
    refine ⟨by rcases c1 with c | ⟨c, c'⟩ <;> rcases hprogS with d | ⟨d, d'⟩ <;> omega,
      fun h0 => absurd h0 (by omega), fun heq hr13' => c3 (by omega) hr13'⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hnO1blk _ h2]; rfl


theorem flushBlock_wstep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (hfpp : FrozenFlushPendingPost prog gEnv m0 os0 m2 os [.ptr sb soff] .void m3 os) :
    DeflateBlockStepW prog gEnv m0 os0 me os [.ptr stBid 0, .int .i32 flush] m3 := by
  rcases hp with ⟨⟨_, sPtr, flush', strmPtr, sbp, soffp, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, _, _, _, _, _, _, hsb, _, _, _, r_ni, r_ai, r_no, r_ao, _, hwr, hdisj, _⟩,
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
  obtain ⟨ob, ooff, oblk, hnOeq, hob, _, hoin⟩ := hwr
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
  -- the composed footprint
  let S : BlockId → Prop := fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO3 < aO ∧ PtrBlock (.ptr ob ooff) = some b)
  have L1 := localEffect_tighten_gen heff1 hfp1
  have L3 := localEffect_tighten_gen heff3 hfp3
  have hlenE : ∀ b, (min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO > 0 ∧
      PtrBlock (.ptr ob ooff) = some b) → aO3 < aO ∧ PtrBlock (.ptr ob ooff) = some b :=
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
  have hRO : ∀ d : Int, 0 ≤ d → d ≤ aO → (Int64.ofInt (ooff.toInt + d)).toInt = ooff.toInt + d := by
    obtain ⟨h0, hsz⟩ := inBounds_iff.mp hoin
    have hlim := oblk.sizeLt; rw [ptrDiffLimit_val] at hlim
    exact fun d hd0 hd => int64_ofInt_toInt (by omega) (by omega)
  have key1 : (deflateEmitTuple prog.tags m3 dw aI flush.toInt).1 =
      (deflateEmitTuple prog.tags me dw aI flush.toInt).1 := by
    simp only [deflateEmitTuple, hFN "lookahead" (by simp), hFN "match_available" (by simp),
      hFI "level" (by simp), hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have key2 : (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.1 = 0 := by
    simp only [deflateEmitTuple, hsn3, Option.getD_some]
  have key3 : (deflateEmitTuple prog.tags me dw aI flush.toInt).2.1 = sn := by
    simp only [deflateEmitTuple, hsn, Option.getD_some]
  refine ⟨hlib3, flush, sb, soff, dw, nI, nI, .ptr ob ooff, nO3, aI, aI, aO, aO3, rfl, hinv, hinv3b,
    fun h => hacc3 ((hacc1 h).congr_block hsb2), hZ "msg" (by simp), r_ni, r_ai, r_no, r_ao,
    (hZ "next_in" (by simp)).trans r_ni, by unfold readNatField? at r_ai ⊢; rw [hZ "avail_in" (by simp)]; exact r_ai,
    r_no3, r_ao3, Nat.le_refl _, by omega, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
    fun h => hlen0 (by omega), fun h => ?_, Or.inr ⟨key1, by rw [key2, key3]; exact Nat.zero_le _⟩,
    fun fld hm => ?_,
    (hpres1.trans (PreservesOutsideRange.of_blocks_eq hsb2)).trans hpres3,
    stackPost_trans_bl (stackPost_trans_bl hspp1 hspp12 (fun b h => h) (fun b h => h.elim)) hspp3
      (fun b h => Or.inl h) (fun b h => h.elim Or.inl (fun h' => Or.inr (hlenE b h'))), Lall⟩
  · obtain ⟨ob', ooff', g1, g2, g3, g4, g5⟩ := hlenpos (by omega)
    simp only [Val.ptr.injEq] at g1
    obtain ⟨rfl, rfl⟩ := g1
    have hlen : ((min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO : Nat) : Int) =
        (aO : Int) - (aO3 : Int) := by omega
    have hlenN : aO - aO3 = min (pd2 + (if bv2 = 16 then 2 else if 8 ≤ bv2 then 1 else 0)) aO := by omega
    refine ⟨ob, ooff, rfl, by rw [g2, hlen], by rw [hlenN]; exact g3, ?_, g5⟩
    exact (PreservesOutsideRange.of_blocks_eq (hob2.trans hob1)).trans g4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hF _ (by decide) (by decide) (by decide)

theorem dbN2_flushBlockObl_of_fastPreW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {lastV : Int} {sn : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg1 : r.lookup "_tr_flush_block" = none) (hreg2 : r.lookup "flush_pending" = none)
    (hreg3 : r.lookup "need_more" = none) (hreg4 : r.lookup "finish_started" = none)
    (hlast : lastV = 0 ∨ lastV = 1)
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hsn : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hlf : dbA2_LF prog.tags m stBid)
    (hN : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      DeflateFastPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" =
        readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      dbN2_Fin prog.tags m3 stBid →
      K.normal { regs := r, stack := [], mem := m3, os := os })
    (hR0 : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 0 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.onReturn (.int .u32 0) m3 os)
    (hR2 : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → dbN2_Fin prog.tags m3 stBid → K.onReturn (.int .u32 2) m3 os)
    (hN0 : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some 0 →
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_out" =
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_buf" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      (∀ fld, fld ∈ (["lookahead", "match_available", "level"] : List String) →
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → dbN2_Fin prog.tags m3 stBid → K.normal { regs := r, stack := [], mem := m3, os := os }) :
    FlushBlockObl prog gEnv m0 os0 K r m os stBid lastV := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hp0 := hp
  rcases hp0 with ⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, _, _, _, r_ni, r_ai, r_no, r_ao, _, hwr,
      hdisj, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩
  subst hsp hstrmp
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  have hdt : ∃ dt, readIntField? prog.tags m (.ptr sb soff) "z_stream_s" "data_type" = some dt := by
    rcases hlvl_or with ⟨l, hl, hl0⟩ | hd
    · rw [hlvl, Option.some.injEq] at hl; omega
    · exact hd
  have hacc : StreamAccumulatorsInit prog.tags m (.ptr sb soff) :=
    ⟨hti, hto, hinv.1.2.2.2.2.2.2.1, hdt⟩
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wb] at hwb'; cases hwb'
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
  refine ⟨hs_r, hreg1, hreg2, hreg3, hreg4, hlast, dw.winBid, bsS, ssS, q1, by omega, by omega, w10, q5,
    ⟨wblk, wb, fun _ => by omega⟩, fun bufPtr sl hbuf hsl => ?_⟩
  have hlastBV : (BitVec.ofInt 32 lastV).toInt = 0 ∨ (BitVec.ofInt 32 lastV).toInt = 1 := by
    rcases hlast with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  refine ⟨flushBlock_trFlushBlockPre hlib hinv htc hsb hstatus hlvl hlvl0 hdt hpo hpend q5 q1 hsl hbuf hlastBV,
    fun m1 os1 hpost => ?_⟩
  have hos1 : os1 = os := hpost.1.2.1
  subst os1
  have hpost' := hpost
  rcases hpost' with ⟨⟨_, _, hlib1, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _⟩
  subst hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  have hdw1 : dw = dw1 := deflateWitness_eq_of_inv hinv hinv1a ed1
  subst dw1
  have es1' := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv1a.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es1'
  obtain ⟨es11, es12⟩ := es1'
  subst sb1 soff1
  obtain ⟨sblk1, hsb1, hk1, hrw1, hsz1, hal1⟩ := hinv1b.1.2.1
  have hba1 : sblk1.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb1 (DeflateStateInvCore.to_structAt_empty h hinv1b.1).toTypedCell
  have hI1 : ∀ fld, fld ∈ (["level", "last_flush", "match_available", "strstart"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact hint1 _ (by decide)
  have hss1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hI1 _ (by simp)]; exact q5
  refine ⟨sblk1, sb, soff, hsb1, hrw1, hsz1, hba1, hss1, fun m2 hbm hrd => ?_⟩
  have hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm.readField?_unchanged hok hcs hsb1 (blockStart_field_untouched hf)
  have hstrm2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    (hrf2 "strm" (by decide)).trans ((hint1 "strm" (by decide)).trans hstrm)
  have hbs2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) :=
    readIntField?_of_readVal_i64_fb (fd := ⟨"block_start", 152, .int .i64, 8, 8⟩) hok rfl rfl hrd
      (by omega) (by omega)
  have hrv2 : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off h1 h2 ty => hbm.readVal_nat_unchanged hsb1 (by omega) (fun j _ hP => by omega)
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbm.blkRel sblk1 hsb1
  have hst2 : HeapRwBlock m2 dw.stBid 5968 8 :=
    ⟨s2, hs2, hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.1.trans hrw1, by rw [hmeta2.1]; exact hsz1,
      by rw [hmeta2.2.1]; exact hal1⟩
  have hI1i : ∀ fld, fld ∈ (["level", "last_flush", "match_available", "strstart"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hI1 fld hm]
  have hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw :=
    deflateStateInv_setBlockStart hinv1b (hbm.otherEq sb hsb'.1) (hbm.otherEq _ (fun e => hnd.1.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.1 e.symm)) (hbm.otherEq _ (fun e => hnd.1.2.2.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf2 hrv2 hss1 hbs2
      ((hI1i _ (by simp)).trans hma) ((hI1i _ (by simp)).trans hlvl) hlvl0
      (by obtain ⟨⟨lf, hlf1, hlf2⟩, _⟩ := hlf; exact ⟨lf, (hI1i _ (by simp)).trans hlf1, hlf2⟩)
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := hbm.libGlobalsOk hsb1 hk1 hlib1
  have hfpre := flushBlock_flushPendingPre2 hinv htc hsb hacc r_no r_ao (Or.inr ⟨hwr, hdisj⟩) hpost hlib2 hinv2
    (fun b hb => hbm.otherEq b hb) hrf2
  refine ⟨hstrm2, hfpre, fun rv m3 os3 hfpp => ?_⟩
  have hos3 : os3 = os := hfpp.1.2.1
  subst os3
  have hrv3 : rv = .void := hfpp.1.1
  subst hrv3
  have heff12 : LocalEffect m1 m2 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
    hbm.to_localEffect hsb1
  have hinv2' : ∀ dw' : DeflateWitness, dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw' →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw' := by
    intro dw' hst' hinv'
    have := deflateWitness_eq_of_inv hinv1b hinv' hst'.symm
    subst this; exact hinv2
  have hstep := flushBlock_wstep hp hstrm hsn hpost heff12 hrf2 hinv2' hfpp
  have hfpp' := hfpp
  rcases hfpp' with ⟨⟨_, _, hlib3, strmP3, sb3, soff3, dw3, nO2, nO3, aO2, aO3, pd2, pd3, bv2, bv3, hargs3,
    hstrm3, hinv3a, hinv3b, hacc3, hzs3, hint3, r_no2, r_ao2, r_no3, r_ao3, _, r_pd3, _, _, _, _, hrest⟩, -⟩
  have e3 : strmP3 = .ptr sb soff := (List.cons.inj hargs3).1.symm
  subst e3
  simp only [Val.ptr.injEq] at hstrm3
  obtain ⟨e31, e32⟩ := hstrm3
  subst sb3 soff3
  have ed3 : dw.stBid = dw3.stBid := by
    have h1 := hinv2.1.2.2.1; have h2 := hinv3a.1.2.2.1
    rw [h1] at h2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at h2; exact h2
  have hdw3 : dw = dw3 := deflateWitness_eq_of_inv hinv2 hinv3a ed3
  subst dw3
  have hlk3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" := by
    unfold readNatField?
    rw [hint3 "lookahead" (by decide), hrf2 "lookahead" (by decide), hint1 "lookahead" (by decide)]
  obtain ⟨_, _, _, pdS, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd, _⟩ :=
    hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨wrS, rwr, _⟩ := hinv3b.1.2.2.2.2.2.2.2.2.2.1
  have hpd3 := readField?_int_exists_fb (k := .u64) hok rfl (by deflate_schema_field_tac) rfl
    (readField?_some_of_nat_fb rpd).choose_spec
  have hwr3 := readField?_int_exists_fb (k := .i32) hok rfl (by deflate_schema_field_tac) rfl
    (readField?_some_of_int_fb rwr).choose_spec
  have hslk3 : ∀ dw' : DeflateWitness, dw'.stBid = dw.stBid → dbN1_RestSlackO prog.tags m3 dw' := by
    intro dw' he
    obtain ⟨hX, lv, hlv, hlv0⟩ := dbD1_flushBlock_extra hp hstrm hsn hpost heff12 hrf2 hinv2' hfpp q5 hbs2 hlf r_ao3
    exact dbD1_slack_of_extra hX he hlv hlv0
  have hfin3 : dbN2_Fin prog.tags m3 dw.stBid := by
    refine ⟨?_, ?_, ?_⟩
    · have hmaI : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
        have hma' := hma
        unfold readIntField? at hma' ⊢
        rw [hint3 "match_available" (by decide), hrf2 "match_available" (by decide),
          hint1 "match_available" (by decide)]; exact hma'
      exact readNatField?_of_readIntField?_nonneg hmaI (by omega)
    · have hsn1' := hsn1
      unfold readNatField? at hsn1' ⊢
      rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1'
    · have hb3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) := by
        have hbs2' := hbs2
        unfold readIntField? at hbs2' ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2'
      have hs3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
        have hss1' := hss1
        unfold readNatField? at hss1' ⊢; rw [hint3 "strstart" (by decide), hrf2 "strstart" (by decide)]; exact hss1'
      rw [hb3, hs3]; rfl
  refine ⟨aO3, hinv3b.1.2.2.2.2.2.2.2.1, r_ao3, hpd3, hwr3, fun hpos => ?_, fun h0 hl pdv hpdv hpd0 => ?_,
    fun h0 hl => hR0 m3 hstep ⟨sb, soff, hinv3b.1.2.2.2.2.2.2.2.1, h0 ▸ r_ao3⟩ hl hslk3,
    fun h0 hl => hR2 m3 hstep ⟨sb, soff, hinv3b.1.2.2.2.2.2.2.2.1, h0 ▸ r_ao3⟩ hl hslk3 hfin3⟩
  · refine hN m3 hstep (flushBlock_pre2 hp hstrm hsn hpost heff12 hrf2 hinv2' hfpp q5 hbs2 hlf r_ao3 hpos) hlk3 ?_ hfin3
    unfold readNatField? at hsn1 ⊢
    rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
  · have hpdN : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
      unfold readNatField?; rw [hpdv]
      simp only [IntKind.signed]
      first | exact congrArg some hpd0 | simp [hpd0] | (simp; exact hpd0)
    have e0 : pd3 = 0 := Option.some.inj (r_pd3.symm.trans hpdN)
    dsimp only at hrest
    obtain ⟨_, _, hpo3, _⟩ := hrest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb, _⟩ := hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine hN0 m3 hstep ⟨sb, soff, hinv3b.1.2.2.2.2.2.2.2.1, h0 ▸ r_ao3⟩ hl hpdN ((hpo3 e0).trans rpb.symm) ?_ ?_ hslk3 hfin3
    · unfold readNatField? at hsn1 ⊢
      rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
    · intro fld hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        exact (hint3 _ (by decide)).trans ((hrf2 _ (by decide)).trans (hint1 _ (by decide)))

theorem flushBlockObl_of_fastPreW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {lastV : Int} {sn : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg1 : r.lookup "_tr_flush_block" = none) (hreg2 : r.lookup "flush_pending" = none)
    (hreg3 : r.lookup "need_more" = none) (hreg4 : r.lookup "finish_started" = none)
    (hlast : lastV = 0 ∨ lastV = 1)
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hsn : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hlf : dbA2_LF prog.tags m stBid)
    (hN : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      DeflateFastPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" =
        readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      K.normal { regs := r, stack := [], mem := m3, os := os })
    (hR0 : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 0 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.onReturn (.int .u32 0) m3 os)
    (hR2 : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.onReturn (.int .u32 2) m3 os)
    (hN0 : ∀ m3, DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some 0 →
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_out" =
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_buf" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      (∀ fld, fld ∈ (["lookahead", "match_available", "level"] : List String) →
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.normal { regs := r, stack := [], mem := m3, os := os }) :
    FlushBlockObl prog gEnv m0 os0 K r m os stBid lastV :=
  dbN2_flushBlockObl_of_fastPreW h hs_r hreg1 hreg2 hreg3 hreg4 hlast hp hsn hlf
    (fun m3 a b c d _ => hN m3 a b c d) hR0 (fun m3 a b c d _ => hR2 m3 a b c d)
    (fun m3 a b c d e f g _ => hN0 m3 a b c d e f g)


/-- A `return` (`need_more` or `finish_started`) right after a step that left `avail_out = 0`. -/
theorem blockPost_refl_of_stepW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {rr : BitVec IntKind.u32.bits}
    (hstep : DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hao : ∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0)
    (hr : rr.toInt = 0 ∨ rr.toInt = 2) (hr23 : rr.toInt = 2 → flush.toInt = 4)
    (hfin : rr.toInt = 2 → dbN2_Fin prog.tags m3 stBid)
    (hslkX : ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] (.int .u32 rr) m3 os := by
  refine ⟨?_, dbN2_X_of_fin (by rcases hr with h | h <;> omega)
    (fun h => hfin (by rcases h with h | h <;> rcases hr with h' | h' <;> omega))⟩
  rcases hstep with ⟨hlib3, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, _, _, _, s_ni1, s_ai1, s_no1, s_ao1, -⟩
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨sb', soff', hst', hao'⟩ := hao
  have es := hinv1.1.2.2.2.2.2.2.2.1.symm.trans hst'
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have ea : aO' = 0 := Option.some.inj (s_ao1.symm.trans hao')
  subst ea
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨_, _, _, pdS, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd, _⟩ :=
    hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmav : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some maS.toNat :=
    readNatField?_of_readIntField?_nonneg q4 (by omega)
  exact deflateBlockPost_refl hlib3 hinv1 s_ni1 s_ai1 s_no1 s_ao1 q7 hmav rpd (hslk := hslkX dw rfl)
    (by omega)
    (fun h => by omega)
    (fun h => by rcases hr with h' | h' <;> omega)
    (fun _ => rfl)
    (fun h => by rcases h with h | h
                 · exact hr23 h
                 · rcases hr with h' | h' <;> omega)
    (fun _ => Or.inl rfl)


/-- `return finish_done` after a step that emptied `pending` and `sym_next` (and kept `lookahead = 0`,
`avail_in = 0`). -/
theorem blockPost_finish_of_stepW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hstep : DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hpd : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some 0)
    (hpo : readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_out" =
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_buf")
    (hsn : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0)
    (hlk : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" = some 0)
    (hmav : readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : ∃ l, readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "level" = some l ∧ 0 < l)
    (hai : ∀ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0)
    (hbs : readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "block_start" =
      (readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "strstart").map Nat.cast)
    (hf4 : flush.toInt = 4)
    (hslkX : ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] (.int .u32 3) m3 os := by
  refine ⟨?_, dbN2_X_of_fin (by decide) (fun _ => ⟨readNatField?_of_readIntField?_nonneg hmav (by omega),
    hsn, hbs⟩)⟩
  rcases hstep with ⟨hlib3, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, _, _, _, s_ni1, s_ai1, s_no1, s_ao1, -⟩
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  have ea : aI' = 0 := Option.some.inj (s_ai1.symm.trans (hai sb soff hinv1.1.2.2.2.2.2.2.2.1))
  subst ea
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb, _⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmavN : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 :=
    readNatField?_of_readIntField?_nonneg hmav (by omega)
  obtain ⟨l, hl, hl0⟩ := hlvl
  exact deflateBlockPost_refl hlib3 hinv1 s_ni1 s_ai1 s_no1 s_ao1 hlk hmavN hpd (by decide) (hslk := hslkX dw rfl)
    (fun _ => ⟨rfl, hpo.trans rpb, hsn, fun hl' => absurd (Option.some.inj (hl.symm.trans hl')) (by omega),
      rfl, rfl, rfl⟩)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => hf4)
    (fun h => absurd h (by decide))

theorem step_availIn_zeroW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hstep : DeflateBlockStepW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hai : ∀ sb soff, readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0) :
    ∀ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 := by
  rcases hstep with ⟨_, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, s_ai, _, _, _, s_ai1, _, _, haI, -⟩
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e1; exact e1.symm
  subst e
  intro sb' soff' h'
  have es := hinv1.1.2.2.2.2.2.2.2.1.symm.trans h'
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have e0 : aI = 0 := Option.some.inj (s_ai.symm.trans (hai _ _ hinv0.1.2.2.2.2.2.2.2.1))
  have e1 : aI' = 0 := by omega
  rw [s_ai1, e1]


theorem huffFinishEmptyObl_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    HuffFinishEmptyObl prog gEnv m0 os0 := by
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
  refine dbN2_flushBlockObl_of_fastPreW h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 hfin3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hsl hfinR => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl hfin3 => ?_)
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
        (step_availIn_zeroW hstep hai) hfin3.2.2 hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inl rfl)
      (blockPost_refl_of_stepW (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hfinR))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zeroW hstep hai) hfin3.2.2 hf4')))


/-- `deflate_huff` as a `FrozenCallSpec` from `h`, `userExt` and the two callee specs only. -/
noncomputable def deflateHuffSpec_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateHuffSpec_closed4 h userExt ffw ftfb (huffFinishEmptyObl_holds h)

end Zlib.Proof
