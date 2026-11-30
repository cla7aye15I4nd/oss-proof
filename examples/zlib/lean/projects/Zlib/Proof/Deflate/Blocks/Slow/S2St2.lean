import Zlib.Proof.Deflate.Blocks.Slow.S2E2
import Zlib.Proof.Deflate.Blocks.Slow.S2St
import Zlib.Proof.Deflate.Blocks.EmitD
import Zlib.Proof.Deflate.Blocks.Slow.Inv

/-!
# `deflate_slow` lazy-literal arm: the `DeflateBlockStep` and the slow precondition after `strstart++` (`Zlib.Proof.DeflateBlocksSlowS2St2`)

`dbS2_stepPre` is `emit_step_and_pre2D` for the slow prev-match arm: from the slow loop-head precondition
(`DeflateSlowPre2`, lazy state `match_available = 1`) to the arm's exit memory, where the fields `dbS2_L10`
changed (`match_available := 0`, `prev_length := 0`, `strstart += k`, `lookahead -= k`, one symbol), the
head / prev blocks may change, and the invariant holds again.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxHeartbeats 4000000

/-- `dbA2_LoopX` after the lazy-literal arm (`match_available = 1` kept). -/
theorem dbS2_loopXMa {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId} {sn pl1 ss k : Nat}
    (hx : dbA2_LoopX tags m1 stBid)
    (hf : ∀ fld, fld ∈ (["block_start", "status", "last_flush", "match_available"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hsn1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hpl1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "prev_length" = some pl1)
    (hss1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma1 : readIntField? tags m1 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (hplml : ∀ pl ml, readNatField? tags m2 (.ptr stBid 0) "internal_state" "prev_length" = some pl →
      readNatField? tags m2 (.ptr stBid 0) "internal_state" "match_length" = some ml → 3 ≤ pl → pl < ml)
    (hst : ∃ st, readIntField? tags m1 (.ptr stBid 0) "internal_state" "status" = some st ∧ 113 ≤ st) :
    dbA2_LoopX tags m2 stBid := by
  intro sn' ss' bs ma pl st lf h1 h2 h3 h4 h5 h7 h8
  have hfi : ∀ fld, fld ∈ (["block_start", "status", "last_flush", "match_available"] : List String) →
      readIntField? tags m2 (.ptr stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hf fld hm]
  have h5' := h5
  rw [hfi "block_start" (by simp)] at h3; rw [hfi "status" (by simp)] at h7; rw [hfi "last_flush" (by simp)] at h8
  rw [hfi "match_available" (by simp)] at h4
  have e1 := Option.some.inj (hsn2.symm.trans h1); have e2 := Option.some.inj (hss2.symm.trans h2)
  have e4 := Option.some.inj (hma1.symm.trans h4)
  subst e1 e2 e4
  obtain ⟨st0, hst0, hst113⟩ := hst
  have est := Option.some.inj (hst0.symm.trans h7)
  subst est
  obtain ⟨_, _, _, x4, _, _, _, x10⟩ := hx sn ss bs 1 pl1 st0 lf hsn1 hss1 h3 hma1 hpl1 h7 h8
  have hb := x4 rfl
  refine ⟨Or.inr rfl, by push_cast; omega, fun _ => by push_cast; omega, fun _ => by push_cast; omega,
    fun h => absurd h (by omega), fun h => absurd h (by decide), fun _ h3' ml hml => hplml pl ml h5' hml h3', x10⟩

theorem dbS2_stepPreMa {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {look ss k sn se : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (heff : ∀ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), dw.stBid = stBid →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
        (fun _ => False) (fun _ => False))
    (hinv2 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_end" = some se)
    (hk1 : 1 ≤ k) (hk2 : k ≤ look) (hk3 : k ≤ 257)
    (hma1 : readIntField? prog.tags m1 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    {pl1 : Nat} (hpl1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "prev_length" = some pl1)
    (hplml : ∀ pl ml, readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "prev_length" = some pl →
      readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "match_length" = some ml → 3 ≤ pl → pl < ml)
    (hroom : sn + 6 ≤ se) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    DeflateSlowPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] := by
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
  have hunch : ∀ b, (m1.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid → b ≠ dw.headBid →
      b ≠ dw.prevBid → m2.blocks b = m1.blocks b := fun b hs h1 h2 h3 h4 =>
    heff'.2.2.1 b hs (touchesBlock_nil _) (by rintro (e | e | e | e) <;> contradiction) id
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb (by simp [hsblk]) hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have hS : ∀ b, (b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff'
    (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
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
    simp only [hn "match_available" (by decide), hi "level" (by decide),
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
    have hnhd : b ≠ dw.headBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnpv : b ≠ dw.prevBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have := hunch b (by simp [hb]) hnst hnpb hnhd hnpv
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
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob (by simp [hob]) hob_n.1.1 hob_n.1.2.2.2.2 hob_n.1.2.2.2.1 hob_n.1.2.2.1
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_LevelPosPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0⟩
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
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib (by simp [hib]) hib_n.1.1 hib_n.1.2.2.2.2 hib_n.1.2.2.2.1 hib_n.1.2.2.1
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  obtain ⟨⟨lf, hlf, hlf2⟩, _, hx3, hx4, hx5⟩ := hx
  have hLX : dbA2_LoopX prog.tags m2 dw.stBid :=
    dbS2_loopXMa hx5 (fun fld hm => hrf fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide)) hsn1 hsn2 hpl1 hss1 hss2 hma1 hplml hstatus
  refine ⟨hFP, dw.stBid, flush, rfl, ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
    fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hi "bi_valid" (by decide)).symm.trans hb), hLX⟩,
    dbTF_M22.of_fields (by unfold readIntField?; rw [hrf _ (by decide)])
      (by unfold readIntField?; rw [hrf _ (by decide)]) hM22⟩
  · rw [hsn2] at h1; rw [hn "sym_end" (by decide)] at h2
    have := Option.some.inj h1; have := Option.some.inj (hse.symm.trans h2); omega
  · rw [hss2] at h1; rw [hi "block_start" (by decide)] at h2; rw [hsn2] at h3
    rw [hn "sym_end" (by decide)] at h4
    have e1 := Option.some.inj h1; have e3 := Option.some.inj h3
    have e4 := Option.some.inj (hse.symm.trans h4)
    subst e1 e3 e4
    obtain ⟨ma, hm, hm0, hm1, this⟩ := hx3 ss bs sn se hss1 h2 hsn1 hse
    have ema := Option.some.inj (hma1.symm.trans hm)
    subst ema
    refine ⟨1, (hi "match_available" (by decide)).trans hma1, by decide, by decide, ?_⟩
    push_cast
    omega

end Zlib.Proof
