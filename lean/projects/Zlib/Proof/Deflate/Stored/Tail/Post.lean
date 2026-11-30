import Zlib.Proof.Deflate.Stored.Tail.T4

/-!
# `deflate_stored` tail: block post of an idle return (`block_done` / `finish_done` at the current memory)
(`Zlib.Proof.DeflateStoredTailPost`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_post_idle {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) {mE m : Mem} {os : OSState}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {r : BitVec 32}
    (hT : DsTailSt prog gEnv m0 os0 mE m os dw.stBid flush)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hstrm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hpd : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hsym : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hpb : ∃ pb, readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr pb 0) ∧
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr pb 0))
    (hai0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0)
    (hbss : ∀ bks ss, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss → bks = ss)
    (hr : r.toInt = 1 ∨ r.toInt = 3)
    (hfl1 : r.toInt = 1 → flush.toInt ≠ 0 ∧ flush.toInt ≠ 4) (hfl3 : r.toInt = 3 → flush.toInt = 4)
    (hprog : ∀ aInE aOE aOut, readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut → aOut < aOE →
      r.toInt = 1 → 0 < (deflateEmitTuple prog.tags mE dw aInE flush.toInt).1)
    (hbv : ∃ bv, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8) :
    FrozenDeflateBlockPost prog gEnv m0 os0 mE os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 r) m os := by
  have hT2 := hT
  obtain ⟨_, dwT, sbT, soffT, _, _, _, _, _, _, _, _, hstdT, hpreET, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfzT, _⟩ := hT2
  have hlvl0 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    obtain ⟨sP, fl, hargs, hlv⟩ := hpreET.1.2
    have e := (List.cons.inj hargs).1
    rw [← e, ← hstdT] at hlv
    unfold readIntField? at hlv ⊢
    rw [hstdT, hfzT "level" (by decide), ← hstdT]; exact hlv
  have hsymE : readNatField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    have hx := ds_extra_of_pre hpreET.1
    rw [← hstdT] at hx; exact hx.2.1
  have hIs : ∀ fld, fld ∈ dsTailFixed → readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags mE (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hstdT, hfzT fld hf, ← hstdT]
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf, _, sg, _, _, _, hlf, _, _, _, hsg, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _, _,
    _, _, _, _, _, _, c7, _⟩
  have ebs := hbss bsS ssS q1 q5
  have hidle := ((hinv.2.2.2 lkS 0 lf bsS ssS q7 hlvl0 hlf q1 q5).1 rfl).1
  subst hidle
  have hma0 : maS = 0 := by
    rcases c7 with h0 | h1
    · exact h0
    · exact absurd ((hinv.2.1.2.2 mlS maS 0 0 sg lf bsS ssS insS q2 q4 q7 hlvl0 hsg hlf q1 q5 q13).2.1 h1).1
        (by decide)
  subst hma0
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r3, _⟩
  obtain ⟨pb, hpb1, hpb2⟩ := hpb
  have epb := Option.some.inj (hpb1.symm.trans r3)
  simp only [Val.ptr.injEq, and_true] at epb
  subst epb
  have hr4 : r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = 3 := by
    rcases hr with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h1))
  refine ds_blockPost_of_tail hT (fun dw0 e0 => ds_restSlack_stBid e0 (ds_restSlack_idle hinv hsym hbss hbv (ds_restX_of_tailSt hT))) hr4 (fun dw'' sb'' soff'' aInE aIn aOE aOut look mav e hinv'' hstrmE raiE raoE hai
    hao hlk hmv => ?_)
  have ed := ds_dw_unique hinv''.1 hinv.1 e.symm
  subst ed
  have es := Option.some.inj (hinv''.1.2.2.2.2.2.2.2.1.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  simp only [Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have ea := Option.some.inj (hai.symm.trans hai0)
  subst ea
  have hlk0 : look = 0 := Option.some.inj (hlk.symm.trans q7)
  subst hlk0
  have hmv0 : mav = 0 := Option.some.inj (hmv.symm.trans (readNatField?_of_readIntField?_nonneg q4 (by decide)))
  subst hmv0
  have ht1 : (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).1 = 0 := by
    simp only [deflateEmitTuple]
    rw [q7, readNatField?_of_readIntField?_nonneg q4 (by decide), hlvl0, q5, q1, ebs]
    simp
  have ht2 : (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).2.1 = 0 := by
    simp only [deflateEmitTuple]; rw [hsym]; rfl
  have hj2 : (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).2.1 = 0 := by
    simp only [deflateEmitTuple]; rw [hsymE]; rfl
  have ht3 : (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).2.2.1 =
      (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).2.2.1 := by
    simp only [deflateEmitTuple]; rw [hIs "status" (by decide), hIs "wrap" (by decide)]
  have ht4 : (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).2.2.2.1 = 0 := by
    simp only [deflateEmitTuple]; rw [hpd]; rfl
  have ht5 : (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).2.2.2.2 =
      (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).2.2.2.2 := by
    simp only [deflateEmitTuple]; rw [hIs "last_flush" (by decide)]
  have hle : Tuple5Le (deflateEmitTuple prog.tags m dw'' 0 flush.toInt)
      (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt) := by
    rcases Nat.eq_zero_or_pos (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).1 with h0 | h0
    · rcases Nat.eq_zero_or_pos (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).2.2.2.1 with p0 | p0
      · exact Or.inl (Prod.ext (ht1.trans h0.symm) (Prod.ext (ht2.trans hj2.symm) (Prod.ext ht3
          (Prod.ext (ht4.trans p0.symm) ht5))))
      · exact Or.inr (Or.inr ⟨ht1.trans h0.symm, Or.inr ⟨ht2.trans hj2.symm, Or.inr ⟨ht3,
          Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ht4) p0)⟩⟩⟩)
    · exact Or.inr (Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ht1) h0))
  have hA : (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).1 < (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).1 ∨
      ((deflateEmitTuple prog.tags m dw'' 0 flush.toInt).1 = (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).1 ∧
        (deflateEmitTuple prog.tags m dw'' 0 flush.toInt).2.1 ≤ (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).2.1) := by
    rcases Nat.eq_zero_or_pos (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).1 with h0 | h0
    · exact Or.inr ⟨ht1.trans h0.symm, Nat.le_trans (Nat.le_of_eq ht2) (Nat.zero_le _)⟩
    · exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ht1) h0)
  refine ⟨0, hpd, fun _ => ⟨rfl, hpb2, hsym, fun _ => by rw [q1, q5, ebs]; rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, hsym, by rw [q1, q5, ebs]; rfl⟩, hfl1,
    fun h0 => absurd h0 (by rcases hr with h1 | h1 <;> omega),
    fun _ _ h2 => absurd h2 (by rcases hr with h1 | h1 <;> omega),
    fun _ _ h01 hlt => by
      have hr1 : r.toInt = 1 := by rcases h01 with h1 | h1 <;> rcases hr with h2 | h2 <;> omega
      exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ht1) (hprog aInE aOE aOut raiE raoE hao hlt hr1)),
    fun h2 => absurd h2 (by rcases hr with h1 | h1 <;> omega),
    fun h23 => hfl3 (h23.resolve_left (by rcases hr with h1 | h1 <;> omega)),
    fun h0 => absurd h0 (by rcases hr with h1 | h1 <;> omega), fun _ _ => ⟨hA, fun h01 => ⟨hle, fun hlt _ _ => ?_⟩,
    fun _ _ => rfl⟩⟩
  have hr1 : r.toInt = 1 := by rcases h01 with h1 | h1 <;> rcases hr with h2 | h2 <;> omega
  have h0 := hprog aInE aOE aOut raiE raoE hao hlt hr1
  exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ht1) h0)

/-- `DsBlockDoneVC` holds. -/
theorem dsBlockDoneVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsBlockDoneVC h := by
  intro s0 s stBid flush mb used hr0 hs0 hent hB hl0 hf0 hf4 hfacts
  obtain ⟨_, hos, _, _, _, _, _, hT, hpd, hsym, hpb, hprog, hbv, _⟩ := hB
  have hT2 := hT
  obtain ⟨_, dw, sb, soff, _, _, _, _, _, _, _, _, hstd, _, hstrmE, _, _, _, _, _, hinv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hT2
  subst hstd
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  obtain ⟨hai0, hbss⟩ := hfacts sb soff hstrm
  rw [hos] at hT ⊢
  refine ds_post_idle h hT hinv hstrm hpd hsym hpb hai0 hbss (Or.inl (by decide)) (fun _ => ⟨hf0, hf4⟩)
    (fun h3 => absurd h3 (by decide)) (fun aInE aOE aOut h1 h2 h3 hlt _ => ?_) hbv
  exact hprog 0 dw sb soff aInE aOE aOut hl0 rfl rfl hstrmE h1 h2 h3 hlt

end Zlib.Proof
