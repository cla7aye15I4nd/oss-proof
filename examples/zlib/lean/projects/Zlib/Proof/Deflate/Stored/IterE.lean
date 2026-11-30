import Zlib.Proof.Deflate.Stored.IterD

/-!
# `deflate_stored`: from the loop state to `FrozenDeflateBlockPost` (`Zlib.Proof.DeflateStoredIterE`)

Every return of `deflate_stored` ends in a state whose relation to the entry memory is a
`StoredLoopState`; `ds_blockPost_of_loop` turns it into the frozen block post, leaving only the
return-code / emission clauses `DsRetFacts` to the caller.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The return-code and emission clauses of `DeflateBlockPost`. -/
def DsRetFacts (prog : Prog) (m m' : Mem) (sPtr : Val) (dw : DeflateWitness)
    (availIn availIn' availOut availOut' look' mav' pend' : Nat) (r : BitVec 32) (flush : BitVec 32) : Prop :=
    (r.toInt = 1 ∨ r.toInt = 3 →
      pend' = 0 ∧
      readField? prog.tags m' sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
      readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
      (readIntField? prog.tags m' sPtr "internal_state" "level" = some 0 →
        readIntField? prog.tags m' sPtr "internal_state" "block_start" =
          (readNatField? prog.tags m' sPtr "internal_state" "strstart").map Nat.cast) ∧
      availIn' = 0 ∧ look' = 0 ∧ mav' = 0) ∧
    (r.toInt = 2 ∨ r.toInt = 3 →
      mav' = 0 ∧ readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
      readIntField? prog.tags m' sPtr "internal_state" "block_start" =
        (readNatField? prog.tags m' sPtr "internal_state" "strstart").map Nat.cast) ∧
    (r.toInt = 1 → flush.toInt ≠ 0 ∧ flush.toInt ≠ 4) ∧
    (r.toInt = 0 → availOut' ≠ 0 → pend' = 0) ∧
    (0 ≤ flush.toInt → flush.toInt ≤ 5 → r.toInt = 2 →
      readIntField? prog.tags m sPtr "internal_state" "status" = some 666 →
      Tuple5Lt (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
        (deflateEmitTuple prog.tags m dw availIn flush.toInt)) ∧
    (0 ≤ flush.toInt → flush.toInt ≤ 5 → (r.toInt = 0 ∨ r.toInt = 1) → availOut' < availOut →
      Tuple5Lt (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
        (deflateEmitTuple prog.tags m dw availIn flush.toInt)) ∧
    (r.toInt = 2 → availOut' = 0) ∧
    (r.toInt = 2 ∨ r.toInt = 3 → flush.toInt = 4) ∧
    (r.toInt = 0 → availOut' = 0 ∨ (availIn' = 0 ∧ flush.toInt = 0)) ∧
    (0 ≤ flush.toInt → flush.toInt ≤ 5 →
      let t0 := deflateEmitTuple prog.tags m dw availIn flush.toInt
      let t1 := deflateEmitTuple prog.tags m' dw availIn' flush.toInt
      (t1.1 < t0.1 ∨ (t1.1 = t0.1 ∧ t1.2.1 ≤ t0.2.1)) ∧
      (r.toInt = 0 ∨ r.toInt = 1 →
        Tuple5Le t1 t0 ∧
        (availOut' < availOut → availOut' = 0 → availOut ≥ 8 → Tuple5Lt t1 t0)) ∧
      (availOut' = availOut → r.toInt = 1 ∨ r.toInt = 3 → availIn' = 0))

/-- Witness uniqueness across two memories that agree on the witness-carrying fields. -/
theorem ds_dw_unique2 {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sp1 sp2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInvCore tags gEnv m1 sp1 dw1) (h2 : DeflateStateInvCore tags gEnv m2 sp2 dw2)
    (hst : dw1.stBid = dw2.stBid)
    (hfz : ∀ fld, fld ∈ (["window", "prev", "head", "pending_buf"] : List String) →
      readField? tags m1 (.ptr dw1.stBid 0) "internal_state" fld =
        readField? tags m2 (.ptr dw1.stBid 0) "internal_state" fld) : dw1 = dw2 := by
  obtain ⟨s1, w1, p1, hd1, b1⟩ := dw1
  obtain ⟨s2, w2, p2, hd2, b2⟩ := dw2
  simp only at hst
  subst hst
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wa, _, pa, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wb, _, pb, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩, _⟩
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qa, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qb, _⟩
  simp only at wa pa ha qa
  have e1 := wa.symm.trans ((hfz "window" (by simp)).trans wb)
  have e2 := pa.symm.trans ((hfz "prev" (by simp)).trans pb)
  have e3 := ha.symm.trans ((hfz "head" (by simp)).trans hb)
  have e4 := qa.symm.trans ((hfz "pending_buf" (by simp)).trans qb)
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

theorem ds_blockPost_of_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {r : BitVec 32}
    (hL : StoredLoopState prog gEnv m0 os0 mE m os stBid flush)
    (hslk : ∀ dw : DeflateWitness, stBid = dw.stBid → DeflateRestSlack prog.tags m dw)
    (hr : r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = 3)
    (hret : ∀ (dw : DeflateWitness) sb soff aInE aIn aOE aOut look mav,
      stBid = dw.stBid →
      readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some mav →
      DsRetFacts prog mE m (.ptr dw.stBid 0) dw aInE aIn aOE aOut look mav 0 r flush) :
    FrozenDeflateBlockPost prog gEnv m0 os0 mE os [.ptr stBid 0, .int .i32 flush] (.int .u32 r) m os := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, hx, hpo, hpd, hti, hto, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hbs, hemit, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hL
  subst hstd
  -- the invariant at entry
  have hpreE' := hpreE
  obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, _, _, _, _, hargsE, hspE, hstrmPE, _, _, _, hinvE, _⟩, _⟩, _⟩ := hpreE'
  subst hstrmPE hspE
  have eE : dwE.stBid = dw.stBid := by
    have := (List.cons.inj hargsE).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have hsubF : ∀ fld, fld ∈ (["window", "prev", "head", "pending_buf"] : List String) →
      fld ∈ dsLoopFrozenFields := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  have hsubF8 : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
      "last_flush"] : List String) → fld ∈ dsLoopFrozenFields := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have edE : dwE = dw := ds_dw_unique2 hinvE.1 hinv.1 eE (fun fld hf => by
    rw [eE]; exact (hfz fld (hsubF fld hf)).symm)
  subst dwE
  have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans hstrmE)
  simp only [Val.ptr.injEq] at esE
  obtain ⟨esE1, esE2⟩ := esE
  subst sbE soffE
  -- `lookahead`, `match_available`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, _, _, mavS, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, _, _, q4, q5, _, q7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c7, _⟩
  have hlvl0 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    obtain ⟨sP, fl, hargs, hlv⟩ := hpreE.1.2
    have e := (List.cons.inj hargs).1
    rw [← e] at hlv
    unfold readIntField? at hlv ⊢
    rw [hfz "level" (by decide)]; exact hlv
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf, _, _, _, _, _, hlf, _⟩
  -- level 0: the idle-lookahead clause of the invariant gives `lookahead = 0`
  have hlk0 : lkS = 0 := ((hinv.2.2.2 lkS 0 lf bsS ssS q7 hlvl0 hlf q1 q5).1 rfl).1
  have hmav : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some mavS.toNat :=
    readNatField?_of_readIntField?_nonneg q4 (by rcases c7 with h | h <;> omega)
  obtain ⟨r1, rB, rC, r21, r22, r23, r3, r4, r5, r6⟩ :=
    hret dw sb soff aInE aIn aOE aOut lkS mavS.toNat rfl hstrmE raiE raoE rai rao q7 hmav
  refine ⟨⟨rfl, hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nInE, nIn, nOE, nOut, aInE, aIn, aOE, aOut,
    lkS, mavS.toNat, 0, r, rfl, rfl, rfl, rfl, hr, hinvE, hinv, hacc, hmsg, rniE, raiE, rnoE, raoE, rni, rai, rno,
    rao, q7, hmav, hpd, haIle, haOle, hnie, fun h1 => ?_, hnoe, fun h1 => ?_,
    r1, fun h => ⟨(rB h).1, hlk0, (rB h).2⟩, rC, r21, r22, r23, r3, r4, r5, r6,
    fun fld hf => hfz fld (hsubF8 fld hf),
    hpor, hfr, hstk, hnl, hslk dw rfl⟩, dw, sb, soff, nOE, aOE, aOut, ?_⟩
  · obtain ⟨ib, ioff, e1, e2, _⟩ := hnil h1
    exact ⟨ib, ioff, e1, e2, hrdi⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4⟩ := hnol h1
    exact ⟨ob, ooff, e1, e2, e3, e4, hwr⟩
  · obtain ⟨mr, mb, hle, hsub⟩ := hleE
    exact ⟨mr, mb, rfl, hstrmE, hinvE, rnoE, raoE, rao, hle, hsub, hErrE⟩

end Zlib.Proof
