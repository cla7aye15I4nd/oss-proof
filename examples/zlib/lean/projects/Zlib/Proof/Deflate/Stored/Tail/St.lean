import Zlib.Proof.Deflate.Stored.IterE

/-!
# `deflate_stored` tail: the tail state and tail returns (`Zlib.Proof.DeflateStoredTailSt`)

`DsTailSt` is `StoredLoopState` with everything the tail rewrites removed: the loop-frozen field list
shrinks to the eight fields `DeflateBlockPost` fixes, and the `pending`, `sym_next`, accumulator
readability, `block_start = strstart` and emission clauses are dropped (they move into `DsRetFacts`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `internal_state` fields the tail never writes. -/
def dsTailFixed : List String :=
  ["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method", "last_flush",
   "window", "prev", "head", "pending_buf", "strm", "w_size", "pending_buf_size", "match_available", "prev_length"]

/-- State relation used while the tail runs (entry memory `mE`). -/
def DsTailSt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (mE m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec 32) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ dw : DeflateWitness, ∃ sb soff nInE aInE nOE aOE nIn aIn nOut aOut,
    stBid = dw.stBid ∧
    DeflateStoredPre2 prog gEnv m0 os0 mE os [.ptr dw.stBid 0, .int .i32 flush] ∧
    readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readField? prog.tags mE (.ptr sb soff) "z_stream_s" "next_in" = some nInE ∧
    readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE ∧
    readField? prog.tags mE (.ptr sb soff) "z_stream_s" "next_out" = some nOE ∧
    readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aOE ∧
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nIn ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut ∧
    aIn ≤ aInE ∧ aOut ≤ aOE ∧
    (aIn = aInE → nIn = nInE) ∧
    (aIn < aInE → ∃ ib ioff, nInE = .ptr ib ioff ∧
      nIn = .ptr ib (Int64.ofInt (ioff.toInt + (aInE - aIn))) ∧ m.blocks ib = mE.blocks ib) ∧
    (aIn = 0 ∨ Readable m nIn aIn) ∧
    (aOut = aOE → nOut = nOE) ∧
    (aOut < aOE → ∃ ob ooff, nOE = .ptr ob ooff ∧
      nOut = .ptr ob (Int64.ofInt (ooff.toInt + (aOE - aOut))) ∧
      Readable m nOE (aOE - aOut) ∧ PreservesOutsideRange mE m ob ooff aOE) ∧
    (aOut = 0 ∨ Writable m nOut aOut) ∧
    (∀ fld, fld ∈ dsTailFixed →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" fld) ∧
    (StreamAccumulatorsInit prog.tags mE (.ptr sb soff) → StreamAccumulatorsInit prog.tags m (.ptr sb soff)) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" =
      readField? prog.tags mE (.ptr sb soff) "z_stream_s" "msg" ∧
    PreservesOutsideRange mE m sb soff 112 ∧
    FramePreserved mE m (fun b =>
      b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    StackPostPreserved mE m (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    NoHeapLeak mE m (fun _ => False) ∧
    sb ∉ dw.ownedList ∧ (aOE = 0 ∨ DisjointFrom nOE (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (aInE = 0 ∨ (DisjointFrom nInE (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      (aOE = 0 ∨ PtrBlock nInE ≠ PtrBlock nOE))) ∧
    (∃ mr mb, LocalEffect mE m os os mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b))) ∧
    (ErrnoReadable mE os → ErrnoReadable m os)

theorem ds_tailSt_of_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec 32}
    (hL : StoredLoopState prog gEnv m0 os0 mE m os stBid flush) :
    DsTailSt prog gEnv m0 os0 mE m os stBid flush := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, _, _, _, _, _, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, _, _, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hL
  refine ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol, hwr, fun fld hf => hfz fld ?_,
    hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩
  simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ds_restSlack_stBid {tags : TypeEnv} {m : Mem} {dw1 dw2 : DeflateWitness} (e : dw1.stBid = dw2.stBid)
    (h : DeflateRestSlack tags m dw1) : DeflateRestSlack tags m dw2 := by
  unfold DeflateRestSlack at h ⊢; rw [← e]; exact h

/-- `DeflateRestSlack` at an idle point: `sym_next = 0`, `block_start = strstart`, `bi_valid < 8`. -/
theorem ds_restSlack_idle {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hsym : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hbss : ∀ bks ss, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss → bks = ss)
    (hbv : ∃ bv, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8)
    (hx : DsRestX tags m dw.stBid) :
    DeflateRestSlack tags m dw := by
  intro sn se ss bs lv bv ma pl ml st lf h1 h2 h3 h4 _ h6 h7 h8 _ h10 h11
  obtain ⟨hma, hpl, hlf1, hlf2⟩ := hx.1 ma pl lf h7 h8 h11
  have hst := hx.2 st h10
  subst hma
  have e1 := Option.some.inj (h1.symm.trans hsym)
  subst e1
  have e2 := hbss bs ss h4 h3
  obtain ⟨bv0, hbv0, hlt⟩ := hbv
  have e3 := Option.some.inj (h6.symm.trans hbv0)
  subst e3
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, _, _, _, _, seI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r8, _, _, _, _, _, _, k1, k2, _, k4, _⟩
  have e4 := Option.some.inj (h2.symm.trans r8)
  subst e4
  exact ⟨by omega, by omega, fun _ => rfl, hlt, fun h => absurd rfl h, fun h => absurd h (by decide), fun _ => rfl,
    fun _ => hpl, fun h => absurd h (by decide), ⟨hlf1, hlf2⟩, fun h => absurd h (by omega), fun h => absurd h hst.2⟩

/-- `DsRestX` at any tail memory, from the entry precondition and the fixed fields. -/
theorem ds_restX_of_tailSt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush) : DsRestX prog.tags m stBid := by
  obtain ⟨_, dw, _, _, _, _, _, _, _, _, _, _, hstd, hpreE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hfz, _⟩ := hT
  subst hstd
  refine DsRestX.of_fields (fun fld hf => hfz fld ?_) (ds_restX_of_pre hpreE.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> decide

/-- `DsRestX` at the entry memory of a tail state. -/
theorem ds_restXE_of_tailSt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush) : DsRestX prog.tags mE stBid := by
  obtain ⟨_, dw, _, _, _, _, _, _, _, _, _, _, hstd, hpreE, _⟩ := hT
  subst hstd
  exact ds_restX_of_pre hpreE.1

/-- `match_available = 0` from `DsRestX` (level 0) and the invariant's reads. -/
theorem ds_mav0 {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {mav : Nat} (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) (hx : DsRestX tags m dw.stBid)
    (hmv : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some mav) : mav = 0 := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨_, _, _, maS, _, _, _, plS, _, _, _, _, _, _, _, _, _, _, _, q4, _, _, _, q8, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lfS, _, _, _, _, _, rlf, _⟩
  have h0 := (hx.1 maS plS lfS q4 q8 rlf).1
  subst h0
  exact Option.some.inj (hmv.symm.trans (readNatField?_of_readIntField?_nonneg q4 (by decide)))

/-- Every tail return: tail state + return-code/emission facts give the frozen block post. -/
theorem ds_blockPost_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {r : BitVec 32}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hslk : ∀ dw : DeflateWitness, stBid = dw.stBid → DeflateRestSlack prog.tags m dw)
    (hr : r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = 3)
    (hret : ∀ (dw : DeflateWitness) sb soff aInE aIn aOE aOut look mav,
      stBid = dw.stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some mav →
      ∃ pend, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
        DsRetFacts prog mE m (.ptr dw.stBid 0) dw aInE aIn aOE aOut look mav pend r flush) :
    FrozenDeflateBlockPost prog gEnv m0 os0 mE os [.ptr stBid 0, .int .i32 flush] (.int .u32 r) m os := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have hpreE' := hpreE
  obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, _, _, _, _, hargsE, hspE, hstrmPE, _, _, _, hinvE, _⟩, _⟩, _⟩ := hpreE'
  subst hstrmPE hspE
  have eE : dwE.stBid = dw.stBid := by
    have := (List.cons.inj hargsE).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have edE : dwE = dw := ds_dw_unique2 hinvE.1 hinv.1 eE (fun fld hf => by
    rw [eE]
    refine (hfz fld ?_).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false]
    rcases hf with rfl | rfl | rfl | rfl <;> simp)
  subst dwE
  have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans hstrmE)
  simp only [Val.ptr.injEq] at esE
  obtain ⟨esE1, esE2⟩ := esE
  subst sbE soffE
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, _, _, mavS, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, _, _, q4, q5, _, q7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c7, _⟩
  have hmav : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some mavS.toNat :=
    readNatField?_of_readIntField?_nonneg q4 (by rcases c7 with h | h <;> omega)
  have hlvl0 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    obtain ⟨sP, fl, hargs, hlv⟩ := hpreE.1.2
    have e := (List.cons.inj hargs).1
    rw [← e] at hlv
    unfold readIntField? at hlv ⊢
    rw [hfz "level" (by decide)]; exact hlv
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf, _, _, _, _, _, hlf, _⟩
  -- level 0: the idle-lookahead clause of the invariant gives `lookahead = 0`
  have hlk0 : lkS = 0 := ((hinv.2.2.2 lkS 0 lf bsS ssS q7 hlvl0 hlf q1 q5).1 rfl).1
  obtain ⟨pend, hpd, r1, rB, rC, r21, r22, r23, r3, r4, r5, r6⟩ :=
    hret dw sb soff aInE aIn aOE aOut lkS mavS.toNat rfl hinv hstrmE raiE raoE rai rao q7 hmav
  have hsub8 : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
      "last_flush"] : List String) → fld ∈ dsTailFixed := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨⟨rfl, hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nInE, nIn, nOE, nOut, aInE, aIn, aOE, aOut,
    lkS, mavS.toNat, pend, r, rfl, rfl, rfl, rfl, hr, hinvE, hinv, hacc, hmsg, rniE, raiE, rnoE, raoE, rni, rai, rno,
    rao, q7, hmav, hpd, haIle, haOle, hnie, fun h1 => ?_, hnoe, fun h1 => ?_,
    r1, fun h => ⟨(rB h).1, hlk0, (rB h).2⟩, rC, r21, r22, r23, r3, r4, r5, r6, fun fld hf => hfz fld (hsub8 fld hf), hpor, hfr, hstk, hnl, hslk dw rfl⟩,
    dw, sb, soff, nOE, aOE, aOut, ?_⟩
  · obtain ⟨ib, ioff, e1, e2, _⟩ := hnil h1
    exact ⟨ib, ioff, e1, e2, hrdi⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4⟩ := hnol h1
    exact ⟨ob, ooff, e1, e2, e3, e4, hwr⟩
  · obtain ⟨mr, mb, hle, hsub⟩ := hleE
    exact ⟨mr, mb, rfl, hstrmE, hinvE, rnoE, raoE, rao, hle, hsub, hErrE⟩

end Zlib.Proof
