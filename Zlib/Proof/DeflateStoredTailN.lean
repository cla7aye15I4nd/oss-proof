import Zlib.Proof.DeflateStoredTailM

/-!
# `deflate_stored` segment A1 with `used == 0` (`Zlib.Proof.DeflateStoredTailN`)

`dsTailNoUsedOk_holds`: the loop-exit state (no input consumed) satisfies `DsTailA1`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_regs0_none {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    {x : String}
    (hx : x ∉ (["used", "have", "left", "len", "all", "last", "min_block", "flush", "s"] : List String)) :
    (dsRegs0 stBid flush mb used).lookup x = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hx
  simp only [dsRegs0, RegEnv.lookup, beq_iff_eq, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5,
    Ne.symm n6, Ne.symm n7, Ne.symm n8, Ne.symm n9, ↓reduceIte]

/-- At level 0 with `last_flush ≠ -2`-free reasoning: `0 ≤ block_start` from the invariant. -/
theorem ds_bs_nonneg {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0) :
    ∃ bs, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧ 0 ≤ bs := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _, q7, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, hlf, _⟩
  exact ⟨_, q1, ((hinv.2.2.2 _ _ _ _ _ q7 hlvl hlf q1 q5).1 rfl).2⟩

theorem dsTailNoUsedOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsTailNoUsedOk prog gEnv m0 os0 := by
  intro s0 s3 stBid flush mb used hr0 hs0 _ hm _
  obtain ⟨r, stk, m, os⟩ := s3
  have hm' := hm
  obtain ⟨s2, ⟨⟨hos2, _, hreg2, hloc2, _⟩, l, stB, fl, mb', hl, hl01, hs0s, hs0f, hs0m, hL, hlastF, hstrict, hbrk⟩,
    hm3, hos3, _, _, hregs3, _⟩ := hm'
  obtain ⟨hstk, hsr, hT⟩ := ds_m1_facts hr0 hs0 hm
  simp only at hm3 hos3 hregs3 hstk hsr hT
  subst hstk hm3 hos3
  have e1 : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have e2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  have hq := hs0s.symm.trans e1
  have hq2 := hs0f.symm.trans e2
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hq
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hq2
  subst hq hq2
  have hR3 : ∀ x, x ∉ dsLoopLocals → x ≠ "used" → r.lookup x = (dsRegs0 stB fl mb used).lookup x :=
    fun x h1 h2 => (hregs3 x h2).trans ((hreg2 x h1).trans (by rw [hr0]))
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, hx, hpo, hpend, _, _, rni, rai, rno, rao, _, _, _, _, _, _, _, _, hfz, _, hemit, _, _, _, _, _, _,
    hsbo, _⟩ := hL
  subst hstd
  obtain ⟨hw, ss, rhw, rss, hle⟩ := ds_inv_hw hinv
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  refine ⟨rfl, hsr, ⟨hw, ss, rhw, rss⟩, ⟨sb, soff, hsb_st, htc⟩,
    ds_structAt_typedCell (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1), fun m' hstep => ?_⟩
  obtain ⟨hw', ss', e3, e4, hcase⟩ := hstep
  have ehw : hw' = hw := Option.some.inj (e3.symm.trans rhw)
  have ess' : ss' = ss := Option.some.inj (e4.symm.trans rss)
  subst hw' ss'
  obtain ⟨_, rfl⟩ : ss ≤ hw ∧ m' = s2.mem :=
    hcase.elim id (fun ⟨hlt, _⟩ => absurd hle (by omega))
  -- level 0 at the current memory
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst esp
  have hlvlm : readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    have : readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" =
        readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "level" := by
      unfold readIntField?; rw [hfz "level" (by decide)]
    rw [this]; exact hlvl
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, biValid, _, _,
      _, _, r3, _, _, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, k7, _⟩
  obtain ⟨_, hsym, bvN, hbvN, hbv8⟩ := hx
  have ebv := Option.some.inj (hbvN.symm.trans (readNatField?_of_readIntField?_nonneg r13 k7))
  refine ⟨rfl, hos2, hsr, (hR3 "flush" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "finish_done" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "block_done" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    ⟨l, (hregs3 "last" (by decide)).trans hl, hl01, hlastF⟩, hT, hpend, hsym, ⟨dw.pbufBid, r3, hpo⟩, ?_,
    ⟨biValid, r13, by omega⟩, fun x hx => ?_,
    (hR3 "finish_started" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "need_more" (by simp [dsLoopLocals]) (by decide)).trans rfl, fun x hx => ?_, ds_bs_nonneg hinv hlvlm, ?_, ?_⟩
  · intro l' dw' sb' soff' aInE' aOE' aOut' hl' hl0 hst' f1 f2 f3 f4 hlt
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    have := hstrict hl0 dw' sb' soff' aInE' aOE' aIn aOut' hst'.symm f1 f2 f3 rai f4 hlt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · obtain ⟨v, hv⟩ := hloc2 "have" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
    · exact ⟨_, (hR3 "min_block" (by simp [dsLoopLocals]) (by decide)).trans rfl⟩
    · obtain ⟨v, hv⟩ := hloc2 "left" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
    · obtain ⟨v, hv⟩ := hloc2 "len" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
  · have hx' := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
    obtain ⟨n1, n2, n3, n4, n5, n6, _, _, _⟩ := hx'
    have hnl : x ∉ dsLoopLocals := by
      simp only [dsLoopLocals, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨n4, n3, n2, n5, n6⟩
    rw [hR3 x hnl n1]
    exact ds_regs0_none hx
  · intro l' hl' hl0 dw' sb' soff' aInE' aOE' aIn' aOut' hst' f1 f2 f3 f4 f5
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    rw [← hst'] at f1
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    have ea1 : aInE' = aInE := Option.some.inj (f2.symm.trans raiE)
    have ea2 : aIn' = aIn := Option.some.inj (f4.symm.trans rai)
    subst aInE' aIn'
    have edw : ∀ mm a, deflateEmitTuple prog.tags mm dw' a fl.toInt = deflateEmitTuple prog.tags mm dw a fl.toInt :=
      fun mm a => by simp only [deflateEmitTuple, hst']
    refine ⟨by rw [edw, edw]; exact hemit, fun hlt => hstrict hl0 dw' sb' soff' aInE aOE' aIn aOut' hst'.symm f1 f2 f3 f4 f5 hlt⟩
  · intro l' mbv hl' hl0 hmb
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    have emb := hmb.symm.trans hs0m
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at emb
    subst emb
    exact hbrk hl0

/-- At a `finish_done` return (`r = 3`) of any block function, `pending = 0`: this is the `r = 1 ∨ r = 3`
clause of the frozen `DeflateBlockPost`, which `deflateStoredSpec` establishes. -/
theorem ds_finishDone_pending0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem}
    {os os' : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {r : BitVec 32}
    (hp : FrozenDeflateBlockPost prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] (.int .u32 r) m' os')
    (h3 : r.toInt = 3) :
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "pending" = some 0 := by
  obtain ⟨⟨_, _, sPtr, fl, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', look, mav, pend, r', hargs,
    hsp, _, hret, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend, _, _, _, _, _, _, hfin, _⟩, _⟩ := hp
  have er : r' = r := by
    cases hret; rfl
  subst er
  have es : sPtr = .ptr stBid 0 := ((List.cons.inj hargs).1).symm
  subst hsp
  rw [es] at hpend
  rw [(hfin (Or.inr h3)).1] at hpend
  exact hpend

/-! ## The progress tuple at `need_more` -/

theorem ds_tuple5Le_of (t0 t1 : Nat × Nat × Nat × Nat × Nat) (h1 : t1.1 ≤ t0.1) (h2 : t1.2.1 = t0.2.1)
    (h3 : t1.2.2.1 = t0.2.2.1) (h4 : t1.2.2.2.1 = 0) (h5 : t1.2.2.2.2 = t0.2.2.2.2) : Tuple5Le t1 t0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t1
  obtain ⟨b1, b2, b3, b4, b5⟩ := t0
  simp only at h1 h2 h3 h4 h5
  subst h2 h3 h4 h5
  unfold Tuple5Le Tuple5Lt
  rcases Nat.lt_or_ge a1 b1 with h | h
  · exact Or.inr (Or.inl h)
  · have e : a1 = b1 := by omega
    subst e
    rcases Nat.eq_zero_or_pos b4 with h0 | h0
    · subst h0; exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h0⟩⟩⟩)

theorem ds_tuple5Lt_of_fst (t0 t1 : Nat × Nat × Nat × Nat × Nat) (h1 : t1.1 < t0.1) : Tuple5Lt t1 t0 :=
  Or.inl h1

theorem dsTailElseTupleOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DsTailElseTupleOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used _ _ _ hf _ dw sb soff aInE aIn aOE aOut hst e1 e2 e3 e4 e5
  obtain ⟨⟨⟨_, _, _, _, _, _, _, hT, hpend, hsym, _, _, _, _, _, _, _, _, htupB, _⟩, hlast0, _, _⟩, _⟩ := hf
  have P := htupB 0 hlast0 rfl dw sb soff aInE aOE aIn aOut hst e1 e2 e3 e4 e5
  obtain ⟨_, dw', _, _, _, _, _, _, _, _, _, _, hstd', hpreE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hfz, _⟩ := hT
  have hx0 := ds_extra_of_pre hpreE.1
  subst hstd'
  have edw : dw'.stBid = dw.stBid := hst
  have hsym0 : readNatField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    rw [← edw]; exact hx0.2.1
  rw [edw] at hfz hpend hsym
  have hI : ∀ fld, fld ∈ dsTailFixed → readIntField? prog.tags s.mem (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hfz fld hf]
  intro _ _
  have c2 : (deflateEmitTuple prog.tags s.mem dw aIn flush.toInt).2.1 =
      (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).2.1 := by
    simp only [deflateEmitTuple]; rw [hsym, hsym0]
  have c3 : (deflateEmitTuple prog.tags s.mem dw aIn flush.toInt).2.2.1 =
      (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).2.2.1 := by
    simp only [deflateEmitTuple]; rw [hI "status" (by decide), hI "wrap" (by decide)]
  have c4 : (deflateEmitTuple prog.tags s.mem dw aIn flush.toInt).2.2.2.1 = 0 := by
    simp only [deflateEmitTuple]; rw [hpend]; rfl
  have c5 : (deflateEmitTuple prog.tags s.mem dw aIn flush.toInt).2.2.2.2 =
      (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).2.2.2.2 := by
    simp only [deflateEmitTuple]; rw [hI "last_flush" (by decide)]
  refine ⟨?_, ds_tuple5Le_of _ _ P.1 c2 c3 c4 c5, fun hlt _ _ => ds_tuple5Lt_of_fst _ _ (P.2 hlt)⟩
  rcases Nat.lt_or_ge (deflateEmitTuple prog.tags s.mem dw aIn flush.toInt).1
      (deflateEmitTuple prog.tags s0.mem dw aInE flush.toInt).1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨Nat.le_antisymm P.1 h, Nat.le_of_eq c2⟩

end Zlib.Proof
