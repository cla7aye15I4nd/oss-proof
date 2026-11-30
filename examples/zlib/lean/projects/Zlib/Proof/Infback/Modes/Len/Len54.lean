import Zlib.Proof.Infback.Modes.Len.Len53

/-!
# `Zlib.Proof.InfbackModesLen54` — the outer copy loop `do { ... } while (state->length != 0);`
and `break;` from the per-iteration body obligation `CopyBodyVC`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- State at the head of each copy-loop iteration. -/
def CopyInv (ctx : IbCtx) (strict : Bool) (n0 : Nat) (rv : IbRegs) (sf : IbFields) (sv : IbStkVals)
    (s : SymState) : Prop :=
  IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ (1 ≤ sf.length ∧ sf.length < 2 ^ 32) ∧ (1 ≤ sf.offset ∧ sf.offset < 2 ^ 32) ∧
    IbLenTables ctx s.mem sf ∧ rv.bits ≤ 7 ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n0) ∧
    sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0)

/-- State after one iteration: `state->length` strictly decreased. -/
def CopyPost (ctx : IbCtx) (strict : Bool) (n0 L : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ (1 ≤ sf.offset ∧ sf.offset < 2 ^ 32) ∧
    IbLenTables ctx s.mem sf ∧ rv.bits ≤ 7 ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n0) ∧
    sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0) ∧
    sf.length < L

/-- OPEN: one iteration of the copy loop (`ROOM()`, the `copy` / `from` computation, the
`state->length` / `left` updates and the inner byte loop). -/
def CopyBodyVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∃ (Inv2 : Nat → SymState → Nat → SymState → Prop) (meas2 : SymState → Nat),
  ∀ {n0 : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost},
    CopyInv ctx strict n0 rv sf sv s →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    (∀ s', CopyPost ctx strict n0 sf.length s' → k.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs) ctx.baseEnv
      (.int .i32) k s (.block (ibCopyBodyL (Inv2 n0) meas2))

def copyLoopInv (ctx : IbCtx) (strict : Bool) (n0 : Nat) (_s0 : SymState) (n' : Nat) (s1 : SymState) :
    Prop :=
  ∃ rv sf sv, CopyInv ctx strict n0 rv sf sv s1 ∧ (strict = true → n' = sf.length)

theorem ibLenMeas_eq {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s : SymState} (hc : IbCore ctx strict rv sf sv s) (hkn : sf.length < 2 ^ 32) :
    ibLenMeas ctx s = sf.length := by
  unfold ibLenMeas; rw [hc.readNat_length hkn]; rfl

theorem lenCopyW_of {ctx : IbCtx} {strict : Bool} (hb : CopyBodyVC ctx strict) : LenCopyW ctx strict := by
  obtain ⟨Inv2, meas2, hbody⟩ := hb
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk _
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlen1, hoff1, hlt, hb7, _, hme, hfar⟩ := hpre
  rw [ibSwitchList_len67 (copyLoopInv ctx strict n) (ibLenMeas ctx) (Inv2 n) meas2]
  refine wpMode_cons_stmt hm ctx.outSpecs (ibCopyLoopA (copyLoopInv ctx strict n) (ibLenMeas ctx)
      (Inv2 n) meas2) _
    (fun s' => ∃ rv sf sv, IbCore ctx strict rv sf sv s' ∧ sf.mode = MODE_LEN ∧
      IbLenTables ctx s'.mem sf ∧ rv.bits ≤ 7 ∧
      (strict = true → infbackProgMeas s'.os rv.have_ rv.bits + 1 < n))
    (fun _ _ _ _ => rfl) hk hr ?_ ?_
  · rcases s with ⟨regs, stk, mm, os⟩
    unfold ibCopyLoopA
    rw [vcStmtGen_doWhileLoop_mk]
    refine ⟨?_, fun n' s1 hinv => ?_⟩
    · cases strict
      · exact ⟨rv, sf, sv, ⟨hc, hmo, hlen1, hoff1, hlt, hb7, hme, hfar⟩, fun h => Bool.noConfusion h⟩
      · exact ⟨rv, sf, sv, ⟨hc, hmo, hlen1, hoff1, hlt, hb7, hme, hfar⟩, fun _ => ibLenMeas_eq hc hlen1.2⟩
    have hinv' : copyLoopInv ctx strict n ⟨regs, stk, mm, os⟩ n' s1 := by
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinv; obtain ⟨rfl, h⟩ := hinv; exact h
      · simpa using hinv
    obtain ⟨rv1, sf1, sv1, hci1, hn1⟩ := hinv'
    refine hbody hci1 (fun s_g h => ⟨rfl, hg s_g h⟩) (fun s' hp => ?_)
    obtain ⟨rv2, sf2, sv2, hc2, hmo2, hoff2, hlt2, hb2, hme2, hfar2, hdec⟩ := hp
    have hK1 := hci1.2.2.1.2
    have hK2 : sf2.length < 2 ^ 32 := by omega
    refine vc_length_ne0 hc2 hK2 (fun hne => ?_) (fun _ => ⟨rv2, sf2, sv2, hc2, hmo2, hlt2, hb2, hme2⟩)
    have hci2 : CopyInv ctx strict n rv2 sf2 sv2 s' :=
      ⟨hc2, hmo2, ⟨Nat.pos_of_ne_zero hne, hK2⟩, hoff2, hlt2, hb2, hme2, hfar2⟩
    cases strict
    · exact ⟨rv2, sf2, sv2, hci2, fun h => Bool.noConfusion h⟩
    · simp only [↓reduceIte]
      refine ⟨?_, rv2, sf2, sv2, hci2, fun _ => ibLenMeas_eq hc2 hK2⟩
      rw [ibLenMeas_eq hc2 hK2, hn1 rfl]; exact hdec
  · rintro cur1 s1 env1 blks1 m1 hr1 ⟨rv1, sf1, sv1, hc1, hmo1, hlt1, hb1, hme1⟩
    have hLa : isActiveMode MODE_LEN := by decide
    refine wpMode_cons_stmt hm ctx.inSpecs .breakStmt _ (fun _ => False) (fun _ _ _ _ => rfl) hk hr1 ?_
      (fun _ _ _ _ _ _ h => h.elim)
    rcases s1 with ⟨r1, st1, mm1, os1⟩
    rw [vcStmtGen_breakStmt_mk]
    refine hbrk _ (fun hs => ?_) ⟨rv1, sf1, sv1, hc1, fun _ => rfl, fun _ => by omega,
      fun _ => hlt1⟩
    rw [hc1.ibMeas_eq, hmo1]
    simp only [hLa, ↓reduceIte]
    have := hme1 hs
    dsimp only at this
    omega

/-- `LenTailW` from the per-iteration copy obligation. -/
theorem lenTailW_of_copyBody {ctx : IbCtx} {strict : Bool} (hb : CopyBodyVC ctx strict) :
    LenTailW ctx strict :=
  lenTailW_of_copy (lenCopyW_of hb)

end Zlib.Proof.Infback
