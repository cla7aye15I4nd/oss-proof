import Zlib.Proof.Infback.Modes.Len.Basic

/-!
# `Zlib.Proof.InfbackModesLen2` — `LEN` part 3: the end-of-block and invalid-code arms, and
`LenLitW` from the literal-arm obligation `LenLitArmVC`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibLenLitA : AnnStmt :=
  .ifStmt (.binary .eq (.member (.var "here") "op") (.lit 0))
    (.block [ibRoomAnn,
      .expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
        (.cast (.int .u8) (.paren (.arrow (.var "state") "length")))),
      .expr (.incDec .postDec (.var "left")),
      .expr (ibSetMode "LEN"), .breakStmt]) none

def ibLenEobA : AnnStmt :=
  .ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit 32))
    (.block [.expr (ibSetMode "TYPE"), .breakStmt]) none

def ibLenInvA : AnnStmt :=
  .ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit 64))
    (.block [.expr (ibMsg "invalid literal/length code"), .expr (ibSetMode "BAD"), .breakStmt]) none

theorem ibSwitchList_len54 : (ibSwitchList.drop 54).take 1 = [ibLenLitA.erase] := rfl
theorem ibSwitchList_len55 : (ibSwitchList.drop 55).take 1 = [ibLenEobA.erase] := rfl
theorem ibSwitchList_len56 : (ibSwitchList.drop 56).take 1 = [ibLenInvA.erase] := rfl

theorem ibSwitchList_len_split :
    ibSwitchList.drop 54 = ibLenLitA.erase :: ibLenEobA.erase :: ibLenInvA.erase :: ibSwitchList.drop 57 :=
  rfl

theorem vcBinary_and_u8_lit {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv : BitVec IntKind.u8.bits) (c : Nat) (hc : c < 2 ^ 31) {K : Val → CTy → Prop}
    (hK : K (.int .i32 (BitVec.ofNat 32 (bv.toNat &&& c))) (.int .i32)) :
    vcBinary cfg tags m .bitAnd (.int .u8 bv) (.int .u8)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))) (.int .i32) K := by
  have e1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) = (c : Int) :=
    ib_i32_ofInt_nat_num c hc
  show True ∧ K (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .u8 bv) &&&
    BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))))) (.int .i32)
  rw [e1]
  refine ⟨trivial, ?_⟩
  have hb : bv.toNat < 256 := bv.isLt
  have e : (BitVec.ofInt IntKind.i32.bits (valIntNum .u8 bv) &&& BitVec.ofInt IntKind.i32.bits (c : Int)) =
      BitVec.ofNat 32 (bv.toNat &&& c) := by
    show BitVec.ofInt 32 (bv.toNat : Int) &&& BitVec.ofInt 32 (c : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have ha : bv.toNat &&& c ≤ bv.toNat := Nat.and_le_left
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bv.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show bv.toNat &&& c < 2 ^ 32 by omega)]
  rw [e]; exact hK

theorem ib_ofNat32_ne0 {x : Nat} (hx : x < 2 ^ 32) (h : ¬ (BitVec.ofNat 32 x ≠ 0)) : x = 0 := by
  have h0 := congrArg BitVec.toNat (Classical.byContradiction h)
  simp only [BitVec.toNat_ofNat] at h0
  rw [Nat.mod_eq_of_lt hx] at h0
  exact h0

/-- `if (here.op & c) { body }` with `c < 256`. -/
theorem vc_here_op_and {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {body : AnnStmt} (c : Nat) (hc256 : c < 256)
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hT : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s body)
    (hF : cv.op.toNat &&& c = 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit c)) body none) := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine ib_read_here hc (ib_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  refine vcBinary_and_u8_lit _ c (by omega) ?_
  unfold vcBranch vcTruthy
  try dsimp only
  have hop : cv.op.toNat < 256 := cv.op.isLt
  have hlt : cv.op.toNat &&& c < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  exact ⟨fun _ => hT, fun heq => hF (ib_ofNat32_ne0 hlt heq)⟩

/-- `{ state->mode = M; break; }` -/
theorem vc_mode_break {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hname : (name = "TYPE" ∧ mv = MODE_TYPE) ∨ (name = "STORED" ∧ mv = MODE_STORED) ∨
      (name = "TABLE" ∧ mv = MODE_TABLE) ∨ (name = "LEN" ∧ mv = MODE_LEN) ∨
      (name = "DONE" ∧ mv = MODE_DONE) ∨ (name = "BAD" ∧ mv = MODE_BAD))
    (hc : IbCore ctx strict rv sf sv s)
    (hbrk : ∀ s', IbCore ctx strict rv { sf with mode := mv } sv s' → s'.os = s.os →
      (∀ b, b ≠ ctx.ibw.stBid → s'.mem.blocks b = s.mem.blocks b) → k.onBreak s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.block [.expr (ibSetMode name), .breakStmt]) := by
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_block_cons_mk]
  refine ib_seq1 (fun s' => IbCore ctx strict rv { sf with mode := mv } sv s' ∧ s'.os = os ∧
      (∀ b, b ≠ ctx.ibw.stBid → s'.mem.blocks b = m.blocks b)) (fun _ => rfl) (fun _ => rfl)
    (vc_set_mode_named hname hc (fun s' a b c => ⟨a, b, c⟩)) ?_
  rintro s' ⟨hc', hos, hbl⟩
  rcases s' with ⟨r', st', m', o'⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  show k.onBreak (SymState.exitBlock _ _ _)
  rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
  exact hbrk _ hc' hos hbl

/-- OPEN: the literal arm `[54]` (`ROOM(); *put++ = (unsigned char)(state->length); left--;
state->mode = LEN; break;`). -/
def LenLitArmVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {n : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {cv : CodeVal},
    IbCore ctx strict rv sf sv s → sf.mode = MODE_LEN → IbLenTables ctx s.mem sf → rv.bits ≤ 7 →
    sv.here = some cv → sf.length = cv.val.toNat →
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n) →
    (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      k.onBreak s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    (cv.op.toNat ≠ 0 → k.normal s) →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs) ctx.baseEnv
      (.int .i32) k s ibLenLitA

theorem lenLitW_of {ctx : IbCtx} {strict : Bool} (hlit : LenLitArmVC ctx strict) :
    LenLitW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlt, hb, hhere, hlen, hme, hsl⟩ := hpre
  rw [ibSwitchList_len_split]
  refine wpMode_cons_stmt hm ctx.outSpecs ibLenLitA _ (fun s' => s' = s ∧ cv.op.toNat ≠ 0)
    (fun _ _ _ _ => rfl) hk hr (hlit hc hmo hlt hb hhere hlen hme hbrk hg (fun h => ⟨rfl, h⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hs1, hop0⟩
  subst s1
  have hTa : isActiveMode MODE_TYPE := by decide
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  refine wpMode_cons_stmt hm ctx.inSpecs ibLenEobA _ (fun s' => s' = s ∧ cv.op.toNat &&& 32 = 0)
    (fun _ _ _ _ => rfl) hk hr1
    (vc_here_op_and 32 (by decide) hc hhere
      (vc_mode_break (Or.inl ⟨rfl, rfl⟩) hc (fun s' hc' hos _ => hbrk s' (fun hs => ?_)
        ⟨rv, _, sv, hc', fun _ => rfl, fun _ => by omega,
          fun h => absurd h (by show ¬ (MODE_TYPE = MODE_LEN); decide)⟩))
      (fun h => ⟨rfl, h⟩)) ?_
  · rw [hc'.ibMeas_eq]
    simp only [hTa, ↓reduceIte]
    rw [hos]; have := hme hs; omega
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨hs2, hop32⟩
  subst s2
  refine wpMode_cons_stmt hm ctx.inSpecs ibLenInvA _ (fun s' => s' = s ∧ cv.op.toNat &&& 64 = 0)
    (fun _ _ _ _ => rfl) hk hr2
    (vc_here_op_and 64 (by decide) hc hhere ?_ (fun h => ⟨rfl, h⟩)) ?_
  · rcases s with ⟨regs, stk, mm, os⟩
    have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc.stack_eq
    subst hregs0 hstk0
    rw [vcStmtGen_block_cons_mk]
    refine vcStmtList_bad_msg (by decide) hc (fun s' hc' hos hr hs => ?_)
    try dsimp only
    rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
    refine hbrk s' (fun hs' => ?_) ⟨rv, _, sv, hc', fun _ => rfl, fun h => absurd h hnaB,
      fun h => absurd h (by show ¬ (MODE_BAD = MODE_LEN); decide)⟩
    rw [hc'.ibMeas_eq]
    simp only [hnaB, ↓reduceIte]
    have := hme hs'; omega
  rintro cur3 s3 env3 blks3 m3 hr3 ⟨hs3, hop64⟩
  subst s3
  exact hpost s cur3 env3 blks3 m3 hr3 ⟨rv, sf, sv, cv, hc, hmo, hlt, hb, hhere, hlen, hme, hop0, hop32, hop64, hsl⟩

end Zlib.Proof.Infback
