import Zlib.Proof.Infback.Modes.Table.Table15

/-!
# `Zlib.Proof.InfbackModesTable16` — piece 3 outer structure: `state->have = 0`, the decode
`while` loop (invariant `DecSt`, measure `nlen + ndist - have`), and `if (state->mode == BAD) break;`.
The loop body is the open obligation `TableDecodeBodyW`.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibDecodeCond : CExpr :=
  .binary .lt (.arrow (.var "state") "have")
    (.binary .add (.arrow (.var "state") "nlen") (.arrow (.var "state") "ndist"))

/-- Raw body of the code-length decoding loop. -/
def ibDecodeBody : CStmt :=
  match (ibSwitchList.drop 35).head? with
  | some (.whileStmt _ b) => b
  | _ => .nop

def ibModeBadCheck : CStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "mode") (.var "BAD")) .breakStmt none

theorem ibSwitchList_decode :
    (ibSwitchList.drop 34).take 3 =
      [.expr (.assign .eq (.arrow (.var "state") "have") (.lit 0)),
       .whileStmt ibDecodeCond ibDecodeBody, ibModeBadCheck] := rfl

/-- Decode-loop state with bit-count bound `B`. -/
def DecStB (ctx : IbCtx) (strict : Bool) (B M N1 N2 : Nat)
    (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) : Prop :=
  IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_TABLE ∧ sf.nlen = N1 ∧ sf.ndist = N2 ∧
  rv.bits ≤ B ∧ sf.shave ≤ N1 + N2 ∧ LensOk ctx s.mem (fun i => i < sf.shave) 15 ∧
  sf.lencode = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) ∧
  1 ≤ sf.lenbits ∧ sf.lenbits ≤ 15 ∧
  (∃ used, PrefixCodeTable ctx.prog.tags s.mem sf.lencode sf.lenbits used false) ∧
  (strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M)

/-- Decode-loop state between iterations (`bits ≤ 7`). -/
def DecSt (ctx : IbCtx) (strict : Bool) (M N1 N2 : Nat)
    (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) : Prop :=
  DecStB ctx strict 7 M N1 N2 rv sf sv s

/-- Decode-loop exit (normal or via the `BAD` `break`s inside the body). -/
def DecExit (ctx : IbCtx) (strict : Bool) (M N1 N2 : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv, (DecSt ctx strict M N1 N2 rv sf sv s ∧ sf.shave = N1 + N2) ∨
    (IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_BAD ∧
      (strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M))

/-- OPEN (piece 3 body): one iteration of the decode loop (Huffman decode `for (;;)` with
`PULLBYTE`, the `here.val < 16` / 16 / 17 / 18 arms and the two "invalid bit length repeat"
`BAD` arms). -/
def TableDecodeBodyW (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {W' : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W' →
  ∀ {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kpB : ContPost} {K : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {M N1 N2 : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals},
    ContOKGen ctx.prog zlibPointerConfig W' ctx.baseEnv Q (.int .i32) outer kpB K →
    Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m →
    DecSt ctx strict M N1 N2 rv sf sv s → sf.shave < N1 + N2 → N1 + N2 ≤ 316 →
    (∀ rv' sf' sv' s', DecSt ctx strict M N1 N2 rv' sf' sv' s' → sf.shave < sf'.shave → kpB.normal s') →
    (∀ s', DecExit ctx strict M N1 N2 s' → kpB.onBreak s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → kpB.onGoto "inf_leave" s_g) →
    W' Q (.running (.stmt ibDecodeBody) env blks m s.os K)

theorem vcBinary_add_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      ((false = true → IntKind.u32.inRange
        ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat +
         (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat) = true) ∧
       K (.int .u32 (bv1 + bv2)) (.int .u32)) := by
  have hb1 : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int) = bv2 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((false = true → IntKind.u32.inRange
      ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat +
       (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat) = true) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) +
      BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int))) (.int .u32)) = _
  rw [hb1, hb2]

/-- Loop condition `state->have < state->nlen + state->ndist`. -/
theorem vc_decode_cond {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {Kt Kf : SymState → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hn : sf.nlen ≤ 286) (hd : sf.ndist ≤ 30)
    (hs : sf.shave ≤ sf.nlen + sf.ndist)
    (hT : sf.shave < sf.nlen + sf.ndist → Kt s) (hF : ¬ sf.shave < sf.nlen + sf.ndist → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] ibDecodeCond fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, r12, r13, r14, _⟩ := hc.state_at
  have hb12 : sf.shave < 2 ^ 32 := by omega
  have r12 := r12 (by omega)
  have r13 := r13 (by omega)
  have r14 := r14 hb12
  rcases s with ⟨regs, stk, m, os⟩
  unfold ibDecodeCond
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) r12 (by simp) rfl ?_
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) r13 (by simp) rfl ?_
  dsimp only [CTy.decay]
  erw [vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsum : (BitVec.ofNat IntKind.u32.bits sf.nlen + BitVec.ofNat IntKind.u32.bits sf.ndist) =
      BitVec.ofNat IntKind.u32.bits (sf.nlen + sf.ndist) := by
    change BitVec.ofNat 32 sf.nlen + BitVec.ofNat 32 sf.ndist = BitVec.ofNat 32 _
    rw [BitVec.ofNat_add_ofNat]
  erw [hsum]
  erw [vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits sf.shave).toNat = sf.shave := by
    change (BitVec.ofNat 32 sf.shave).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb12]
  have e2 : (BitVec.ofNat IntKind.u32.bits (sf.nlen + sf.ndist)).toNat = sf.nlen + sf.ndist := by
    change (BitVec.ofNat 32 _).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · refine Classical.byContradiction fun hcon => ?_
    have : ¬ ((sf.shave : Int) < (sf.nlen : Int) + (sf.ndist : Int)) := by omega
    apply hne; simp [Sem.cmpOrd, this, IntKind.bits]
  · intro hlt
    have : ((sf.shave : Int) < (sf.nlen : Int) + (sf.ndist : Int)) := by omega
    apply heq; simp [Sem.cmpOrd, this, IntKind.bits]

end Zlib.Proof.Infback
