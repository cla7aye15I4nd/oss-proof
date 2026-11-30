import Zlib.Proof.Infback.Modes.Len.Len50

/-!
# `Zlib.Proof.InfbackModesLen51` — `[66]` exporting `offset ≤ wsize - (whave < wsize ? left : 0)`;
`LenDist3W` from the window copy obligation `LenCopyW` (`[67..68]`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_branch_gt_u32 {T F : Prop} {off : Nat} {X : BitVec 32} (hoff : off < 2 ^ 32) (hT : T)
    (hF : off ≤ X.toNat → F) :
    vcBranch (.int .i32 (if Sem.cmpOrd .gt ((BitVec.ofNat 32 off).toNat : Int) (X.toNat : Int)
      then 1 else 0)) T F := by
  unfold vcBranch vcTruthy
  refine ⟨fun _ => hT, fun h => hF ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff] at h
  apply Nat.le_of_not_lt
  intro hlt
  apply h
  have hc : Sem.cmpOrd .gt (off : Int) (X.toNat : Int) = true := by
    simp only [Sem.cmpOrd, decide_eq_true_eq]; omega
  rw [hc]; decide

theorem ib_branch_lt_u32 {T F : Prop} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hT : a < b → T) (hF : ¬ a < b → F) :
    vcBranch (.int .i32 (if Sem.cmpOrd .lt ((BitVec.ofNat 32 a).toNat : Int) ((BitVec.ofNat 32 b).toNat : Int)
      then 1 else 0)) T F := by
  unfold vcBranch vcTruthy
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hab : a < b
  · have hc : Sem.cmpOrd .lt (a : Int) (b : Int) = true := by
      simp only [Sem.cmpOrd, decide_eq_true_eq]; omega
    rw [hc]
    exact ⟨fun _ => hT hab, fun h => (h (by decide)).elim⟩
  · have hc : Sem.cmpOrd .lt (a : Int) (b : Int) = false := by
      simp only [Sem.cmpOrd, decide_eq_false_iff_not]; omega
    rw [hc]
    exact ⟨fun h => (h rfl).elim, fun _ => hF hab⟩

/-- The "too far back" check, exporting the bound on the fall-through path. -/
theorem vc_far_check' {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hoff : sf.offset < 2 ^ 32)
    (hB : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os → k.onBreak s')
    (hN : sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0) →
      k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibFarA := by
  have hc0 := hc
  have hw15 : ctx.ibw.wbits ≤ 15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hw15
  have hleft : rv.left ≤ 2 ^ ctx.ibw.wbits := hc.win_ok.2.1
  have hwh : sf.whave ≤ 2 ^ ctx.ibw.wbits := hc.state_at.2.2.1
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hws := ib_read_wsize hc
  have r3 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have r5 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoff
  have hbad : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.block [.expr (ibMsg "invalid distance too far back"), .expr (ibSetMode "BAD"), .breakStmt]) := by
    rw [vcStmtGen_block_cons_mk]
    refine vcStmtList_bad_msg (by decide) hc0 (fun s' hc' hos hr hs => ?_)
    try dsimp only
    rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
    exact hB s' hc' hos
  unfold ibFarA ibFarCond ibStF
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "offset" 112 (by zlib_schema_field_tac)) r5 (by simp) rfl ?_
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "wsize" 72 (by zlib_schema_field_tac)) hws (by simp) rfl ?_
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "whave" 76 (by zlib_schema_field_tac)) r3 (by simp) rfl ?_
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "wsize" 72 (by zlib_schema_field_tac)) hws (by simp) rfl ?_
  erw [vcBinary_lt_u32_u32]
  refine ⟨trivial, ib_branch_lt_u32 (by omega) (by omega) (fun hlt => ?_) (fun hnlt => ?_)⟩
  · have hlu_l : (mkIbRegs ctx rv).lookup "left" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
    rw [vcExprR_var_mk, hlu_l, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only
    erw [vcBinary_sub_u32_u32]
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    erw [vcBinary_gt_u32_u32]
    refine ⟨trivial, ib_branch_gt_u32 hoff hbad (fun hle => hN ?_)⟩
    simp only [hlt, ↓reduceIte]
    have hle' : sf.offset ≤ (BitVec.ofNat 32 (2 ^ ctx.ibw.wbits) - BitVec.ofNat 32 rv.left).toNat := hle
    clear hle
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle'
    have h1 : rv.left % 2 ^ 32 = rv.left := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 ^ ctx.ibw.wbits % 2 ^ 32 = 2 ^ ctx.ibw.wbits := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hle'
    have h3 : (2 ^ 32 - rv.left + 2 ^ ctx.ibw.wbits) % 2 ^ 32 = 2 ^ ctx.ibw.wbits - rv.left := by
      omega
    rw [h3] at hle'
    exact hle'
  · rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [vcBinary_sub_u32_i32]
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    erw [vcBinary_gt_u32_u32]
    refine ⟨trivial, ib_branch_gt_u32 hoff hbad (fun hle => hN ?_)⟩
    simp only [hnlt, ↓reduceIte]
    have h0 : BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits) -
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt =
        BitVec.ofNat 32 (2 ^ ctx.ibw.wbits) := by
      show BitVec.ofNat 32 (2 ^ ctx.ibw.wbits) - BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt = _
      rw [BitVec.ofInt_toInt]; simp
    erw [h0] at hle
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle
    omega

/-- Entry to the window copy loop `[67]`. -/
def LenCopyEntry (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ (1 ≤ sf.length ∧ sf.length < 2 ^ 32) ∧ (1 ≤ sf.offset ∧ sf.offset < 2 ^ 32) ∧
    IbLenTables ctx s.mem sf ∧
    rv.bits ≤ 7 ∧ sv.here = some cv ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n) ∧
    sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0)

/-- OPEN: `[67]` the window copy `do { ROOM(); ... do { *put++ = *from++; } while (--copy); }
while (state->length != 0);` and `[68]` `break;`. -/
def LenCopyW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 67 67 (LenCopyEntry ctx strict) (fun _ _ => False)

theorem lenDist3W_of {ctx : IbCtx} {strict : Bool} (hcopy : LenCopyW ctx strict) :
    LenDist3W ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk _
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlen1, hoff1, hlt, hb7, hhere, hme⟩ := hpre
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  rw [ibSwitchList_len66]
  refine wpMode_cons_stmt hm ctx.inSpecs ibFarA _
    (fun s' => s' = s ∧
      sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0))
    (fun _ _ _ _ => rfl) hk hr
    (vc_far_check' hc hoff1.2 (fun s' hc' _ => hbrk s' (fun hs' => ?_) ⟨rv, _, sv, hc', fun _ => rfl,
      fun h => absurd h hnaB, fun h => absurd h (by show ¬ (MODE_BAD = MODE_LEN); decide)⟩)
      (fun hf => ⟨rfl, hf⟩)) ?_
  · rw [hc'.ibMeas_eq]
    simp only [hnaB, ↓reduceIte]
    have := hme hs'; omega
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hs1, hf⟩
  subst s1
  exact hcopy hm hk hr1 ⟨rv, sf, sv, cv, hc, hmo, hlen1, hoff1, hlt, hb7, hhere, hme, hf⟩ hg hbrk
    (fun _ _ _ _ _ _ h => h.elim)

/-- `LenTailW` from the window copy obligation alone. -/
theorem lenTailW_of_copy {ctx : IbCtx} {strict : Bool} (hcopy : LenCopyW ctx strict) :
    LenTailW ctx strict :=
  lenTailW_of_dist3 (lenDist3W_of hcopy)

end Zlib.Proof.Infback
