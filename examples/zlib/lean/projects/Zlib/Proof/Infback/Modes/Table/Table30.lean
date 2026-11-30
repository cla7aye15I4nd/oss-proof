import Zlib.Proof.Infback.Modes.Table.Table29

/-!
# `Zlib.Proof.InfbackModesTable30` — the repeat tail (`RepTailVC`) and the closed `TABLE` case

`vc_table_case_closed`: the `TABLE` case with no remaining hypothesis.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `if (state->have + copy > state->nlen + state->ndist) { ...; BAD; break; }` -/
theorem vc_rep_tail_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IbCore ctx strict rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hsmall : sf.shave + c < 2 ^ 32) (hN : sf.nlen + sf.ndist < 2 ^ 32)
    (hbad : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os →
      k.onBreak s')
    (hok : sf.shave + c ≤ sf.nlen + sf.ndist → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibRepTail := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r12, r13, r14, _⟩ := hc.state_at
  have r12 := r12 (by omega)
  have r13 := r13 (by omega)
  have r14 := r14 (by omega)
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibRepTail
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  rw [vcExprR_var_mk]
  have hlu : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) r12 (by simp) rfl ?_
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) r13 (by simp) rfl ?_
  erw [vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat 32 sf.shave + BitVec.ofNat 32 c : BitVec 32).toNat = sf.shave + c := by
    rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
  have e2 : (BitVec.ofNat 32 sf.nlen + BitVec.ofNat 32 sf.ndist : BitVec 32).toNat = sf.nlen + sf.ndist := by
    rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => ?_, fun heq => hok ?_⟩
  · unfold ibRepBad
    rw [vcStmtGen_block_cons_mk]
    refine vcStmtList_bad_msg (by decide) hc (fun s' hc' hos hr hs => ?_)
    try dsimp only
    rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
    exact hbad s' hc' hos
  · revert heq; split
    · intro h; exact (h (by decide)).elim
    · rename_i h; intro _
      simp only [Sem.cmpOrd, decide_eq_true_eq] at h
      omega

theorem copyRegOf_eq {ctx : IbCtx} {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {c : Nat}
    (h : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc : c < 2 ^ 32) :
    copyRegOf { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os } = c := by
  have hlu : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  simp only [copyRegOf, hlu, h]
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hc)

theorem ib_cast_u32_u16 {m : Mem} (bv : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u16) (.int .u32 bv) K =
      K (.int .u16 (BitVec.ofInt IntKind.u16.bits ((bv.toNat : Nat) : Int))) (.int .u16) := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast,
    valIntNum, IntKind.signed] <;> rfl

theorem ib_u16_of_len {L : Nat} (hL : L ≤ 15) :
    (BitVec.ofInt 16 (valIntNum IntKind.u16
      (BitVec.ofInt IntKind.u16.bits (((BitVec.ofNat 32 L).toNat : Nat) : Int)))).toNat ≤ 15 := by
  show (BitVec.ofInt 16 (((BitVec.ofInt 16 (((BitVec.ofNat 32 L).toNat : Nat) : Int)).toNat : Nat) : Int)).toNat ≤ 15
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hL

theorem repTailVC_holds {ctx : IbCtx} {strict : Bool} : RepTailVC ctx strict := by
  intro M N1 N2 H0 s k hrep hN hnorm hbrk hg
  obtain ⟨rv, sf, sv, c, L, hst, hH, hlt, hcopy, hc1, hc138, hlen, hL⟩ := hrep
  have hc := hst.1
  obtain ⟨_, _, hn1, hn2, _, _, _, _, _, _, _, hme⟩ := id hst
  refine ib_seq1 (fun s' => s' = s ∧ sf.shave + c ≤ N1 + N2) (fun _ => rfl) (fun _ => rfl)
    (vc_rep_tail_check hc hcopy (by omega) (by omega)
      (fun s' hc' hos => hbrk s' ⟨rv, _, sv, Or.inr ⟨hc', rfl, fun hs => by rw [hos]; exact hme hs⟩⟩)
      (fun h => ⟨rfl, by rw [← hn1, ← hn2]; exact h⟩)) ?_
  rintro s1 ⟨rfl, hle⟩
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_singleton_mk]
  unfold ibFillLoop
  rw [vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · cases strict
    · exact ⟨rv, sf, sv, c, L, hst, hcopy, hlen, hL, hle, by omega, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, c, L, hst, hcopy, hlen, hL, hle, by omega,
        fun _ => copyRegOf_eq hcopy (by omega)⟩
  have hinv' : ibFillInv ctx strict M N1 N2 H0
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os } n s1 := by
    cases strict
    · rw [hinv.1]; exact hinv.2
    · exact hinv
  obtain ⟨rv1, sf1, sv1, c1, L1, hst1, hcp1, hln1, hL1, hle1, hH1, hn1'⟩ := hinv'
  have hc1' := hst1.1
  have hme1 := hst1.2.2.2.2.2.2.2.2.2.2.2
  have hb1 := hst1.2.2.2.2.1
  have hlt1 : sf1.shave < 320 ∨ True := Or.inr trivial
  have hNN : sf1.shave + c1 ≤ 316 := by omega
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  have hregs1 : regs1 = mkIbRegs ctx rv1 := hc1'.regs_eq
  have hstk1 : stk1 = ctx.stkEnv := hc1'.stack_eq
  subst hregs1 hstk1
  rw [vcExprR_incDec_var_mk]
  have hlu1 : (mkIbRegs ctx rv1).lookup "copy" = some (rv1.copy, .int .u32) := rfl
  rw [hlu1, vcIncDecVarCont_some, hcp1]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  erw [vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bvn hbvn => ?_⟩
  subst hbvn
  try dsimp only
  unfold vcBranch vcTruthy
  try dsimp only
  have hc32 : c1 < 2 ^ 32 := by omega
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  rotate_left
  · -- loop exit: `copy == 0`
    have hc0 : c1 = 0 := by
      have h0 := congrArg BitVec.toNat (Classical.byContradiction heq)
      simp only [BitVec.toNat_ofNat] at h0
      rw [Nat.mod_eq_of_lt hc32] at h0
      exact h0
    have hc2 := hc1'.with_regs { rv1 with copy := .int .u32 (BitVec.ofNat IntKind.u32.bits c1 +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt) }
      hc1'.ret_ty hc1'.len_ty hc1'.from_ty (Or.inl ⟨_, rfl⟩) hc1'.bits_le hc1'.hold_lt hc1'.have_lt
      hc1'.in_buf hc1'.win_ok
    exact hnorm _ _ _ _ (DecSt.step_blocks hst1 hc2 rfl hb1 hme1) (by omega)
  have hc1pos : 1 ≤ c1 := by
    refine Nat.pos_of_ne_zero fun hz => hne ?_
    subst hz; rfl
  have hdec : (BitVec.ofNat IntKind.u32.bits c1 +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt) =
      BitVec.ofNat IntKind.u32.bits (c1 - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 c1 + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (c1 - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
    have hsum : c1 + (2 ^ 32 - 1) = (c1 - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  erw [hdec]
  let rv2 : IbRegs := { rv1 with copy := .int .u32 (BitVec.ofNat IntKind.u32.bits (c1 - 1)) }
  have hset : (mkIbRegs ctx rv1).set "copy" (.int .u32 (BitVec.ofNat IntKind.u32.bits (c1 - 1))) (.int .u32) =
      mkIbRegs ctx rv2 := rfl
  rw [hset]
  have hc2 : IbCore ctx strict rv2 sf1 sv1
      { regs := mkIbRegs ctx rv2, stack := ctx.stkEnv, mem := m1, os := os1 } :=
    hc1'.with_regs rv2 hc1'.ret_ty hc1'.len_ty hc1'.from_ty (Or.inl ⟨_, rfl⟩) hc1'.bits_le
      hc1'.hold_lt hc1'.have_lt hc1'.in_buf hc1'.win_ok
  have hst2 : DecSt ctx strict M N1 N2 rv2 sf1 sv1
      { regs := mkIbRegs ctx rv2, stack := ctx.stkEnv, mem := m1, os := os1 } :=
    DecSt.step_blocks hst1 hc2 rfl hb1 hme1
  unfold ibLensHaveA
  refine vc_lens_have_assign (ik := .u16)
    (bw := BitVec.ofInt IntKind.u16.bits (((BitVec.ofNat 32 L1).toNat : Nat) : Int)) hc2 (by omega)
    (fun s3 hc3 K mv mh hmv _ hK => ?_) (fun s' hc' hos hrd hoth hpres => ?_)
  · rcases s3 with ⟨r3, st3, m3, o3⟩
    have hr3 : r3 = mkIbRegs ctx rv2 := hc3.regs_eq
    subst hr3
    rw [vcExprR_cast_mk, vcExprR_var_mk]
    have hlul : (mkIbRegs ctx rv2).lookup "len" =
        some (.int .u32 (BitVec.ofNat 32 L1), .int .u32) := by
      rw [show (mkIbRegs ctx rv2).lookup "len" = some (rv1.len, .int .u32) from rfl, hln1]
    rw [hlul, vcVarCont_some]
    refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay]
    erw [ib_cast_u32_u16]
    exact hK
  have hst' := DecSt.step_lens hst2 (by omega) hN hc' hrd (ib_u16_of_len hL1) hoth hpres hb1
    (fun hs => by rw [hos]; exact hme1 hs)
  rcases s' with ⟨r', st', m', o'⟩
  have hr' : r' = mkIbRegs ctx rv2 := hc'.regs_eq
  subst hr'
  have hmeq : copyRegOf { regs := mkIbRegs ctx rv2, stack := st', mem := m', os := o' } = c1 - 1 :=
    copyRegOf_eq rfl (by omega)
  cases strict
  · exact ⟨rv2, _, sv1, c1 - 1, L1, hst', rfl, hln1, hL1,
      by show sf1.shave + 1 + (c1 - 1) ≤ N1 + N2; omega,
      by show H0 < sf1.shave + 1 + (c1 - 1); omega, fun h => Bool.noConfusion h⟩
  · refine ⟨by rw [hmeq, hn1' rfl]; omega, rv2, _, sv1, c1 - 1, L1, hst', rfl, hln1, hL1,
      by show sf1.shave + 1 + (c1 - 1) ≤ N1 + N2; omega,
      by show H0 < sf1.shave + 1 + (c1 - 1); omega, fun _ => hmeq⟩

/-- The `TABLE` case of `inflateBack`, with no remaining hypothesis. -/
theorem vc_table_case_closed {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hlen : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_LEN → IbLenTables ctx s'.mem sf' →
      rv'.bits ≤ 7 → (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits + 14 < n) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts (ibSwitchList.drop 48) k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 18) k)) :=
  vc_table_case_final'' repTailVC_holds hm hk hr hinv hmode hg hbrk hlen

end Zlib.Proof.Infback
