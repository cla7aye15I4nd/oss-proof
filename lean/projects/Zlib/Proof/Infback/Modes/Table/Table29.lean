import Zlib.Proof.Infback.Modes.Table.Table28

/-!
# `Zlib.Proof.InfbackModesTable29` — the `16` repeat arm and the current `TABLE` theorem

## Hand-off notes (superseded)

`RepTailVC` is proved (`repTailVC_holds`, Table30) and `vc_table_case_closed` (Table30) has no
hypothesis. Current notes: `InfbackModesLen15.lean`.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem rep_arm16 {ctx : IbCtx} {strict : Bool} :
    RepArmVC ctx strict (ibArm16 ctx strict) (· = 16) := by
  intro M N1 N2 H0 rv sf sv s k cv hst hlt hN hH hhere hle hb8 _ hnorm hbrk hg
  have hc := hst.1
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  have hb22 := hst.2.2.2.2.1
  have hlens := hst.2.2.2.2.2.2.1
  have hme := hst.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hhb : hereBitsOf ctx { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os } =
      cv.bits.toNat := by
    unfold hereBitsOf; erw [hr1]; rfl
  have hG : ∀ s_g, GotoLeavePost ctx strict s_g →
      k.onGoto "inf_leave" (s_g.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s_g hgl => by
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  have hB : ∀ s', DecExit ctx strict M N1 N2 s' →
      k.onBreak (s'.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s' hex => by
    obtain ⟨_, _, _, hce⟩ := hex.core
    rw [exitBlock_same_len (hce.regs_len.trans hrl.symm) (hce.stack_len.trans hsl.symm)]
    exact hbrk _ hex
  have hsome : (m.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc.ibw_inv.1; rw [hb2]; rfl
  unfold ibArm16 ibRepNeed
  rw [vcStmtGen_block_cons_mk]
  -- `NEEDBITS(here.bits + 2);`
  refine ib_seq1 (fun s' => ∃ rv1 nx1, IbCore ctx strict rv1 sf { sv with next := nx1 } s' ∧
      cv.bits.toNat + 2 ≤ rv1.bits ∧ rv1.bits ≤ max rv.bits (cv.bits.toNat + 2 + 7) ∧
      s'.mem.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid ∧
      (strict = true → infbackProgMeas s'.os rv1.have_ rv1.bits ≤ infbackProgMeas os rv.have_ rv.bits))
    (fun _ => rfl) (fun _ => rfl)
    (vc_needbits (nValFn := fun s => hereBitsOf ctx s + 2) (ik := .i32)
      (nbv := BitVec.ofNat 32 (cv.bits.toNat + 2)) hc
      (by show hereBitsOf ctx _ + 2 ≤ 32; rw [hhb]; omega)
      (by show _ = ((hereBitsOf ctx _ + 2 : Nat) : Int); rw [hhb]; exact ib_i32_ofNat_num _ (by omega))
      (fun rv1 sv1 s1 K hc1 hh1 _ _ hK => ib_here_bits_plus hc1 (hh1.trans hhere) (by omega) hK)
      hG
      (fun rv' nx' s' hc' hlo hhi _ hpres hpm => ⟨rv', nx', hc', by simpa only [hhb] using hlo,
        by simpa only [hhb] using hhi, hpres _ (IbFrame.st_ne_stk ctx).1 (Or.inr (Or.inl rfl)) hsome, hpm⟩)) ?_
  rintro s1 ⟨rv1, nx1, hc1, hlo1, hhi1, hblk1, hpm1⟩
  have hmeasB : ∀ (o : OSState) (rvb : IbRegs), o = s1.os → rvb.have_ = rv1.have_ →
      rvb.bits ≤ rv1.bits → strict = true → infbackProgMeas o rvb.have_ rvb.bits ≤ M := by
    intro o rvb ho hh hb hs
    subst ho
    refine Nat.le_trans ?_ (Nat.le_trans (hpm1 hs) (hme hs))
    unfold infbackProgMeas
    rw [hh]
    exact Nat.add_le_add_left (Nat.add_le_add_left hb _) _
  obtain ⟨_, _, ⟨⟨_, hhb1, _⟩, hcv1⟩, _⟩ := hc1.stk_at
  obtain ⟨_, hr11, _⟩ := hcv1 cv hhere
  -- `DROPBITS(here.bits);`
  refine ib_seq1 (fun s' => IbCore ctx strict
      { rv1 with hold := rv1.hold / 2 ^ cv.bits.toNat, bits := rv1.bits - cv.bits.toNat } sf
      { sv with next := nx1 } s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_dropbits_expr' hc1 (by omega) rfl
      (fun s0 K hreg _ hstk hmem _ hK => ib_read_here' hreg hstk (by rw [hmem]; exact hhb1)
        (ib_fl_code ctx).2.1 (by rw [hmem]; exact hr11) (fun _ hp => by cases hp) hK)
      (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
  rintro s2 ⟨hc2, hm2, ho2⟩
  -- `if (state->have == 0) { ... BAD; break; }`
  refine ib_seq1 (fun s' => s' = s2 ∧ sf.shave ≠ 0) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, r14, _⟩ := hc2.state_at
    rcases s2 with ⟨regs2, stk2, m2, os2⟩
    have hregs2 : regs2 = mkIbRegs ctx
        { rv1 with hold := rv1.hold / 2 ^ cv.bits.toNat, bits := rv1.bits - cv.bits.toNat } := hc2.regs_eq
    have hstk2 : stk2 = ctx.stkEnv := hc2.stack_eq
    subst hregs2 hstk2
    rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine ib_read_state_u32 hc2 (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) (r14 (by omega)) (by simp) rfl ?_
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [vcBinary_eq_u32_i32]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    try dsimp only
    refine ⟨fun _ => ?_, fun h0 => ⟨rfl, fun hz => ?_⟩⟩
    · unfold ibRepBad
      rw [vcStmtGen_block_cons_mk]
      refine vcStmtList_bad_msg (by decide) hc2 (fun s' hc' hos hr hs => ?_)
      try dsimp only
      rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
      exact hB s' ⟨_, _, _, Or.inr ⟨hc', rfl, hmeasB _ _ (hos.trans ho2) rfl (Nat.sub_le _ _)⟩⟩
    · rw [hz] at h0; exact absurd h0 (by decide)
  rintro s3 ⟨hs3, hne0⟩
  subst hs3
  -- `len = (unsigned)(state->lens[state->have - 1]);`
  have hsh1 : 1 ≤ sf.shave := Nat.pos_of_ne_zero hne0
  obtain ⟨_, v, hv, hv15⟩ := hlens (sf.shave - 1) (by dsimp only; omega)
  have hv2 : Sem.readVal ctx.prog.tags s3.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * (sf.shave - 1)))
      (.int .u16) = some (.int .u16 v) := by
    rw [hm2]; exact (readVal_eq_of_blocks_eq ctx.prog.tags hblk1 _ _).trans hv
  refine ib_seq1 (fun s' => IbCore ctx strict
      { rv1 with hold := rv1.hold / 2 ^ cv.bits.toNat, bits := rv1.bits - cv.bits.toNat, len := .int .u32 (BitVec.ofNat 32 v.toNat) } sf
      { sv with next := nx1 } s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_set_len hc2 (fun K mv hmv hK => ib_lens_prev_expr hc2 hsh1 (by omega) hv2 hmv hK)
      (fun s' h a b => ⟨h, a.trans hm2, b.trans ho2⟩)) ?_
  rintro s4 ⟨hc4, hm4, ho4⟩
  -- `copy = 3 + BITS(2);`
  have hh4 : rv1.hold / 2 ^ cv.bits.toNat < 2 ^ 64 := by
    have h1 := hc4.hold_lt; have h2 := hc4.bits_le
    dsimp only at h1 h2
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ 2 < 2 ^ 2 := Nat.mod_lt _ (Nat.two_pow_pos 2)
  have hx32 : (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ 2 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  refine ib_seq1 (fun s' => IbCore ctx strict
      { rv1 with hold := rv1.hold / 2 ^ cv.bits.toNat, bits := rv1.bits - cv.bits.toNat, len := .int .u32 (BitVec.ofNat 32 v.toNat), copy := .int .u32 (BitVec.ofNat 32 (3 + (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ 2)) } sf
      { sv with next := nx1 } s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_set_copy hc4 (fun K mv mh hmv hK => ?_) (fun s' h a b => ⟨h, a.trans hm4, b.trans ho4⟩)) ?_
  · rcases s4 with ⟨regs4, stk4, m4, os4⟩
    rw [vcExprR_binary_mk]
    refine ib_lit_vc ?_
    try dsimp only
    unfold ibBitsE
    refine vc_bits_expr (n := 2) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits ((2 : Nat) : Int))
      hc4.regs_eq hh4 (by omega) (ib_i32_ofInt_nat_num 2 (by omega)) hmv
      (fun K' hK' => ib_lit_vc hK') ?_
    exact vcBinary_add_lit_u32 3 _ (by omega) hx32 hK
  rintro s5 ⟨hc5, hm5, ho5⟩
  -- `DROPBITS(2);`
  rcases s5 with ⟨regs5, stk5, m5, os5⟩
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits ((2 : Nat) : Int)) (n := 2) hc5
    (by dsimp only; omega) (ib_i32_ofInt_nat_num 2 (by omega))
    (fun s0 K _ _ _ _ hK => ib_lit_vc hK) (fun s6 hc6 hm6 ho6 => ?_)
  show k.normal (s6.exitBlock _ _)
  rw [exitBlock_same_len (hc6.regs_len.trans hrl.symm) (hc6.stack_len.trans hsl.symm)]
  refine hnorm _ ⟨_, sf, _, 3 + (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ 2, v.toNat,
    DecSt.step_blocks hst hc6 ?_ (by dsimp only; omega)
      (hmeasB _ _ (ho6.trans ho5) rfl (by dsimp only; omega)), hH, hlt, rfl,
    by omega, by omega, rfl, hv15⟩
  rw [hm6]; dsimp only at hm5 ⊢; rw [hm5, hblk1]

/-- `TABLE` case with only the repeat-tail obligation `RepTailVC` open. -/
theorem vc_table_case_final'' {ctx : IbCtx} {strict : Bool}
    (htail : RepTailVC ctx strict)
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
  vc_table_case_final' (tableRepeatArmVC_of (@rep_arm16 ctx strict)
    (@rep_arm1718 ctx strict 3 3 (· = 17) (Or.inl ⟨rfl, rfl⟩))
    (@rep_arm1718 ctx strict 7 11 (18 ≤ ·) (Or.inr ⟨rfl, rfl⟩)) htail) hm hk hr hinv hmode hg hbrk hlen

end Zlib.Proof.Infback
