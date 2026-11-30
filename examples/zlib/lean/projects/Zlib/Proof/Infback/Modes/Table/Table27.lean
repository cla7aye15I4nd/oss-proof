import Zlib.Proof.Infback.Modes.Table.Table26

/-!
# `Zlib.Proof.InfbackModesTable27` — the `17` / `18` repeat arms:
`NEEDBITS(here.bits + k); DROPBITS(here.bits); len = 0; copy = base + BITS(k); DROPBITS(k);`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem rep_arm1718 {ctx : IbCtx} {strict : Bool} {kb base : Nat} {P : Nat → Prop}
    (hkb : (kb = 3 ∧ base = 3) ∨ (kb = 7 ∧ base = 11)) :
    RepArmVC ctx strict (ibArm1718 ctx strict kb base) P := by
  have hkb7 : kb ≤ 7 := by omega
  have hbase : base + 2 ^ kb ≤ 139 := by rcases hkb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hbase1 : 1 ≤ base := by omega
  intro M N1 N2 H0 rv sf sv s k cv hst hlt hN hH hhere hle hb8 _ hnorm hbrk hg
  have hc := hst.1
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  have hb22 := hst.2.2.2.2.1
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
  have hsome : (m.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc.ibw_inv.1; rw [hb2]; rfl
  unfold ibArm1718 ibRepNeed
  rw [vcStmtGen_block_cons_mk]
  -- `NEEDBITS(here.bits + k);`
  refine ib_seq1 (fun s' => ∃ rv1 nx1, IbCore ctx strict rv1 sf { sv with next := nx1 } s' ∧
      cv.bits.toNat + kb ≤ rv1.bits ∧ rv1.bits ≤ max rv.bits (cv.bits.toNat + kb + 7) ∧
      s'.mem.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid ∧
      (strict = true → infbackProgMeas s'.os rv1.have_ rv1.bits ≤ infbackProgMeas os rv.have_ rv.bits))
    (fun _ => rfl) (fun _ => rfl)
    (vc_needbits (nValFn := fun s => hereBitsOf ctx s + kb) (ik := .i32)
      (nbv := BitVec.ofNat 32 (cv.bits.toNat + kb)) hc
      (by show hereBitsOf ctx _ + kb ≤ 32; rw [hhb]; omega)
      (by show _ = ((hereBitsOf ctx _ + kb : Nat) : Int); rw [hhb]; exact ib_i32_ofNat_num _ (by omega))
      (fun rv1 sv1 s1 K hc1 hh1 _ _ hK => ib_here_bits_plus hc1 (hh1.trans hhere) (by omega) hK)
      hG
      (fun rv' nx' s' hc' hlo hhi _ hpres hpm => ⟨rv', nx', hc', by simpa only [hhb] using hlo,
        by simpa only [hhb] using hhi, hpres _ (IbFrame.st_ne_stk ctx).1 (Or.inr (Or.inl rfl)) hsome, hpm⟩)) ?_
  rintro s1 ⟨rv1, nx1, hc1, hlo1, hhi1, hblk1, hpm1⟩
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
  -- `len = 0;`
  refine ib_seq1 (fun s' => IbCore ctx strict
      { rv1 with hold := rv1.hold / 2 ^ cv.bits.toNat, bits := rv1.bits - cv.bits.toNat, len := .int .u32 (BitVec.ofNat 32 0) } sf
      { sv with next := nx1 } s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_set_len_zero hc2 (fun s' h a b => ⟨h, a.trans hm2, b.trans ho2⟩)) ?_
  rintro s3 ⟨hc3, hm3, ho3⟩
  -- `copy = base + BITS(k);`
  have hh3 : rv1.hold / 2 ^ cv.bits.toNat < 2 ^ 64 := by
    have h1 := hc3.hold_lt; have h2 := hc3.bits_le
    dsimp only at h1 h2
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ kb < 2 ^ kb := Nat.mod_lt _ (Nat.two_pow_pos kb)
  have hx32 : (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ kb < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  refine ib_seq1 (fun s' => IbCore ctx strict
      { rv1 with hold := rv1.hold / 2 ^ cv.bits.toNat, bits := rv1.bits - cv.bits.toNat, len := .int .u32 (BitVec.ofNat 32 0), copy := .int .u32 (BitVec.ofNat 32 (base + (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ kb)) } sf
      { sv with next := nx1 } s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_set_copy hc3 (fun K mv mh hmv hK => ?_) (fun s' h a b => ⟨h, a.trans hm3, b.trans ho3⟩)) ?_
  · rcases s3 with ⟨regs3, stk3, m3, os3⟩
    rw [vcExprR_binary_mk]
    refine ib_lit_vc ?_
    try dsimp only
    unfold ibBitsE
    refine vc_bits_expr (n := kb) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits (kb : Int))
      hc3.regs_eq hh3 (by omega) (ib_i32_ofInt_nat_num kb (by omega)) hmv
      (fun K' hK' => ib_lit_vc hK') ?_
    exact vcBinary_add_lit_u32 base _ (by omega) hx32 hK
  rintro s4 ⟨hc4, hm4, ho4⟩
  -- `DROPBITS(k);`
  rcases s4 with ⟨regs4, stk4, m4, os4⟩
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits (kb : Int)) (n := kb) hc4
    (by dsimp only; omega) (ib_i32_ofInt_nat_num kb (by omega))
    (fun s0 K _ _ _ _ hK => ib_lit_vc hK) (fun s5 hc5 hm5 ho5 => ?_)
  show k.normal (s5.exitBlock _ _)
  rw [exitBlock_same_len (hc5.regs_len.trans hrl.symm) (hc5.stack_len.trans hsl.symm)]
  refine hnorm _ ⟨_, sf, _, base + (rv1.hold / 2 ^ cv.bits.toNat) % 2 ^ kb, 0,
    DecSt.step_blocks hst hc5 ?_ (by dsimp only; omega) (fun hs => ?_), hH, hlt, rfl,
    by omega, by omega, rfl, by omega⟩
  · rw [hm5]; dsimp only at hm4 ⊢; rw [hm4, hblk1]
  · rw [ho5]; dsimp only at ho4 ⊢; rw [ho4]
    refine Nat.le_trans ?_ (Nat.le_trans (hpm1 hs) (hme hs))
    unfold infbackProgMeas
    exact Nat.add_le_add_left (Nat.add_le_add_left (by omega) _) _

end Zlib.Proof.Infback
