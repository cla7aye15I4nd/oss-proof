import Zlib.Proof.Infback.Modes.Len.Len39

/-!
# `Zlib.Proof.InfbackModesLen40` — `[58]`: `if (state->extra != 0) { NEEDBITS(state->extra);
state->length += BITS(state->extra); DROPBITS(state->extra); }`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Post of `[58]` (also the `false` branch): some `IbCore` with the same `mode`, tables, and
`here`, `bits ≤ 7`, memory only changed inside `state` below the code tables, measure not
increased. -/
def LenExtPost (ctx : IbCtx) (strict : Bool) (rv : IbRegs) (sf : IbFields) (sv : IbStkVals)
    (s0 s : SymState) : Prop :=
  ∃ rv' sf' sv', IbCore ctx strict rv' sf' sv' s ∧ rv'.bits ≤ 7 ∧ sv'.here = sv.here ∧
    sf'.mode = sf.mode ∧ sf'.lencode = sf.lencode ∧ sf'.distcode = sf.distcode ∧
    sf'.lenbits = sf.lenbits ∧ sf'.distbits = sf.distbits ∧ sf'.whave = sf.whave ∧
    sf'.offset = sf.offset ∧ (sf.length ≤ sf'.length ∧ sf'.length < 2 ^ 32) ∧ rv'.left = rv.left ∧ rv'.put = rv.put ∧
    IbLenTables ctx s.mem sf' ∧
    (strict = true → infbackProgMeas s.os rv'.have_ rv'.bits ≤ infbackProgMeas s0.os rv.have_ rv.bits)

set_option maxHeartbeats 1000000 in
theorem vc_len_extra_if {ctx : IbCtx} {strict : Bool} {nFn : SymState → Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hb7 : rv.bits ≤ 7) (hx : sf.extra ≤ 15)
    (hlt : IbLenTables ctx s.mem sf) (hlen : sf.length < 2 ^ 16)
    (hnFn : ∀ s', nFn s' = sf.extra)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ s', LenExtPost ctx strict rv sf sv s s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (ibLenExtraIfA ctx strict nFn) := by
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  have hc0 := hc
  have hsome : (s.mem.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc.ibw_inv.1; rw [hb2]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hG : ∀ s_g, GotoLeavePost ctx strict s_g →
      k.onGoto "inf_leave" (s_g.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s_g hgl => by
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  unfold ibLenExtraIfA
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine ib_read_extra hc0 (by omega) (by simp) ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  refine ib_vcBinary_int ⟨trivial, ib_vcBranch_int ?_ ?_⟩
  rotate_left
  · exact hk _ ⟨rv, sf, sv, hc0, hb7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, by omega⟩, rfl, rfl, hlt,
      fun _ => Nat.le_refl _⟩
  rw [vcStmtGen_block_cons_mk]
  have hnbv : valIntNum IntKind.u32 (BitVec.ofNat 32 sf.extra) = (sf.extra : Int) := by
    show ((BitVec.ofNat 32 sf.extra).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- `NEEDBITS(state->extra);`
  refine ib_seq1 (fun s' => ∃ rv1 nx1, IbCore ctx strict rv1 sf { sv with next := nx1 } s' ∧
      sf.extra ≤ rv1.bits ∧ rv1.bits ≤ max rv.bits (sf.extra + 7) ∧
      rv1.left = rv.left ∧ rv1.put = rv.put ∧
      s'.mem.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid ∧
      (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (m.blocks b).isSome = true → s'.mem.blocks b = m.blocks b) ∧
      (strict = true → infbackProgMeas s'.os rv1.have_ rv1.bits ≤ infbackProgMeas os rv.have_ rv.bits))
    (fun _ => rfl) (fun _ => rfl)
    (vc_needbits (nValFn := nFn) (ik := .u32) (nbv := BitVec.ofNat 32 sf.extra) hc
      (by rw [hnFn]; omega) (by rw [hnFn]; exact hnbv)
      (fun rv1 sv1 s1 K hc1 _ _ _ hK => ib_read_extra hc1 (by omega) (by simp) hK)
      hG
      (fun rv' nx' s' hc' hlo hhi heqs hpres hpm => ⟨rv', nx', hc', by rw [hnFn] at hlo; exact hlo,
        by rw [hnFn] at hhi; exact hhi, heqs.2.2.2.2.1, heqs.2.2.2.2.2,
        hpres _ (IbFrame.st_ne_stk ctx).1 (Or.inr (Or.inl rfl)) hsome, hpres, hpm⟩)) ?_
  rintro s1 ⟨rv1, nx1, hc1, hlo1, hhi1, hleft1, hput1, hblk1, hpres1, hpm1⟩
  -- `state->length += BITS(state->extra);`
  have hmod : rv1.hold % 2 ^ sf.extra < 2 ^ 15 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hx)
  refine ib_seq1 (fun s' => ∃ m3, s' = { s1 with mem := m3 } ∧
      MemMutRange s1.mem m3 ctx.ibw.stBid 108 112 ∧
      IbCore ctx strict rv1 { sf with length := sf.length + rv1.hold % 2 ^ sf.extra }
        { sv with next := nx1 } { s1 with mem := m3 })
    (fun _ => rfl) (fun _ => rfl)
    (vc_len_add_bits hc1 (by omega) (by omega) (fun m3 hmut hc3 => ⟨m3, rfl, hmut, hc3⟩)) ?_
  rintro s2 ⟨m3, rfl, hmut2, hc2⟩
  -- `DROPBITS(state->extra);`
  rcases s1 with ⟨regs1, stk1, mem1, os1⟩
  rw [vcStmtListGen_singleton_mk]
  obtain ⟨stblk2, hstb2, _⟩ := hc2.ibw_inv.1
  have hrd2 := hc2.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (show sf.extra < 2 ^ 32 by omega)
  refine vc_dropbits_expr' hc2 hlo1 hnbv
    (fun s0 K hreg hlu hstk hmem _ hK => ib_read_state_u32' hlu (by rw [hmem]; exact ⟨stblk2, hstb2⟩)
      (ib_fl_extra ctx) (by rw [hmem]; exact hrd2) (by simp) hK) (fun s5 hc5 hm5 ho5 => ?_)
  show k.normal (s5.exitBlock _ _)
  rw [exitBlock_same_len (hc5.regs_len.trans hrl.symm) (hc5.stack_len.trans hsl.symm)]
  refine hk _ ⟨_, _, _, hc5, by dsimp only; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_add_right _ _, by dsimp only; omega⟩,
    hleft1, hput1, ?_, ?_⟩
  · rw [hm5]
    have hf1 := hc1.frame
    have hf2 := hc2.frame
    dsimp only at hf1 hf2 hmut2 ⊢
    refine IbLenTables.of_st_memMut_below_codes (by decide) hf1 hf2 hc1.ibw_inv hc2.ibw_inv hmut2 ?_
    have hst : ctx.ibw.stBid ∉ ctx.stkBlks := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.st_ne_stk ctx
      simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact h3 h
      · exact h2 h
      · exact h1 h
    exact IbLenTables.of_stk_step hc0.frame hlt
      (fun b hb hk hs => hpres1 b (fun h => hb (h ▸ by simp [IbCtx.stkBlks])) hk hs) hc1.ibw_inv hst hsome
  · intro hs
    rw [ho5]
    have h1 := hpm1 hs
    dsimp only at h1 ⊢
    unfold infbackProgMeas at h1 ⊢
    omega

end Zlib.Proof.Infback
