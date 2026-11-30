import Zlib.Proof.Infback.Modes.Len.Len6

/-!
# `Zlib.Proof.InfbackModesLen7` — the literal arm `[54]` proved: `lenLitArmVC_holds`, `LenLitW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem lenLitArmVC_holds {ctx : IbCtx} {strict : Bool} : LenLitArmVC ctx strict := by
  intro n rv sf sv s k cv hc hmo hlt hb hhere hlen hme hbrk hg hnorm
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibLenLitA
  refine vc_here_op_eq0 hc hhere (fun _ => ?_) hnorm
  rw [vcStmtGen_block_cons_mk]
  have hG : ∀ s_g, GotoLeavePost ctx strict s_g →
      k.onGoto "inf_leave" (s_g.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s_g hgl => by
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  -- `ROOM();`
  refine ib_seq1 (fun s' => ∃ left1 put1 wh1, 1 ≤ left1 ∧ left1 ≤ 2 ^ ctx.ibw.wbits ∧
      IbCore ctx strict { rv with left := left1, put := put1 } { sf with whave := wh1 } sv s' ∧
      s'.os.readBudget = os.readBudget ∧ IbLenTables ctx s'.mem { sf with whave := wh1 })
    (fun _ => rfl) (fun _ => rfl)
    (vc_room hc hG (fun left' put' whave' s' h1 h2 hc' hbud hlt' =>
      ⟨left', put', whave', h1, h2, hc', hbud, hlt' hlt⟩)) ?_
  rintro s1 ⟨left1, put1, wh1, hl1, hl1w, hc1, hbud1, hlt1⟩
  have hwb15 := hc1.ibw_inv.2.2.2.2.1
  have hl32 : left1 < 2 ^ 32 := by
    have : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hwb15
    omega
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 : r1 = mkIbRegs ctx { rv with left := left1, put := put1 } := hc1.regs_eq
  have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
  subst hr1 hs1
  -- `*put++ = (unsigned char)(state->length);`
  let P' : Val := .ptr ctx.ibw.winBid
    (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left1 : Nat))).toInt + 1))
  refine ib_seq1 (fun s' => ∃ m2, s' = { regs := mkIbRegs ctx { rv with left := left1, put := P' }, stack := ctx.stkEnv, mem := m2, os := os1 } ∧
      MemMutRange m1 m2 ctx.ibw.winBid
        (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left1))
        (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left1) + 1) ∧
      (∃ wblk', m2.blocks ctx.ibw.winBid = some wblk' ∧
        ∃ u, wblk'.bytes (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left1)) = .byte u))
    (fun _ => rfl) (fun _ => rfl)
    (vc_lit_store hc1 hl1
      (show sf.length < 2 ^ 32 by rw [hlen]; exact Nat.lt_trans cv.val.isLt (by decide)) (fun m' hmut hby => ⟨m', rfl, hmut, hby⟩)) ?_
  rintro s2 ⟨m2, hs2, hmut2, hby2⟩
  subst hs2
  -- `left--;`
  refine ib_seq1 (fun s' => s' = { regs := mkIbRegs ctx { rv with left := left1 - 1, put := P' }, stack := ctx.stkEnv, mem := m2, os := os1 })
    (fun _ => rfl) (fun _ => rfl) (vc_left_dec hl1 hl32 rfl) ?_
  rintro s3 hs3
  subst hs3
  have hwin' := ib_win_after_store hc1.win_ok hc1.ibw_inv.2.2.2.2.2.1 hl1 hmut2 hby2
  have hc3 := hc1.step_win_mut { rv with left := left1 - 1, put := P' } hmut2 hwin'
    hc1.ret_ty hc1.len_ty hc1.from_ty hc1.copy_ty hc1.bits_le hc1.hold_lt hc1.have_lt hc1.in_buf
  have hlt3 : IbLenTables ctx m2 { sf with whave := wh1 } :=
    hlt1.of_nonwin (fun b hb => hmut2.2.1 b hb)
  -- `state->mode = LEN;`
  refine ib_seq1 (fun s' => IbCore ctx strict { rv with left := left1 - 1, put := P' }
        { ({ sf with whave := wh1 } : IbFields) with mode := MODE_LEN } sv s' ∧
      s'.os = os1 ∧ MemMutRange m2 s'.mem ctx.ibw.stBid 8 12)
    (fun _ => rfl) (fun _ => rfl)
    (vc_set_mode_mut hc3 rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN) (by decide)
      (fun s' hc' hos hmut => ⟨hc', hos, hmut⟩)) ?_
  rintro s4 ⟨hc4, hos4, hmut4⟩
  rcases s4 with ⟨r4, st4, m4, os4⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  show k.onBreak (SymState.exitBlock _ _ _)
  rw [exitBlock_same_len (hc4.regs_len.trans hrl.symm) (hc4.stack_len.trans hsl.symm)]
  have hlt4 : IbLenTables ctx m4 { sf with whave := wh1 } :=
    IbLenTables.of_st_memMut_below_codes (by decide) hc3.frame hc4.frame hc3.ibw_inv hc4.ibw_inv hmut4 hlt3
  have hLa : isActiveMode MODE_LEN := by decide
  refine hbrk _ (fun hs => ?_) ⟨_, _, _, hc4, fun _ => rfl, fun _ => by dsimp only; omega,
    fun _ => hlt4⟩
  rw [hc4.ibMeas_eq]
  simp only [hLa, ↓reduceIte]
  have h1 := hme hs
  dsimp only at hos4 ⊢
  rw [hos4]
  unfold infbackProgMeas at h1 ⊢
  rw [hbud1]
  dsimp only at h1
  omega

theorem lenLitW_holds {ctx : IbCtx} {strict : Bool} : LenLitW ctx strict :=
  lenLitW_of lenLitArmVC_holds

end Zlib.Proof.Infback
