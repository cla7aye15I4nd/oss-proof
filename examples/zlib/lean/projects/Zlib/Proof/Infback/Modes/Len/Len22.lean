import Zlib.Proof.Infback.Modes.Len.Len21

/-!
# `Zlib.Proof.InfbackModesLen22` — `LenSubBodyVC` proved; `LEN` with two open obligations
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem lenSubBodyVC_holds {ctx : IbCtx} {strict : Bool} : LenSubBodyVC ctx strict := by
  refine ⟨lenSubInv ctx strict, ibForMeas, ?_⟩
  intro n rv sf sv s k cv hc hmo hlt hhere hb1 hle hb8 hme hslot hsubp hop0 hop240 hk hg
  obtain ⟨used, op, bits, val, hpct, hcv, hop, hbits, hval, hent⟩ := hslot
  have hopn : cv.op.toNat = op := by rw [hcv]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hop)
  have hbitsn : cv.bits.toNat = bits := by
    rw [hcv]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hbits)
  have hvaln : cv.val.toNat = val := by rw [hcv]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hval)
  have h16 : cv.op.toNat &&& 16 = 0 := by
    rw [show (16 : Nat) = 240 &&& 16 by decide, ← Nat.and_assoc, hop240, Nat.zero_and]
  have h64 : cv.op.toNat &&& 64 = 0 := by
    rw [show (64 : Nat) = 240 &&& 64 by decide, ← Nat.and_assoc, hop240, Nat.zero_and]
  obtain ⟨hcntL, hbL, hopL, hpowL⟩ := CodeSlotEntryValid.link_count hent
    (by rw [← hopn]; exact h16) (by rw [← hopn]; exact h64) (by rw [← hopn]; exact hop0)
  obtain ⟨tb, toff, hlc⟩ : ∃ tb toff, sf.lencode = .ptr tb toff := by
    obtain ⟨_, _, _, _, ⟨_, _, _, hll, _⟩, _⟩ := hlt
    rcases hll with ⟨i, hp, _⟩ | ⟨b, _, hp, _⟩
    · exact ⟨_, _, hp⟩
    · exact ⟨_, _, hp⟩
  have hsub := hsubp tb toff hlc h16 h64 hop0
  have htb_stk := ib_lencode_not_stk hc.frame hlt hlc
  have htb_last : tb ≠ ctx.lastBid := fun h => htb_stk (h ▸ by simp [IbCtx.stkBlks])
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hstS : (m.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc.ibw_inv.1; rw [hb2]; rfl
  have hG : ∀ s_g, GotoLeavePost ctx strict s_g →
      k.onGoto "inf_leave" (s_g.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s_g hgl => by
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  unfold ibLenSubBodyA
  rw [vcStmtGen_block_cons_mk]
  -- `last = here;`
  refine ib_seq1 (fun s' => IbCore ctx strict rv sf { sv with last := some cv } s' ∧ s'.os = os ∧
      (∀ b, b ≠ ctx.lastBid → s'.mem.blocks b = m.blocks b)) (fun _ => rfl) (fun _ => rfl)
    (vc_last_assign hc hhere (fun s' a b c => ⟨a, b, c⟩)) ?_
  rintro s1 ⟨hc1, hos1, hbl1⟩
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 : r1 = mkIbRegs ctx rv := hc1.regs_eq
  have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
  subst hr1 hs1
  dsimp only at hos1 hbl1
  subst hos1
  have hinv0 : lenSubInv ctx strict n
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os1 }
      (ibForMeas { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os1 })
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os1 } :=
    ⟨rv, sf, { sv with last := some cv }, cv, tb, toff, used, hc1, rfl, hmo,
      IbLenTables.of_stk_step hc.frame hlt (fun b hb _ _ => hbl1 b (fun h => hb (h ▸ by simp [IbCtx.stkBlks])))
        hc1.ibw_inv (ib_st_not_stk ctx) hstS,
      hlc, PrefixCodeTable.congr_block (by rw [hlc]; rfl) (hbl1 _ htb_last) hpct,
      SubtableBitsPrefix.congr_block (hbl1 _ htb_last) (by rw [hvaln]; rw [hvaln] at hsub; exact hsub),
      by rw [hbitsn]; exact hbL, by rw [hopn]; exact hopL, by rw [hvaln]; exact hpowL,
      by rw [hvaln, hopn]; exact hcntL, by have := hlt.2.1; omega, hle,
      Or.inl (show rv.bits ≤ cv.bits.toNat + 7 by omega), hme, fun _ => ibForMeas_eq hc1.bits_le⟩
  refine ib_seq1 (lenSubExit ctx strict n) (fun _ => rfl) (fun _ => rfl)
    (vc_len_sub_for hinv0 hG (fun _ h => h)) ?_
  rintro s2 ⟨rv2, sf2, sv2, cv2, lv2, hc2, hhere2, hlast2, hmo2, hlt2, hb12, hle2, hlt8, hme2, hsl2⟩
  obtain ⟨_, _, _, ⟨⟨lblk, hlb, _⟩, hlcv⟩⟩ := hc2.stk_at
  obtain ⟨_, hl1, _⟩ := hlcv lv2 hlast2
  rcases s2 with ⟨r2, st2, m2, os2⟩
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr' (n := lv2.bits.toNat) hc2 (by omega) rfl
    (fun s0 K hreg _ hstk hmem _ hK => ib_read_last' hreg hstk (by rw [hmem]; exact hlb)
      (ib_fl_code ctx).2.1 (by rw [hmem]; exact hl1) (fun _ hp => by cases hp) hK)
    (fun s3 hc3 hm3 ho3 => ?_)
  show k.normal (s3.exitBlock _ _)
  rw [exitBlock_same_len (hc3.regs_len.trans hrl.symm) (hc3.stack_len.trans hsl.symm)]
  refine hk s3 ⟨_, sf2, sv2, cv2, hc3, hmo2, by rw [hm3]; exact hlt2, hhere2, hb12,
    by dsimp only; omega, by dsimp only; omega, fun hs => ?_, hsl2⟩
  rw [ho3]
  refine Nat.lt_of_le_of_lt ?_ (hme2 hs)
  unfold infbackProgMeas
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.sub_le _ _) _) _

/-- The `LEN` body with the two remaining obligations. -/
theorem vc_len_case'' {ctx : IbCtx} {strict : Bool}
    (hfast : LenFastBodyVC ctx strict) (htail : LenTailW ctx strict) :
    LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False) :=
  vc_len_case' hfast lenSubBodyVC_holds htail

end Zlib.Proof.Infback
