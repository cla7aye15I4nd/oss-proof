import Zlib.Proof.Inflate.Main.Len.Lit

/-!
# `Zlib.Proof.InflateMainLenLitStep` — `lna_lit`: the LIT arm of the main switch (no hypotheses)
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem ln_prog_dec (l h b : Nat) (hl : 1 ≤ l) (hh : h < 2 ^ 32) (hb : b ≤ 39) :
    ifProg (l - 1) h b < ifProg l h b :=
  ifProg_lt_left (by omega) hh hb

theorem ln_step_lit {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hK : IfStepK ctx strict n kp) (hh : IfHead ctx rv sf sv s)
    (hmode : sf.mode.toNat = 16205) (hn : strict = true → n = ifMeas ctx s) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s lnLitAnn := by
  have hc := hh.core
  have hnb : sf.mode.toNat ≠ M_BAD := by rw [hmode]; decide
  have hret : rv.ret = .int .i32 0 := hh.ret0 hnb
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      rw [hmode] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hc.out_le hge
  have hl32 : rv.left < 2 ^ 32 := hc.left_lt
  have hm0 : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits := hc.ifMeas_eq'
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  simp only [lnLitAnn, lnLitHead, List.cons_append, List.nil_append]
  rw [vcStmtListGen_cons_mk]
  refine ln_vc_left0 rfl hl32 (fun h0 => ⟨rfl, hK.2 _ ⟨rv, sf, sv, hc, hh.inv, hh.ghost, hh.msg,
      ⟨0, hret, fun _ => Or.inr (Or.inl ⟨h0, hout_eq⟩), Or.inl rfl⟩,
      fun r hr h1 _ _ => by rw [hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide),
      hh.lf⟩⟩) (fun hnz => ?_)
  have hpos : 0 < rv.left := Nat.pos_of_ne_zero hnz
  obtain ⟨ob, oo, po, blk, hno, hput, hb, hperm, hoo0, hsz, hpo, hpo0, hpob⟩ := hc.out_buf.put_bounds hpos
  have hA : 0 < ctx.availOut0 := by have := hc.left_le; have := hc.out_le; omega
  have hpb : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  obtain ⟨hne_own, hne_sb, _⟩ := ctx.out_foreign hA ob hpb
  have hne_st : ob ≠ ctx.iw.stBid := fun h => hne_own (h ▸ ctx.st_mem_owned)
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine ln_vc_lit_store hc hput hb hperm hpo0 (by omega) (fun m' hmut hbyte => ?_)
  -- the new core after the byte store
  have hlo : oo.toInt.toNat + (ctx.availOut0 - rv.left) ≤ po.toInt.toNat := by omega
  have hc1 : IfCore ctx rv sf sv { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } :=
    hc.step_out_mut hmut hno hA hlo (by omega) (by rw [hb]; rfl) (fun _ => BytesConcAt.of_byte1 hbyte)
  have hob' := hc.out_buf.step_mut hmut hno hlo
  obtain ⟨blk', hb', u, hu⟩ := hbyte
  have hrd1 : Readable m' (.ptr ob po) 1 := by
    obtain ⟨blk2, hb2, hmeta, _⟩ := hmut.2.2 blk hb
    rw [hb'] at hb2; cases hb2
    refine ⟨ob, po, blk', rfl, hb', inBounds_iff.mpr ⟨hpo0, by have := hmeta.1; omega⟩, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; exact ⟨u, by rw [Nat.add_zero]; exact hu⟩
  have hob2 := hob'.advance hput hpos hpos (by rw [hput]; exact hrd1)
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine ln_vc_left_dec (rv := { rv with put := .ptr ob (Int64.ofInt (po.toInt + 1)) }) hpos hl32 ?_
  dsimp only
  have hc2 := hc1.with_regs { rv with put := .ptr ob (Int64.ofInt (po.toInt + 1)), left := rv.left - 1 }
    hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le hc.hold_lt hc.in_eq
    (by have := hc.left_le; dsimp only; omega) hc.out_le hc1.in_buf hob2
  rw [vcStmtListGen_cons_mk]
  have henum : Sem.enumConst? ctx.prog.tags "LEN" = some ((16200 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_LEN
  refine vc_set_mode_mut hc2 rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
    henum (by decide) (fun s3 hc3 _ hr3 hs3 hmut3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  simp only at hr3 hs3
  subst hr3 hs3
  dsimp only
  refine vcStmtListGen_break_cons ?_
  -- the shared head at the new state
  have hrw : ∀ b', m.blocks ob = some b' → b'.perm = .rw := fun b' hb'' => by
    rw [hb] at hb''; cases hb''; exact hperm
  have inv1 := InflateStateInv.step_out hh.inv hmut hA hpb hrw
  have hmd1 : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16205 := by
    rw [hc1.readNat_mode, hmode]
  have inv3 := ln_inv_mode_len inv1 hmut3 hmd1 (by decide)
    (by rw [hc3.readNat_mode]; rfl) (Or.inr rfl)
  have hsb1 : m'.blocks ctx.sb = m.blocks ctx.sb := hmut.2.1 _ (fun h => hne_sb h.symm)
  have hsb3 : m3.blocks ctx.sb = m.blocks ctx.sb := (hmut3.2.1 _ ctx.sb_ne_st).trans hsb1
  have hmsg1 := hh.msg.step_rw hmut hne_sb hrw
  have hmsg3 : IfMsgOk ctx m3 := IfMsgOk.of_pres hmsg1 (hmut3.2.1 _ ctx.sb_ne_st)
    (fun b blk hb hk => hmut3.2.1 b (hc1.glob_ne_st hb hk))
  have hle := hc.in_buf.1
  have hg' : IfGhost ctx { rv with put := .ptr ob (Int64.ofInt (po.toInt + 1)), left := rv.left - 1 }
      { sf with mode := BitVec.ofNat 32 16200 } := by
    refine ⟨fun hm0' hb0' hhv' => ?_, fun hlt => ?_⟩
    · have := (hh.ghost.noInput hm0' hb0' hhv').2.2
      rw [hmode] at this; unfold M_HEAD M_TYPEDO at this; omega
    · dsimp only at hlt; omega
  have hh3 := IfHead.step_nonExtra (hent := by dsimp only; decide) hh hc3 inv3 hg' hmsg3
    (fun _ => hret) rfl ⟨by dsimp only; decide, by dsimp only; decide⟩
    (fun b hbh => by
      have hbt := (hh.headBlk_ok hbh).2.1
      have hbo : b ≠ ob := fun he => by
        subst he
        exact (ctx.hheadBlks b (hh.headBlk_mIn hbh)).2.2.2.1 hA hpb
      rw [hmut3.2.1 b hbt, hmut.2.1 b hbo])
    (IfLeaveFacts.step hh.lf (Or.inl (by dsimp only; decide)) rfl (IfTotals.of_sb_eq hh.lf.2.2 hsb3)
      (IfOutUnch.of_ne (by have := hc.left_le; have := hc.out_le; dsimp only; omega))
      ((hh.lf.1.2.2.1.step_rw hmut hne_sb hrw).congr (readField?_congr_block _ (hmut3.2.1 _ ctx.sb_ne_st))
        (fun b blk hb hk _ => hmut3.2.1 b (hc1.glob_ne_st hb hk))))
  refine hK.1 _ _ _ _ hh3 (fun hs => ?_)
  rw [hc3.ifMeas_eq', hn hs, hm0]
  refine ifMeasOf_lt_of_prog (by rw [hmode]; decide) ?_
  dsimp only
  exact ln_prog_dec _ _ _ hpos hc.have_lt hc.bits_le

/-- The LIT arm (entry at `case LIT:`, switch item 169). -/
theorem lna_lit {ctx : IfCtx} {strict : Bool} :
    IfArmOK ctx strict (ifSwitchList.drop 170) 16205 :=
  IfArmOK.of_list lnLitAnn ln_erase_lit
    (fun _ _ _ _ _ _ hK _ hh hm hn => ln_step_lit hK hh hm hn)

end Zlib.Proof.InflateMain.Len
