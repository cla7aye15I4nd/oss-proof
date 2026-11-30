import Zlib.Proof.Infback.Modes.Len.Len42

/-!
# `Zlib.Proof.InfbackModesLen43` — `[59]`: the distance root decode
`for (;;) { here = state->distcode[BITS(state->distbits)]; if ((unsigned)(here.bits) <= bits) break; PULLBYTE(); }`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def DistRootExit (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ P sf ∧ IbLenTables ctx s.mem sf ∧
    sv.here = some cv ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ 15 ∧ cv.bits.toNat ≤ rv.bits ∧
    rv.bits < cv.bits.toNat + 8 ∧ (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n) ∧
    (∃ used op bits val, PrefixCodeTable ctx.prog.tags s.mem sf.distcode sf.distbits used true ∧
      cv = ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩ ∧
      op < 256 ∧ bits < 256 ∧ val < 65536 ∧
      CodeSlotEntryValid true true used sf.distbits op bits val) ∧
    (∀ tb toff, sf.distcode = .ptr tb toff → cv.op.toNat &&& 16 = 0 → cv.op.toNat &&& 64 = 0 →
      cv.op.toNat ≠ 0 →
      SubtableBitsPrefix ctx.prog.tags s.mem tb (Int64.ofInt (toff.toInt + 4 * (cv.val.toNat : Int)))
        cv.op.toNat)

def distForInv (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (tb : BlockId) (toff : Int64)
    (_s0 : SymState) (n' : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv, IbCore ctx strict rv sf sv s1 ∧ sf.mode = MODE_LEN ∧ P sf ∧ IbLenTables ctx s1.mem sf ∧
    sf.distcode = .ptr tb toff ∧ rv.bits ≤ 22 ∧ PrefOKG ctx s1.mem tb toff sf.distbits rv.bits rv.hold ∧
    (strict = true → infbackProgMeas s1.os rv.have_ rv.bits < n) ∧ (strict = true → n' = 30 - rv.bits)

def distRootForA (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (tb : BlockId) (toff : Int64) : AnnStmt :=
  .forLoop none none none (.block [ibDistHereAssign, ibHereBreak, ibPullByteAnn])
    (distForInv ctx strict P n tb toff) ibForMeas

theorem ibSwitchList_len59 (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (tb : BlockId) (toff : Int64) :
    ibSwitchList.drop 59 = (distRootForA ctx strict P n tb toff).erase :: ibSwitchList.drop 60 := rfl

theorem vc_dist_root_for {ctx : IbCtx} {strict : Bool} {P : IbFields → Prop} {n : Nat} {tb : BlockId} {toff : Int64}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hmo : sf.mode = MODE_LEN) (hP : P sf) (hlt : IbLenTables ctx s.mem sf)
    (hlc : sf.distcode = .ptr tb toff) (hb7 : rv.bits ≤ 7)
    (hme : strict = true → infbackProgMeas s.os rv.have_ rv.bits < n)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ s', DistRootExit ctx strict P n s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (distRootForA ctx strict P n tb toff) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold distRootForA
  rw [vcStmtGen_forLoop_mk]
  refine ⟨?_, fun n' s1 hinv => ?_⟩
  · cases strict
    · exact ⟨rv, sf, sv, hc, hmo, hP, hlt, hlc, by omega, Or.inl hb7, hme, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, hc, hmo, hP, hlt, hlc, by omega, Or.inl hb7, hme, fun _ => ibForMeas_eq hc.bits_le⟩
  have hinv' : distForInv ctx strict P n tb toff
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os } n' s1 := by
    cases strict
    · rw [hinv.1]; exact hinv.2
    · exact hinv
  obtain ⟨rv1, sf1, sv1, hc1, hmo1, hP1, hlt1, hlc1, hb22, hpo1, hme1, hn1⟩ := hinv'
  have hrl := hc1.regs_len
  have hsl := hc1.stack_len
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  try dsimp only
  rw [vcStmtGen_block_cons_mk]
  have hlt1' := hlt1
  obtain ⟨_, _, hlb1, hlb10, _, ⟨lcnt, _, _, _, hpct1⟩⟩ := hlt1'
  have hctv1 := hpct1.1
  have hst_nstk : ctx.ibw.stBid ∉ ctx.stkBlks := by
    obtain ⟨h1, h2, h3⟩ := IbFrame.st_ne_stk ctx
    simp only [IbCtx.stkBlks, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h) <;>
      first | exact h1 h | exact h2 h | exact h3 h | exact h1 h.symm | exact h2 h.symm | exact h3 h.symm
  have hstS1 : (m1.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc1.ibw_inv.1; rw [hb2]; rfl
  have htbS : (m1.blocks tb).isSome = true := by
    rw [hlc1] at hctv1
    obtain ⟨_, _, _, _, b, o, blk, hp, hb, _⟩ := hctv1
    injection hp with e1 _; subst e1; rw [hb]; rfl
  have htb_stk : tb ∉ ctx.stkBlks := by
    rcases hlt1.2.2.2.2.2 with ⟨_, _, _, hll, _⟩
    rw [hlc1] at hll
    rcases hll with ⟨i, hp, _⟩ | ⟨b, hlu, hp, _⟩
    · injection hp with e1 _; subst e1; exact hst_nstk
    · injection hp with e1 _; subst e1
      rcases ctx.h.distfix_prop with ⟨b', blk_lf, hlu', hm0b, _⟩
      rw [hlu] at hlu'; cases hlu'
      have hne_err : tb ≠ ctx.os0.errnoBlk := fun he => by
        subst he; obtain ⟨eb, heb, hesz, _⟩ := ctx.h.base.errno_blk
        rw [hm0b] at heb; cases heb; omega
      exact fun hmem => ib_m0_ne_stk hc1.frame (Option.isSome_iff_exists.mpr ⟨_, hm0b⟩) hne_err hmem rfl
  have htb_here : tb ≠ ctx.hereBid := fun h => htb_stk (h ▸ by simp [IbCtx.stkBlks])
  have htb_next : tb ≠ ctx.nextBid := fun h => htb_stk (h ▸ by simp [IbCtx.stkBlks])
  -- `here = state->lencode[BITS(state->lenbits)];`
  refine ib_seq1 (fun s' => ∃ cv, IbCore ctx strict rv1 sf1 { sv1 with here := some cv } s' ∧
      s'.os = os1 ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ 15 ∧
      Sem.readVal ctx.prog.tags s'.mem tb
        (Int64.ofInt (toff.toInt + 4 * ((rv1.hold % 2 ^ sf1.distbits : Nat) : Int) + 1)) (.int .u8) =
        some (.int .u8 cv.bits) ∧
      Sem.readVal ctx.prog.tags s'.mem tb
        (Int64.ofInt (toff.toInt + 4 * ((rv1.hold % 2 ^ sf1.distbits : Nat) : Int))) (.int .u8) =
        some (.int .u8 cv.op) ∧
      Sem.readVal ctx.prog.tags s'.mem tb
        (Int64.ofInt (toff.toInt + 4 * ((rv1.hold % 2 ^ sf1.distbits : Nat) : Int) + 2)) (.int .u16) =
        some (.int .u16 cv.val) ∧
      (∃ op bits val, cv = ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩ ∧
        op < 256 ∧ bits < 256 ∧ val < 65536 ∧
        CodeSlotEntryValid true true lcnt sf1.distbits op bits val) ∧
      IbLenTables ctx s'.mem sf1 ∧ PrefOKG ctx s'.mem tb toff sf1.distbits rv1.bits rv1.hold ∧
      PrefixCodeTable ctx.prog.tags s'.mem sf1.distcode sf1.distbits lcnt true ∧
      s'.mem.blocks tb = m1.blocks tb)
    (fun _ => rfl) (fun _ => rfl)
    (vc_dist_here_assign_gen hc1 hlc1 (by omega) hctv1 (fun cv s' hc' hos hpres hb1 hb15 hrdx hro hrv hslot =>
      ⟨cv, hc', hos, hb1, hb15,
        (readVal_eq_of_blocks_eq _ (hpres _ htb_here) _ _).trans hrdx,
        (readVal_eq_of_blocks_eq _ (hpres _ htb_here) _ _).trans hro,
        (readVal_eq_of_blocks_eq _ (hpres _ htb_here) _ _).trans hrv,
        by obtain ⟨op, bits, val, h1, h2, h3, h4, h5⟩ := hslot
           refine ⟨op, bits, val, h1, h2, h3, h4, ?_⟩
           simpa [Nat.mod_lt _ (Nat.two_pow_pos sf1.distbits)] using h5,
        IbLenTables.of_stk_step hc1.frame hlt1
          (fun b hb _ _ => hpres b (fun h => hb (h ▸ by simp [IbCtx.stkBlks])))
          hc'.ibw_inv hst_nstk hstS1,
        hpo1.congr (hpres _ htb_here),
        PrefixCodeTable.congr_block (by rw [hlc1]; rfl) (hpres _ htb_here) hpct1,
        hpres _ htb_here⟩)) ?_
  rintro s2 ⟨cv, hc2, hos2, hb1, hb15, hrdx2, hro2, hrv2, hslot2, hlt2, hpo2, hpct2, htb2⟩
  -- `if ((unsigned)(here.bits) <= bits) break;`
  refine ib_seq1 (fun s' => s' = s2 ∧ rv1.bits < cv.bits.toNat) (fun _ => rfl) (fun _ => rfl)
    (vc_here_break hc2 rfl (fun hle => ?_) (fun hlt => ⟨rfl, hlt⟩)) ?_
  · show k.normal (s2.exitBlock _ _)
    rw [exitBlock_same_len (hc2.regs_len.trans hrl.symm) (hc2.stack_len.trans hsl.symm)]
    obtain ⟨op, bits, val, h1, h2, h3, h4, h5⟩ := hslot2
    have hopn : cv.op.toNat = op := by rw [h1]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h2)
    have hvaln : cv.val.toNat = val := by rw [h1]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h4)
    refine hk s2 ⟨rv1, sf1, _, cv, hc2, hmo1, hP1, hlt2, rfl, hb1, hb15, hle, hpo2.brk hrdx2 hb1,
      fun hs => by rw [hos2]; exact hme1 hs, ⟨lcnt, op, bits, val, hpct2, h1, h2, h3, h4, h5⟩,
      fun tb' toff' hl' h16 h64 h0 => ?_⟩
    rw [hlc1] at hl'
    injection hl' with e1 e2
    subst e1 e2
    obtain ⟨tb2, toff2, hp, _, hroot⟩ := hpct2.2
    rw [hlc1] at hp
    injection hp with e3 e4
    subst e3 e4
    have hcnt := (CodeSlotEntryValid.link_count h5 (by rw [← hopn]; exact h16) (by rw [← hopn]; exact h64)
      (by rw [← hopn]; exact h0)).1
    exact hroot _ (Nat.mod_lt _ (Nat.two_pow_pos _)) cv.op cv.bits cv.val hro2 hrdx2 hrv2 h16 h64 h0
      (by rw [hopn, hvaln]; exact hcnt)
  rintro s3 ⟨hs3, hlt3⟩
  subst s3
  -- `PULLBYTE();`
  rcases s2 with ⟨regs3, stk3, m3, os3⟩
  rw [vcStmtListGen_singleton_mk]
  have hb56 := hc2.bits_le
  have hstS3 : (m3.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc2.ibw_inv.1; rw [hb2]; rfl
  have htbS3 : (m3.blocks tb).isSome = true := by
    show (({ regs := regs3, stack := stk3, mem := m3, os := os3 } : SymState).mem.blocks tb).isSome = true
    rw [htb2]; exact htbS
  refine vc_pullbyte hc2 (by omega) (fun s_g hgl => ?_) (fun hv1 byte nx' s' hbyte hc' hpres hmeas => ?_)
  · obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    refine ⟨rfl, ?_⟩
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  · have htbeq : s'.mem.blocks tb = m3.blocks tb := hpres _ htb_next (hlt1.distcode_pk hlc1) htbS3
    have hlt' : IbLenTables ctx s'.mem sf1 :=
      IbLenTables.of_stk_step hc2.frame hlt2
        (fun b hb hk hS => hpres b (fun h => hb (h ▸ by simp [IbCtx.stkBlks])) hk hS)
        hc'.ibw_inv hst_nstk hstS3
    have hpct' := PrefixCodeTable.congr_block (by rw [hlc1]; rfl) htbeq hpct2
    have hpo' : PrefOKG ctx s'.mem tb toff sf1.distbits (rv1.bits + 8) (rv1.hold + byte * 2 ^ rv1.bits) := by
      obtain ⟨tb', toff', hp, hsub, _⟩ := hpct'.2
      rw [hlc1] at hp
      injection hp with e1 e2
      subst e1 e2
      exact PrefOKG.pull hsub ((readVal_eq_of_blocks_eq _ htbeq _ _).trans hrdx2) hlt3
    show (fun s2 => if strict = true then ibForMeas s2 < n' ∧ distForInv ctx strict P n tb toff _ (ibForMeas s2) s2
        else distForInv ctx strict P n tb toff _ 0 s2) (s'.exitBlock _ _)
    rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
    have hme' : strict = true → infbackProgMeas s'.os hv1 (rv1.bits + 8) < n :=
      fun hs => Nat.lt_of_le_of_lt (hmeas hs) (by have h := hme1 hs; rw [← hos2] at h; exact h)
    rcases s' with ⟨r', st', m', o'⟩
    have hr' : r' = mkIbRegs ctx _ := hc'.regs_eq
    have hs' : st' = ctx.stkEnv := hc'.stack_eq
    subst hr' hs'
    have hmeq := ibForMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m') (os := o') hc'.bits_le
    cases strict
    · exact ⟨_, _, _, hc', hmo1, hP1, hlt', hlc1, by dsimp only; omega, hpo', hme', fun h => Bool.noConfusion h⟩
    · refine ⟨?_, _, _, _, hc', hmo1, hP1, hlt', hlc1, by dsimp only; omega, hpo', hme', fun _ => hmeq⟩
      rw [hmeq, hn1 rfl]; dsimp only; omega

end Zlib.Proof.Infback
