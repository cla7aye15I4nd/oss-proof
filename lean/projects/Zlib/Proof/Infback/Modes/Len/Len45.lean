import Zlib.Proof.Infback.Modes.Len.Len44

/-!
# `Zlib.Proof.InfbackModesLen45` — the second-level distance lookup `for (;;)` of `[60]`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_distcode_not_stk {ctx : IbCtx} {m : Mem} {os : OSState} {sf : IbFields} {tb : BlockId}
    {toff : Int64} (hf : IbFrame ctx m os) (hlt : IbLenTables ctx m sf)
    (hlc : sf.distcode = .ptr tb toff) : tb ∉ ctx.stkBlks := by
  rcases hlt.2.2.2.2.2 with ⟨_, _, _, hll, _⟩
  rw [hlc] at hll
  rcases hll with ⟨i, hp, _⟩ | ⟨b, hlu, hp, _⟩
  · injection hp with e1 _; subst e1; exact ib_st_not_stk ctx
  · injection hp with e1 _; subst e1
    rcases ctx.h.distfix_prop with ⟨b', blk_lf, hlu', hm0b, _⟩
    rw [hlu] at hlu'; cases hlu'
    have hne_err : tb ≠ ctx.os0.errnoBlk := fun he => by
      subst he; obtain ⟨eb, heb, hesz, _⟩ := ctx.h.base.errno_blk
      rw [hm0b] at heb; cases heb; omega
    exact fun hmem => ib_m0_ne_stk hf (Option.isSome_iff_exists.mpr ⟨_, hm0b⟩) hne_err hmem rfl

def distSubInv (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (_s0 : SymState) (n' : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv lv tb toff used, IbCore ctx strict rv sf sv s1 ∧ sv.last = some lv ∧ sf.mode = MODE_LEN ∧ P sf ∧
    IbLenTables ctx s1.mem sf ∧ sf.distcode = .ptr tb toff ∧
    PrefixCodeTable ctx.prog.tags s1.mem sf.distcode sf.distbits used true ∧
    SubtableBitsPrefix ctx.prog.tags s1.mem tb (Int64.ofInt (toff.toInt + 4 * (lv.val.toNat : Int)))
      lv.op.toNat ∧
    lv.bits.toNat = sf.distbits ∧ lv.op.toNat + sf.distbits ≤ 15 ∧ 2 ^ sf.distbits ≤ lv.val.toNat ∧
    lv.val.toNat + 2 ^ lv.op.toNat ≤ used ∧ rv.bits ≤ 22 ∧ lv.bits.toNat ≤ rv.bits ∧
    PrefOKS ctx s1.mem tb (Int64.ofInt (toff.toInt + 4 * (lv.val.toNat : Int))) lv.bits.toNat lv.op.toNat
      rv.bits rv.hold ∧
    (strict = true → infbackProgMeas s1.os rv.have_ rv.bits < n) ∧ (strict = true → n' = 30 - rv.bits)

theorem ib_dist_op_ne0 {c r op bits val : Nat} (h : CodeSlotEntryValid false true c r op bits val) :
    op ≠ 0 := by
  intro h0
  subst h0
  rcases h with ⟨_, _, _, hbody⟩
  simp at hbody

/-- `lenSubExit` for the distance table, with an extra field invariant `P` and `op ≠ 0`. -/
def distSubExit (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv lv, IbCore ctx strict rv sf sv s ∧ sv.here = some cv ∧ sv.last = some lv ∧
    sf.mode = MODE_LEN ∧ P sf ∧ IbLenTables ctx s.mem sf ∧ 1 ≤ cv.bits.toNat ∧
    lv.bits.toNat + cv.bits.toNat ≤ rv.bits ∧ rv.bits < lv.bits.toNat + cv.bits.toNat + 8 ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n) ∧ IbSlotOK cv ∧ cv.op.toNat ≠ 0

theorem vc_dist_sub_for {ctx : IbCtx} {strict : Bool} {P : IbFields → Prop} {n : Nat} {k : ContPost} {s : SymState}
    (hinv0 : distSubInv ctx strict P n s (ibForMeas s) s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ s', distSubExit ctx strict P n s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s
      (.forLoop none none none (.block [ibDistSubHereAssign, ibSubBreak, ibPullByteAnn])
        (distSubInv ctx strict P n) ibForMeas) := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_forLoop_mk]
  refine ⟨?_, fun n' s1 hinv => ?_⟩
  · cases strict
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
        b15, b16, _⟩ := hinv0
      exact ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
        b15, b16, fun h => Bool.noConfusion h⟩
    · exact hinv0
  have hinv' : distSubInv ctx strict P n { regs := regs, stack := stk, mem := m, os := os } n' s1 := by
    cases strict
    · rw [hinv.1]; exact hinv.2
    · exact hinv
  obtain ⟨rv1, sf1, sv1, lv, tb, toff, used, hc1, hlast1, hmo1, hP1, hlt1, hlc1, hpct1, hsub1, hLb1, hLop1,
    hpow1, hcnt1, hb221, hLle1, hpo1, hme1, hn1⟩ := hinv'
  have hrl := hc1.regs_len
  have hsl := hc1.stack_len
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  try dsimp only
  rw [vcStmtGen_block_cons_mk]
  have hlb10 := hlt1.2.2.2.1
  have hctv1 := hpct1.1
  have hctv1' := hctv1
  rw [hlc1] at hctv1'
  obtain ⟨_, _, _, _, tbX, toffX, tblk, hp0, htb0, htin, _, _⟩ := hctv1'
  injection hp0 with e1 e2
  subst e1 e2
  obtain ⟨hto0, htsz⟩ := inBounds_iff.mp htin
  have htlim := tblk.sizeLt
  rw [ptrDiffLimit_val] at htlim
  have hstS1 : (m1.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨b2, hb2, _⟩ := hc1.ibw_inv.1; rw [hb2]; rfl
  have htbS : (m1.blocks tb).isSome = true := by rw [htb0]; rfl
  have htb_stk := ib_distcode_not_stk hc1.frame hlt1 hlc1
  have htb_here : tb ≠ ctx.hereBid := fun h => htb_stk (h ▸ by simp [IbCtx.stkBlks])
  have htb_next : tb ≠ ctx.nextBid := fun h => htb_stk (h ▸ by simp [IbCtx.stkBlks])
  let soff : Int64 := Int64.ofInt (toff.toInt + 4 * (lv.val.toNat : Int))
  have hoff : ∀ j : Nat, Int64.ofInt (toff.toInt + 4 * ((lv.val.toNat + j : Nat) : Int) + 1) =
      Int64.ofInt (soff.toInt + 4 * (j : Int) + 1) := fun j =>
    ib_sub_off (sz := used) hto0 (by omega) (by have := Nat.two_pow_pos lv.op.toNat; omega) 1
  have hLop : lv.bits.toNat + lv.op.toNat ≤ 15 := by omega
  -- `here = state->lencode[last.val + (BITS(last.bits + last.op) >> last.bits)];`
  refine ib_seq1 (fun s' => ∃ cv, IbCore ctx strict rv1 sf1 { sv1 with here := some cv } s' ∧
      s'.os = os1 ∧ 1 ≤ cv.bits.toNat ∧ sf1.distbits + cv.bits.toNat ≤ 15 ∧
      Sem.readVal ctx.prog.tags s'.mem tb
        (Int64.ofInt (soff.toInt + 4 * ((subIdx lv.bits.toNat lv.op.toNat rv1.hold : Nat) : Int) + 1))
        (.int .u8) = some (.int .u8 cv.bits) ∧
      IbLenTables ctx s'.mem sf1 ∧
      PrefixCodeTable ctx.prog.tags s'.mem sf1.distcode sf1.distbits used true ∧
      SubtableBitsPrefix ctx.prog.tags s'.mem tb soff lv.op.toNat ∧
      PrefOKS ctx s'.mem tb soff lv.bits.toNat lv.op.toNat rv1.bits rv1.hold ∧
      s'.mem.blocks tb = m1.blocks tb ∧ IbSlotOK cv ∧ cv.op.toNat ≠ 0)
    (fun _ => rfl) (fun _ => rfl)
    (vc_dist_sub_here_assign hc1 hlc1 (by omega) hctv1 hlast1 hLop hcnt1
      (fun cv s' hc' hos hpres hb1 _ hrdx hslot => by
        obtain ⟨op, bits, val, h1, hop5, h3, hval5, h5⟩ := hslot
        have hnr : ¬ (lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv1.hold < 2 ^ sf1.distbits) := by
          omega
        simp only [hnr, decide_false] at h5
        have hsum := h5.2.2.1
        simp only [Bool.false_eq_true, ↓reduceIte] at hsum
        have hbn : cv.bits.toNat = bits := by
          rw [h1]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h3)
        refine ⟨cv, hc', hos, hb1, by omega, ?_,
          IbLenTables.of_stk_step hc1.frame hlt1
            (fun b hb _ _ => hpres b (fun h => hb (h ▸ by simp [IbCtx.stkBlks])))
            hc'.ibw_inv (ib_st_not_stk ctx) hstS1,
          PrefixCodeTable.congr_block (by rw [hlc1]; rfl) (hpres _ htb_here) hpct1,
          SubtableBitsPrefix.congr_block (hpres _ htb_here) hsub1,
          hpo1.congr (hpres _ htb_here), hpres _ htb_here,
          by rw [h1]; exact IbSlotOK.of_entry h5 hop5 hval5 (fun h => Bool.noConfusion h),
          by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop5]; exact ib_dist_op_ne0 h5⟩
        rw [← hoff]
        exact (readVal_eq_of_blocks_eq _ (hpres _ htb_here) _ _).trans hrdx)) ?_
  rintro s2 ⟨cv, hc2, hos2, hb1, hsum2, hrd2, hlt2, hpct2, hsub2, hpo2, htb2, hsl2, hop2⟩
  -- `if ((unsigned)(last.bits + here.bits) <= bits) break;`
  refine ib_seq1 (fun s' => s' = s2 ∧ rv1.bits < lv.bits.toNat + cv.bits.toNat) (fun _ => rfl)
    (fun _ => rfl) (vc_sub_break hc2 rfl hlast1 (fun hle => ?_) (fun hlt => ⟨rfl, hlt⟩)) ?_
  · show k.normal (s2.exitBlock _ _)
    rw [exitBlock_same_len (hc2.regs_len.trans hrl.symm) (hc2.stack_len.trans hsl.symm)]
    exact hk s2 ⟨rv1, sf1, _, cv, lv, hc2, rfl, hlast1, hmo1, hP1, hlt2, hb1, hle, hpo2.brk hrd2 hb1,
      fun hs => by rw [hos2]; exact hme1 hs, hsl2, hop2⟩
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
        hc'.ibw_inv (ib_st_not_stk ctx) hstS3
    have hpct' := PrefixCodeTable.congr_block (by rw [hlc1]; rfl) htbeq hpct2
    have hsub' := SubtableBitsPrefix.congr_block htbeq hsub2
    have hpo' : PrefOKS ctx s'.mem tb soff lv.bits.toNat lv.op.toNat (rv1.bits + 8)
        (rv1.hold + byte * 2 ^ rv1.bits) :=
      PrefOKS.pull hsub' ((readVal_eq_of_blocks_eq _ htbeq _ _).trans hrd2) hlt3 hLle1
    show (fun s2 => if strict = true then ibForMeas s2 < n' ∧ distSubInv ctx strict P n _ (ibForMeas s2) s2
        else distSubInv ctx strict P n _ 0 s2) (s'.exitBlock _ _)
    rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
    have hme' : strict = true → infbackProgMeas s'.os hv1 (rv1.bits + 8) < n :=
      fun hs => Nat.lt_of_le_of_lt (hmeas hs) (by have h := hme1 hs; rw [← hos2] at h; exact h)
    rcases s' with ⟨r', st', m', o'⟩
    have hr' : r' = mkIbRegs ctx _ := hc'.regs_eq
    have hs' : st' = ctx.stkEnv := hc'.stack_eq
    subst hr' hs'
    have hmeq := ibForMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m') (os := o') hc'.bits_le
    cases strict
    · exact ⟨_, _, _, lv, tb, toff, used, hc', hlast1, hmo1, hP1, hlt', hlc1, hpct', hsub', hLb1, hLop1,
        hpow1, hcnt1, by dsimp only; omega, by dsimp only; omega, hpo', hme', fun h => Bool.noConfusion h⟩
    · refine ⟨?_, _, _, _, lv, tb, toff, used, hc', hlast1, hmo1, hP1, hlt', hlc1, hpct', hsub', hLb1, hLop1,
        hpow1, hcnt1, by dsimp only; omega, by dsimp only; omega, hpo', hme', fun _ => hmeq⟩
      rw [hmeq, hn1 rfl]; dsimp only; omega

end Zlib.Proof.Infback
