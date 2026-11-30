import Zlib.Proof.Infback.Modes.Table.Table22

/-!
# `Zlib.Proof.InfbackModesTable23` — the `here.val < 16` arm:
`DROPBITS(here.bits); state->lens[state->have++] = here.val;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `DecSt` after a `lens[have++]` store of a value `≤ 15` (lens at `[168, 808)`, the CODES table
at `[1384, ...)` unchanged). -/
theorem DecSt.step_lens {ctx : IbCtx} {strict : Bool} {B B' M N1 N2 : Nat}
    {rv rv' : IbRegs} {sf : IbFields} {sv sv' : IbStkVals} {s s' : SymState} {v : BitVec 16}
    (hst : DecStB ctx strict B M N1 N2 rv sf sv s) (hlt : sf.shave < N1 + N2) (hN : N1 + N2 ≤ 316)
    (hc' : IbCore ctx strict rv' { sf with shave := sf.shave + 1 } sv' s')
    (hrd : Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * sf.shave)) (.int .u16) =
      some (.int .u16 v)) (hv : v.toNat ≤ 15)
    (hoth : ∀ i, i < 320 → i ≠ sf.shave →
      Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16))
    (hpres : ∀ (o : Nat) (ty : CTy), 808 ≤ o → o + sizeofTy ctx.prog.tags ty ≤ 8328 →
      Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat o) ty =
        Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat o) ty)
    (hb : rv'.bits ≤ B')
    (hme : strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ M) :
    DecStB ctx strict B' M N1 N2 rv' { sf with shave := sf.shave + 1 } sv' s' := by
  obtain ⟨_, h1, h2, h3, _, _, hl, h7, h8, h9, ⟨used, hpct⟩, _⟩ := hst
  refine ⟨hc', h1, h2, h3, hb, by dsimp only; omega,
    (hl.extend (o := sf.shave) (by omega) hrd hv hoth).mono (fun i hi => by dsimp only at hi; omega),
    h7, h8, h9, ⟨used, ?_⟩, hme⟩
  obtain ⟨stblk', hstb', _, _, hsz', _, hba'⟩ := st_block_meta_of_ibw hc'.ibw_inv
  have hpct' := hpct
  dsimp only
  rw [h7] at hpct' ⊢
  have hu : used ≤ 1732 := hpct'.1.2.2.2.1
  exact ib_pct_transport (toff := 1384) hstb' hsz' hba' (by decide) (by decide) (by omega)
    (fun o ty h1 h2 => hpres o ty (by omega) (by omega)) hpct'

theorem ib_u16_lt16 {cv : CodeVal} (h : cv.val.toNat < 16) :
    (BitVec.ofInt 16 (valIntNum IntKind.u16 cv.val)).toNat ≤ 15 := by
  have e : valIntNum IntKind.u16 cv.val = (cv.val.toNat : Int) := rfl
  rw [e, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega

/-- The `here.val < 16` arm. -/
theorem vc_arm_lt16 {ctx : IbCtx} {strict : Bool} {M N1 N2 : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hst : DecStB ctx strict 22 M N1 N2 rv sf sv s) (hlt : sf.shave < N1 + N2) (hN : N1 + N2 ≤ 316)
    (hhere : sv.here = some cv) (hle : cv.bits.toNat ≤ rv.bits) (hb8 : rv.bits < cv.bits.toNat + 8)
    (hv16 : cv.val.toNat < 16)
    (hk : ∀ rv' sf' sv' s', DecSt ctx strict M N1 N2 rv' sf' sv' s' → sf.shave < sf'.shave → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s ibArmLt16 := by
  have hc := hst.1
  have hme := hst.2.2.2.2.2.2.2.2.2.2.2
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  obtain ⟨_, _, ⟨⟨hblk, hhb, _⟩, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibArmLt16 ibDropHere
  rw [vcStmtGen_block_cons_mk]
  refine ib_seq1 (fun s' => IbCore ctx strict
      { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat } sf sv s' ∧
      s'.mem = m ∧ s'.os = os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_dropbits_expr' hc hle rfl
      (fun s0 K hreg _ hstk hmem _ hK => ib_read_here' hreg hstk (by rw [hmem]; exact hhb)
        (ib_fl_code ctx).2.1 (by rw [hmem]; exact hr1) (fun _ hp => by cases hp) hK)
      (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
  rintro s2 ⟨hc2, hm2, ho2⟩
  rcases s2 with ⟨regs2, stk2, m2, os2⟩
  dsimp only at hm2 ho2
  subst hm2 ho2
  rw [vcStmtListGen_singleton_mk]
  unfold ibLensHaveA
  refine vc_lens_have_assign hc2 (by omega)
    (fun s3 hc3 K mv mh _ hmh hK => by
      obtain ⟨_, _, ⟨_, hcv3⟩, _⟩ := hc3.stk_at
      obtain ⟨_, _, hr3⟩ := hcv3 cv hhere
      exact ib_read_here hc3 (ib_fl_code ctx).2.2 hr3
        (fun p hp => by rw [hmh p hp]; exact (IbFrame.st_ne_stk ctx).2.1) hK)
    (fun s' hc' hos hrd hoth hpres => ?_)
  show k.normal (s'.exitBlock _ _)
  rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
  refine hk _ _ _ _ (DecSt.step_lens (B' := 7) hst hlt hN hc' hrd (ib_u16_lt16 hv16) hoth hpres
    (by dsimp only; omega) (fun hs => ?_)) (by dsimp only; omega)
  rw [hos]
  refine Nat.le_trans ?_ (hme hs)
  unfold infbackProgMeas; dsimp only; omega

end Zlib.Proof.Infback
