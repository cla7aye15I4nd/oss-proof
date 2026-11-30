import Zlib.Proof.Infback.Modes.Table.Table19

/-!
# `Zlib.Proof.InfbackModesTable20` — the Huffman lookup `for (;;)` of the decode loop
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibHereBreak : AnnStmt :=
  .ifStmt (.binary .le (.cast (.int .u32) (.paren (.member (.var "here") "bits"))) (.var "bits"))
    .breakStmt none

theorem ib_cast_u8_u32 {m : Mem} (bv : BitVec IntKind.u8.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u32) (.int .u8 bv) K = K (.int .u32 (BitVec.ofNat 32 bv.toNat)) (.int .u32) := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast,
    valIntNum, IntKind.signed]
  rw [BitVec.ofInt_natCast]; rfl

/-- `if ((unsigned)(here.bits) <= bits) break;` -/
theorem vc_here_break {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hbrk : cv.bits.toNat ≤ rv.bits → k.onBreak s) (hnorm : rv.bits < cv.bits.toNat → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibHereBreak := by
  have hb56 := hc.bits_le
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibHereBreak
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
  refine ib_read_here hc (ib_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  try dsimp only
  erw [ib_cast_u8_u32]
  rw [vcExprR_var_mk]
  have hlu_b : (mkIbRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [vcBinary_le_u32_u32]
  refine ⟨trivial, ?_⟩
  have hcb : cv.bits.toNat < 2 ^ 32 := Nat.lt_trans cv.bits.isLt (by decide)
  have e1 : (BitVec.ofNat 32 cv.bits.toNat).toNat = cv.bits.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.bits).toNat = rv.bits := by
    change (BitVec.ofNat 32 rv.bits).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun heq => hnorm ?_⟩
  · rw [vcStmtGen_breakStmt_mk]
    refine hbrk (Classical.byContradiction fun hcon => ?_)
    have : ¬ ((cv.bits.toNat : Int) ≤ (rv.bits : Int)) := by omega
    apply hne; simp [Sem.cmpOrd, this]
  · refine Classical.byContradiction fun hcon => ?_
    have : ((cv.bits.toNat : Int) ≤ (rv.bits : Int)) := by omega
    apply heq; simp [Sem.cmpOrd, this, IntKind.bits]

def ibForMeas (s : SymState) : Nat :=
  30 - match s.regs.lookup "bits" with
    | some (.int .u32 bv, _) => bv.toNat
    | _ => 0

theorem ibForMeas_eq {ctx : IbCtx} {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState}
    (hbits : rv.bits ≤ 56) :
    ibForMeas { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os } = 30 - rv.bits := by
  unfold ibForMeas
  change 30 - (BitVec.ofNat 32 rv.bits).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Bit-buffer prefix fact: either `bits ≤ 7`, or every root slot agreeing with the current
lookup index on the low `bits - 8` bits has a code length above `bits - 8`. -/
def PrefOK (ctx : IbCtx) (m : Mem) (L bits hold : Nat) : Prop :=
  bits ≤ 7 ∨ ∀ r, r < 2 ^ L → r % 2 ^ (bits - 8) = (hold % 2 ^ L) % 2 ^ (bits - 8) →
    ∀ b8 : BitVec 8, Sem.readVal ctx.prog.tags m ctx.ibw.stBid
      (Int64.ofInt (1384 + 4 * (r : Int) + 1)) (.int .u8) = some (.int .u8 b8) → bits - 8 < b8.toNat

theorem PrefOK.congr {ctx : IbCtx} {m m' : Mem} {L bits hold : Nat} (h : PrefOK ctx m L bits hold)
    (heq : m'.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid) : PrefOK ctx m' L bits hold := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr fun r hr hm b8 hrd => h r hr hm b8 ((readVal_eq_of_blocks_eq _ heq _ _).symm.trans hrd)

theorem PrefOK.brk {ctx : IbCtx} {m : Mem} {L bits hold : Nat} {b : BitVec 8}
    (h : PrefOK ctx m L bits hold)
    (hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid
      (Int64.ofInt (1384 + 4 * ((hold % 2 ^ L : Nat) : Int) + 1)) (.int .u8) = some (.int .u8 b))
    (hb1 : 1 ≤ b.toNat) : bits < b.toNat + 8 := by
  rcases h with h | h
  · omega
  · have := h _ (Nat.mod_lt _ (Nat.two_pow_pos _)) rfl b hrd
    omega

/-- `PULLBYTE` while `bits < here.bits` preserves the prefix fact (`TableBitsPrefix` argument). -/
theorem PrefOK.pull {ctx : IbCtx} {m : Mem} {L bits hold byte : Nat} {cvb : BitVec 8}
    (hsub : SubtableBitsPrefix ctx.prog.tags m ctx.ibw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) L)
    (hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid
      (Int64.ofInt (1384 + 4 * ((hold % 2 ^ L : Nat) : Int) + 1)) (.int .u8) = some (.int .u8 cvb))
    (hgt : bits < cvb.toNat) :
    PrefOK ctx m L (bits + 8) (hold + byte * 2 ^ bits) := by
  refine Or.inr fun r hr hmod b8 hrb => ?_
  simp only [Nat.add_sub_cancel] at hmod ⊢
  refine Classical.byContradiction fun hcon => ?_
  have hle : b8.toNat ≤ bits := by omega
  have hto : (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))).toInt = 1384 := rfl
  have hsub' := hsub
  unfold SubtableBitsPrefix at hsub'
  simp only [hto] at hsub'
  have hidx : hold % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmodc : ∀ c, c ≤ bits → (hold + byte * 2 ^ bits) % 2 ^ c = hold % 2 ^ c := fun c hc => by
    have e : 2 ^ bits = 2 ^ (bits - c) * 2 ^ c := by rw [← Nat.pow_add, Nat.sub_add_cancel hc]
    rw [e, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  have key : (hold % 2 ^ L) % 2 ^ b8.toNat = r % 2 ^ b8.toNat := by
    by_cases hbL : b8.toNat ≤ L
    · rw [Nat.mod_mod_of_dvd hold (Nat.pow_dvd_pow 2 hbL),
        ← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 hle), hmod,
        Nat.mod_mod_of_dvd ((hold + byte * 2 ^ bits) % 2 ^ L) (Nat.pow_dvd_pow 2 hle),
        Nat.mod_mod_of_dvd (hold + byte * 2 ^ bits) (Nat.pow_dvd_pow 2 hbL), hmodc _ hle]
    · have hLb : L ≤ bits := by omega
      have h1 : r % 2 ^ bits = r :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hLb))
      have h2 : (hold + byte * 2 ^ bits) % 2 ^ L % 2 ^ bits = (hold + byte * 2 ^ bits) % 2 ^ L :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.pow_le_pow_right (by decide) hLb))
      rw [h1, h2, hmodc _ hLb] at hmod
      rw [hmod]
  have := hsub' r hr (hold % 2 ^ L) hidx b8 cvb hrb hrd key
  omega

def ibForInv (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) (_s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv, DecStB ctx strict 22 M N1 N2 rv sf sv s1 ∧ sf.shave < N1 + N2 ∧ sf.shave = H0 ∧
    PrefOK ctx s1.mem sf.lenbits rv.bits rv.hold ∧
    (strict = true → n = 30 - rv.bits)

def ibHereFor (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) : AnnStmt :=
  .forLoop none none none (.block [ibHereAssign, ibHereBreak, ibPullByteAnn])
    (ibForInv ctx strict M N1 N2 H0) ibForMeas

/-- Facts after the Huffman lookup loop. -/
def ForExit (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, DecStB ctx strict 22 M N1 N2 rv sf sv s ∧ sf.shave < N1 + N2 ∧ sf.shave = H0 ∧
    sv.here = some cv ∧ cv.bits.toNat ≤ rv.bits ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ 15 ∧
    rv.bits < cv.bits.toNat + 8

theorem DecStB.mono {ctx : IbCtx} {strict : Bool} {B B' M N1 N2 : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (h : DecStB ctx strict B M N1 N2 rv sf sv s) (hle : B ≤ B') :
    DecStB ctx strict B' M N1 N2 rv sf sv s := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨h0, h1, h2, h3, Nat.le_trans h4 hle, h5⟩

theorem DecSt.step_blocks {ctx : IbCtx} {strict : Bool} {B B' M N1 N2 : Nat}
    {rv rv' : IbRegs} {sf : IbFields} {sv sv' : IbStkVals} {s s' : SymState}
    (hst : DecStB ctx strict B M N1 N2 rv sf sv s) (hc' : IbCore ctx strict rv' sf sv' s')
    (hst_eq : s'.mem.blocks ctx.ibw.stBid = s.mem.blocks ctx.ibw.stBid) (hb : rv'.bits ≤ B')
    (hme : strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ M) :
    DecStB ctx strict B' M N1 N2 rv' sf sv' s' := by
  obtain ⟨_, h1, h2, h3, _, h5, hl, h7, h8, h9, ⟨used, hpct⟩, _⟩ := hst
  refine ⟨hc', h1, h2, h3, hb, h5, hl.congr hst_eq, h7, h8, h9, ⟨used, ?_⟩, hme⟩
  exact PrefixCodeTable.congr_block (by rw [h7]; rfl) hst_eq hpct

/-- The Huffman lookup `for (;;) { here = ...; if (here.bits <= bits) break; PULLBYTE(); }`. -/
theorem vc_here_for {ctx : IbCtx} {strict : Bool} {M N1 N2 : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hst : DecSt ctx strict M N1 N2 rv sf sv s) (hlt : sf.shave < N1 + N2)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ s', ForExit ctx strict M N1 N2 sf.shave s' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (ibHereFor ctx strict M N1 N2 sf.shave) := by
  have hc := hst.1
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibHereFor
  rw [vcStmtGen_forLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · cases strict
    · exact ⟨rv, sf, sv, DecStB.mono hst (by decide), hlt, rfl, Or.inl hst.2.2.2.2.1,
        fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, DecStB.mono hst (by decide), hlt, rfl, Or.inl hst.2.2.2.2.1,
        fun _ => ibForMeas_eq hc.bits_le⟩
  have hinv' : ibForInv ctx strict M N1 N2 sf.shave ⟨mkIbRegs ctx rv, ctx.stkEnv, m, os⟩ n s1 := by
    cases strict
    · rw [hinv.1]; exact hinv.2
    · exact hinv
  obtain ⟨rv1, sf1, sv1, hst1, hlt1, hH1, hpo1, hn1⟩ := hinv'
  have hc1 := hst1.1
  have hrl := hc1.regs_len
  have hsl := hc1.stack_len
  obtain ⟨stblk1, hstb1, _⟩ := hc1.ibw_inv.1
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  try dsimp only
  rw [vcStmtGen_block_cons_mk]
  -- `here = state->lencode[BITS(state->lenbits)];`
  obtain ⟨_, _, _, _, _, _, _, hlc1, _, hlb1, ⟨used1, hpct1⟩, hme1⟩ := id hst1
  refine ib_seq1 (fun s' => ∃ cv, DecStB ctx strict 22 M N1 N2 rv1 sf1 { sv1 with here := some cv } s' ∧
      s'.os = os1 ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ 15 ∧
      Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid
        (Int64.ofInt (1384 + 4 * ((rv1.hold % 2 ^ sf1.lenbits : Nat) : Int) + 1)) (.int .u8) =
        some (.int .u8 cv.bits) ∧
      PrefOK ctx s'.mem sf1.lenbits rv1.bits rv1.hold)
    (fun _ => rfl) (fun _ => rfl)
    (vc_here_assign hc1 hlc1 hlb1 hpct1 (fun cv s' hc' hos hpres hb1 hb15 hrdx =>
      ⟨cv, DecSt.step_blocks hst1 hc' (hpres _ (IbFrame.st_ne_stk ctx).2.1) hst1.2.2.2.2.1
        (fun hs => by rw [hos]; exact hme1 hs), hos, hb1, hb15,
        (readVal_eq_of_blocks_eq _ (hpres _ (IbFrame.st_ne_stk ctx).2.1) _ _).trans hrdx,
        hpo1.congr (hpres _ (IbFrame.st_ne_stk ctx).2.1)⟩)) ?_
  rintro s2 ⟨cv, hst2, hos2, hb1, hb15, hrdx2, hpo2⟩
  have hc2 := hst2.1
  -- `if ((unsigned)(here.bits) <= bits) break;`
  refine ib_seq1 (fun s' => s' = s2 ∧ rv1.bits < cv.bits.toNat) (fun _ => rfl) (fun _ => rfl)
    (vc_here_break hc2 rfl (fun hle => ?_) (fun hlt => ⟨rfl, hlt⟩)) ?_
  · show k.normal (s2.exitBlock _ _)
    rw [exitBlock_same_len (hc2.regs_len.trans hrl.symm) (hc2.stack_len.trans hsl.symm)]
    exact hk s2 ⟨rv1, sf1, _, cv, hst2, hlt1, hH1, rfl, hle, hb1, hb15, hpo2.brk hrdx2 hb1⟩
  rintro s3 ⟨hs3, hlt3⟩
  subst hs3
  -- `PULLBYTE();`
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  rw [vcStmtListGen_singleton_mk]
  have hb56 := hc2.bits_le
  refine vc_pullbyte hc2 (by omega) (fun s_g hgl => ?_) (fun hv1 byte nx' s' hbyte hc' hpres hmeas => ?_)
  · obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    refine ⟨rfl, ?_⟩
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  · have hsome : (m3.blocks ctx.ibw.stBid).isSome = true := by
      obtain ⟨b2, hb2, _⟩ := hc2.ibw_inv.1; rw [hb2]; rfl
    have hst' := DecSt.step_blocks (B' := 22) hst2 hc' (hpres _ (IbFrame.st_ne_stk ctx).1 (Or.inr (Or.inl rfl)) hsome)
      (by dsimp only; omega) (fun hs => Nat.le_trans (hmeas hs) (hst2.2.2.2.2.2.2.2.2.2.2.2 hs))
    have hpo' : PrefOK ctx s'.mem sf1.lenbits (rv1.bits + 8) (rv1.hold + byte * 2 ^ rv1.bits) := by
      obtain ⟨_, _, _, _, _, _, _, hlc', _, _, ⟨_, hpct'⟩, _⟩ := id hst'
      obtain ⟨tb, toff, hp, hsub, _⟩ := hpct'.2
      rw [hlc'] at hp
      injection hp with e1 e2
      subst e1 e2
      exact PrefOK.pull hsub
        ((readVal_eq_of_blocks_eq _ (hpres _ (IbFrame.st_ne_stk ctx).1 (Or.inr (Or.inl rfl)) hsome) _ _).trans hrdx2) hlt3
    show (fun s2 => if strict = true then ibForMeas s2 < n ∧ ibForInv ctx strict M N1 N2 _ _ (ibForMeas s2) s2
        else ibForInv ctx strict M N1 N2 _ _ 0 s2) (s'.exitBlock _ _)
    rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
    rcases s' with ⟨r', st', m', o'⟩
    have hr' : r' = mkIbRegs ctx _ := hc'.regs_eq
    have hs' : st' = ctx.stkEnv := hc'.stack_eq
    subst hr' hs'
    have hmeq := ibForMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m') (os := o') hc'.bits_le
    cases strict
    · exact ⟨_, _, _, hst', hlt1, hH1, hpo', fun h => Bool.noConfusion h⟩
    · refine ⟨?_, _, _, _, hst', hlt1, hH1, hpo', fun _ => hmeq⟩
      rw [hmeq, hn1 rfl]; dsimp only; omega

end Zlib.Proof.Infback
