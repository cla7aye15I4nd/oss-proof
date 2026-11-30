import Zlib.Proof.Infback.Modes.Len.Len45

/-!
# `Zlib.Proof.InfbackModesLen46` — `[59..61]`: distance root decode, second-level lookup and
`DROPBITS(here.bits)`; `LenDistW` from the remaining distance part `LenDist2W` (`[62..68]`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `LenLook` for the distance table, with field invariant `P` and `op ≠ 0`. -/
def DistLook (ctx : IbCtx) (strict : Bool) (P : IbFields → Prop) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ P sf ∧ IbLenTables ctx s.mem sf ∧
    sv.here = some cv ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ rv.bits ∧ rv.bits < cv.bits.toNat + 8 ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n) ∧ IbSlotOK cv ∧ cv.op.toNat ≠ 0

theorem vc_dist_sub_body {ctx : IbCtx} {strict : Bool} {P : IbFields → Prop} {n : Nat} {rv : IbRegs} {sf : IbFields}
    {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hmo : sf.mode = MODE_LEN) (hP : P sf)
    (hlt : IbLenTables ctx s.mem sf)
    (hhere : sv.here = some cv) (hb1 : 1 ≤ cv.bits.toNat) (hle : cv.bits.toNat ≤ rv.bits)
    (hb8 : rv.bits < cv.bits.toNat + 8)
    (hme : strict = true → infbackProgMeas s.os rv.have_ rv.bits < n)
    (hslot : ∃ used op bits val, PrefixCodeTable ctx.prog.tags s.mem sf.distcode sf.distbits used true ∧
      cv = ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩ ∧
      op < 256 ∧ bits < 256 ∧ val < 65536 ∧
      CodeSlotEntryValid true true used sf.distbits op bits val)
    (hsubp : ∀ tb toff, sf.distcode = .ptr tb toff → cv.op.toNat &&& 16 = 0 → cv.op.toNat &&& 64 = 0 →
      cv.op.toNat ≠ 0 →
      SubtableBitsPrefix ctx.prog.tags s.mem tb (Int64.ofInt (toff.toInt + 4 * (cv.val.toNat : Int)))
        cv.op.toNat)
    (hop240 : cv.op.toNat &&& 240 = 0)
    (hk : ∀ s', DistLook ctx strict P n s' → k.normal s')
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (ibDistSubBodyA (distSubInv ctx strict P n) ibForMeas) := by
  obtain ⟨used, op, bits, val, hpct, hcv, hop, hbits, hval, hent⟩ := hslot
  have hopn : cv.op.toNat = op := by rw [hcv]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hop)
  have hbitsn : cv.bits.toNat = bits := by
    rw [hcv]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hbits)
  have hvaln : cv.val.toNat = val := by rw [hcv]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hval)
  have h16 : cv.op.toNat &&& 16 = 0 := by
    rw [show (16 : Nat) = 240 &&& 16 by decide, ← Nat.and_assoc, hop240, Nat.zero_and]
  have h64 : cv.op.toNat &&& 64 = 0 := by
    rw [show (64 : Nat) = 240 &&& 64 by decide, ← Nat.and_assoc, hop240, Nat.zero_and]
  have hop0 : cv.op.toNat ≠ 0 := by
    intro h0
    rw [hopn] at h0
    subst h0
    rcases hent with ⟨_, _, _, hbody⟩
    simp at hbody
  obtain ⟨hcntL, hbL, hopL, hpowL⟩ := CodeSlotEntryValid.link_count hent
    (by rw [← hopn]; exact h16) (by rw [← hopn]; exact h64) (by rw [← hopn]; exact hop0)
  obtain ⟨tb, toff, hlc⟩ : ∃ tb toff, sf.distcode = .ptr tb toff := by
    obtain ⟨_, _, _, _, _, ⟨_, _, _, hll, _⟩⟩ := hlt
    rcases hll with ⟨i, hp, _⟩ | ⟨b, _, hp, _⟩
    · exact ⟨_, _, hp⟩
    · exact ⟨_, _, hp⟩
  have hsub := hsubp tb toff hlc h16 h64 hop0
  have htb_stk := ib_distcode_not_stk hc.frame hlt hlc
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
  unfold ibDistSubBodyA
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
  have hinv0 : distSubInv ctx strict P n
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os1 }
      (ibForMeas { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os1 })
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os1 } :=
    ⟨rv, sf, { sv with last := some cv }, cv, tb, toff, used, hc1, rfl, hmo, hP,
      IbLenTables.of_stk_step hc.frame hlt (fun b hb _ _ => hbl1 b (fun h => hb (h ▸ by simp [IbCtx.stkBlks])))
        hc1.ibw_inv (ib_st_not_stk ctx) hstS,
      hlc, PrefixCodeTable.congr_block (by rw [hlc]; rfl) (hbl1 _ htb_last) hpct,
      SubtableBitsPrefix.congr_block (hbl1 _ htb_last) (by rw [hvaln]; rw [hvaln] at hsub; exact hsub),
      by rw [hbitsn]; exact hbL, by rw [hopn]; exact hopL, by rw [hvaln]; exact hpowL,
      by rw [hvaln, hopn]; exact hcntL, by have := hlt.2.2.2.1; omega, hle,
      Or.inl (show rv.bits ≤ cv.bits.toNat + 7 by omega), hme, fun _ => ibForMeas_eq hc1.bits_le⟩
  refine ib_seq1 (distSubExit ctx strict P n) (fun _ => rfl) (fun _ => rfl)
    (vc_dist_sub_for hinv0 hG (fun _ h => h)) ?_
  rintro s2 ⟨rv2, sf2, sv2, cv2, lv2, hc2, hhere2, hlast2, hmo2, hP2, hlt2, hb12, hle2, hlt8, hme2, hsl2, hop2⟩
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
  refine hk s3 ⟨_, sf2, sv2, cv2, hc3, hmo2, hP2, by rw [hm3]; exact hlt2, hhere2, hb12,
    by dsimp only; omega, by dsimp only; omega, fun hs => ?_, hsl2, hop2⟩
  rw [ho3]
  refine Nat.lt_of_le_of_lt ?_ (hme2 hs)
  unfold infbackProgMeas
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.sub_le _ _) _) _

theorem ibSwitchList_len61 : ibSwitchList.drop 61 = ibDropHere.erase :: ibSwitchList.drop 62 := rfl

/-- Entry to `[62]` (`if (here.op & 64)` for the distance code). -/
def LenDist2Entry (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ (1 ≤ sf.length ∧ sf.length < 2 ^ 32) ∧
    IbLenTables ctx s.mem sf ∧ rv.bits ≤ 7 ∧ sv.here = some cv ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n) ∧ IbSlotOK cv ∧ cv.op.toNat ≠ 0

/-- OPEN: `[62..68]` (invalid distance code, `state->offset`, distance extra bits,
"too far back" check, window copy loop, `break`). -/
def LenDist2W (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 62 62 (LenDist2Entry ctx strict) (fun _ _ => False)

theorem lenDistW_of {ctx : IbCtx} {strict : Bool} (hrest : LenDist2W ctx strict) :
    LenDistW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk _
  obtain ⟨rv, sf, sv, cv, hc, hmo, hP, hlt, hb7, hhere, hme⟩ := hpre
  obtain ⟨tb, toff, hdc⟩ : ∃ tb toff, sf.distcode = .ptr tb toff := by
    obtain ⟨_, _, _, _, _, ⟨_, _, _, hll, _⟩⟩ := hlt
    rcases hll with ⟨i, hp, _⟩ | ⟨b, _, hp, _⟩
    · exact ⟨_, _, hp⟩
    · exact ⟨_, _, hp⟩
  rw [ibSwitchList_len59 ctx strict (fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) n tb toff]
  refine wpMode_cons_stmt hm ctx.inSpecs (distRootForA ctx strict (fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) n tb toff) _
    (DistRootExit ctx strict (fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) n)
    (fun _ _ _ _ => rfl) hk hr
    (vc_dist_root_for (P := fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) hc hmo hP hlt hdc hb7 (fun hs => Nat.lt_of_succ_lt (hme hs)) hg (fun _ h => h)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨rv1, sf1, sv1, cv1, hc1, hmo1, hP1, hlt1, hh1, hb1, hb15, hle1, hlt8, hme1,
    hslot1, hsubp1⟩
  rw [ibSwitchList_len60 (distSubInv ctx strict (fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) n) ibForMeas]
  refine wpMode_cons_stmt hm ctx.inSpecs (ibDistSubA (distSubInv ctx strict (fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) n) ibForMeas) _
    (DistLook ctx strict (fun sf => 1 ≤ sf.length ∧ sf.length < 2 ^ 32) n) (fun _ _ _ _ => rfl) hk hr1
    (vc_dist_sub_if hc1 hh1
      (fun h240 => vc_dist_sub_body hc1 hmo1 hP1 hlt1 hh1 hb1 hle1 hlt8 hme1 hslot1 hsubp1 h240 (fun _ h => h) hg)
      (fun hnt => ⟨rv1, sf1, sv1, cv1, hc1, hmo1, hP1, hlt1, hh1, hb1, hle1, hlt8, hme1, by
        obtain ⟨_, op, bits, val, _, hcv, hop, _, hval, hent⟩ := hslot1
        exact IbSlotOK.of_root hcv hop hval hent (Or.inr hnt),
        fun h0 => hnt (by rw [h0]; rfl)⟩)) ?_
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨rv2, sf2, sv2, cv2, hc2, hmo2, hP2, hlt2, hh2, hb12, hle2, hlt82, hme2, hsl2, hop2⟩
  obtain ⟨_, _, ⟨⟨_, hhb, _⟩, hcv⟩, _⟩ := hc2.stk_at
  obtain ⟨_, hrb1, _⟩ := hcv cv2 hh2
  rw [ibSwitchList_len61]
  refine wpMode_cons_stmt hm ctx.inSpecs ibDropHere _
    (fun s' => IbCore ctx strict
      { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } sf2 sv2 s' ∧
      s'.mem = s2.mem ∧ s'.os = s2.os)
    (fun _ _ _ _ => rfl) hk hr2
    (vc_dropbits_expr' hc2 hle2 rfl
      (fun s0 K hreg _ hstk hmem _ hK => ib_read_here' hreg hstk (by rw [hmem]; exact hhb)
        (ib_fl_code ctx).2.1 (by rw [hmem]; exact hrb1) (fun _ hp => by cases hp) hK)
      (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
  rintro cur3 s3 env3 blks3 m3 hr3 ⟨hc3, hm3, ho3⟩
  refine hrest hm hk hr3 ⟨_, sf2, sv2, cv2, hc3, hmo2, hP2, by rw [hm3]; exact hlt2, by dsimp only; omega, hh2,
    fun hs => ?_, hsl2, hop2⟩ hg hbrk (fun _ _ _ _ _ _ h => h.elim)
  have h1 := hme2 hs
  rw [ho3]
  dsimp only
  unfold infbackProgMeas at h1 ⊢
  have e : rv2.bits - cv2.bits.toNat + 1 ≤ rv2.bits := by omega
  refine Nat.lt_of_le_of_lt ?_ h1
  rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left e _) _

/-- `LenTailW` from the remaining distance part. -/
theorem lenTailW_of_dist2 {ctx : IbCtx} {strict : Bool} (hrest : LenDist2W ctx strict) :
    LenTailW ctx strict :=
  lenTailW_of (lenDistW_of hrest)

end Zlib.Proof.Infback
