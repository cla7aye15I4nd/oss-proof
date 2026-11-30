import Zlib.Proof.Infback.Modes.Len.Len7

/-!
# `Zlib.Proof.InfbackModesLen8` — `LEN` `[52]` `DROPBITS(here.bits)` and
`[53]` `state->length = (unsigned)here.val`; `LenDecodeW` from the lookup obligation `LenLookupW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibLenSetLengthA : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "length") (.cast (.int .u32) (.member (.var "here") "val")))

theorem ibSwitchList_len52 :
    ibSwitchList.drop 52 = ibDropHere.erase :: ibLenSetLengthA.erase :: ibSwitchList.drop 54 := rfl

/-- State before `[52]`: the final `here` (root or second level) with the prefix bound. -/
def LenLook (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ IbLenTables ctx s.mem sf ∧
    sv.here = some cv ∧ 1 ≤ cv.bits.toNat ∧ cv.bits.toNat ≤ rv.bits ∧ rv.bits < cv.bits.toNat + 8 ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n) ∧ IbSlotOK cv

/-- OPEN (part 2, lookup): `[50]` root `for (;;)` and `[51]` second-level lookup. -/
def LenLookupW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 50 52 (LenFall ctx strict) (LenLook ctx strict)

theorem vc_set_length_here {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hk : ∀ m3, MemMutRange s.mem m3 ctx.ibw.stBid 108 112 →
      IbCore ctx strict rv { sf with length := cv.val.toNat } sv { s with mem := m3 } →
      k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibLenSetLengthA := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, _, hr2⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibLenSetLengthA
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk]
  refine ib_read_here hc (ib_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
  erw [ib_cast_u16_u32]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = Int64.ofNat 108 := rfl
  rw [h108]
  have hL : cv.val.toNat < 2 ^ 32 := Nat.lt_trans cv.val.isLt (by decide)
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  obtain ⟨m3, hwr, hc3, _, hmut3⟩ := ib_write_state_u32 (sf' := { sf with length := cv.val.toNat })
    108 cv.val.toNat hc (by decide) (by decide) (by decide)
    (fun m' hmut hrd => IbStateAt.set_length hc.ibw_inv hc.state_at hmut hrd hL) rfl
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  erw [hwr]
  exact hk m3 hmut3 hc3

theorem lenDecodeW_of {ctx : IbCtx} {strict : Bool} (hlook : LenLookupW ctx strict) :
    LenDecodeW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  refine hlook hm hk hr hpre hg hbrk (fun s1 cur1 env1 blks1 m1 hr1 hl => ?_)
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlt, hhere, hb1, hle, hb8, hme, hsl⟩ := hl
  obtain ⟨_, _, ⟨⟨_, hhb, _⟩, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hrb1, _⟩ := hcv cv hhere
  rw [ibSwitchList_len52]
  -- `DROPBITS(here.bits);`
  refine wpMode_cons_stmt hm ctx.inSpecs ibDropHere _
    (fun s' => IbCore ctx strict
      { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat } sf sv s' ∧
      s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ _ _ _ => rfl) hk hr1
    (vc_dropbits_expr' hc hle rfl
      (fun s0 K hreg _ hstk hmem _ hK => ib_read_here' hreg hstk (by rw [hmem]; exact hhb)
        (ib_fl_code ctx).2.1 (by rw [hmem]; exact hrb1) (fun _ hp => by cases hp) hK)
      (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨hc2, hm2, ho2⟩
  -- `state->length = (unsigned)here.val;`
  refine wpMode_cons_stmt hm ctx.inSpecs ibLenSetLengthA _
    (fun s' => ∃ m3, s' = { s2 with mem := m3 } ∧ MemMutRange s2.mem m3 ctx.ibw.stBid 108 112 ∧
      IbCore ctx strict { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat }
        { sf with length := cv.val.toNat } sv { s2 with mem := m3 })
    (fun _ _ _ _ => rfl) hk hr2
    (vc_set_length_here hc2 hhere (fun m3 hmut hc3 => ⟨m3, rfl, hmut, hc3⟩)) ?_
  rintro cur3 s3 env3 blks3 m3 hr3 ⟨mm3, hs3, hmut3, hc3⟩
  subst hs3
  have hlt2 : IbLenTables ctx s2.mem sf := by rw [hm2]; exact hlt
  have hlt3 : IbLenTables ctx mm3 sf :=
    IbLenTables.of_st_memMut_below_codes (by decide) hc2.frame hc3.frame hc2.ibw_inv hc3.ibw_inv hmut3 hlt2
  refine hpost _ cur3 env3 blks3 m3 hr3 ⟨_, _, sv, cv, hc3, hmo, hlt3, by dsimp only; omega, hhere, rfl,
    fun hs => ?_, hsl⟩
  have h1 := hme hs
  show infbackProgMeas s2.os rv.have_ (rv.bits - cv.bits.toNat) + 1 < n
  rw [ho2]
  unfold infbackProgMeas at h1 ⊢
  have hb' : rv.bits - cv.bits.toNat + 1 ≤ rv.bits := by omega
  refine Nat.lt_of_le_of_lt ?_ h1
  rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left hb' _) _

end Zlib.Proof.Infback
