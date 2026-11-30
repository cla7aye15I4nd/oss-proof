import Zlib.Proof.Infback.Modes.Len.Len41

/-!
# `Zlib.Proof.InfbackModesLen42` — `here = state->distcode[BITS(state->distbits)]` (`[59]` body)
for an arbitrary code table (`state->codes` slice or the static `distfix`), exporting the slot facts
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibDistHereAssign : AnnStmt :=
  .expr (.assign .eq (.var "here") (.index (.arrow (.var "state") "distcode") (ibBitsE (.arrow (.var "state") "distbits"))))

theorem vc_dist_here_assign_gen {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {used : Nat}
    {tb : BlockId} {toff : Int64} {isD : Bool}
    (hc : IbCore ctx strict rv sf sv s)
    (hlc : sf.distcode = .ptr tb toff)
    (hlb : sf.distbits ≤ 15)
    (hctv0 : CodeTableValid ctx.prog.tags s.mem sf.distcode sf.distbits used isD)
    (hk : ∀ (cv : CodeVal) s', IbCore ctx strict rv sf { sv with here := some cv } s' → s'.os = s.os →
      (∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b) →
      1 ≤ cv.bits.toNat → cv.bits.toNat ≤ 15 →
      Sem.readVal ctx.prog.tags s.mem tb
        (Int64.ofInt (toff.toInt + 4 * ((rv.hold % 2 ^ sf.distbits : Nat) : Int) + 1)) (.int .u8) =
        some (.int .u8 cv.bits) →
      Sem.readVal ctx.prog.tags s.mem tb
        (Int64.ofInt (toff.toInt + 4 * ((rv.hold % 2 ^ sf.distbits : Nat) : Int))) (.int .u8) =
        some (.int .u8 cv.op) →
      Sem.readVal ctx.prog.tags s.mem tb
        (Int64.ofInt (toff.toInt + 4 * ((rv.hold % 2 ^ sf.distbits : Nat) : Int) + 2)) (.int .u16) =
        some (.int .u16 cv.val) →
      (∃ op bits val : Nat, cv = ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩ ∧
        op < 256 ∧ bits < 256 ∧ val < 65536 ∧
        CodeSlotEntryValid (decide (rv.hold % 2 ^ sf.distbits < 2 ^ sf.distbits)) isD used sf.distbits op bits val) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibDistHereAssign := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r7, _, r9, _,
    _, _, _, _⟩ := hc.state_at
  have hb7 : sf.distbits < 2 ^ 32 := by omega
  have r9 := r9 hb7
  have hctv := hctv0
  rw [hlc] at hctv
  have hpow : 2 ^ sf.distbits ≤ used := hctv.2.2.1
  obtain ⟨tb0, off0, tblk, hp0, htb, htin, _, _⟩ := hctv.2.2.2.2
  injection hp0 with e1 e2
  subst e1 e2
  obtain ⟨hto0, htsz⟩ := inBounds_iff.mp htin
  have htlim := tblk.sizeLt
  rw [ptrDiffLimit_val] at htlim
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibDistHereAssign
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_h : (mkIbRegs ctx rv).lookup "here" = none := rfl
  rw [hlu_h, vcDiscardAssignVarCont_none, vcExprL_var_mk, hlu_h]
  refine ⟨rfl, ?_⟩
  have hlu_hs : ctx.stkEnv.lookup "here" = some (ctx.hereBid, codeCTy) := rfl
  rw [hlu_hs]
  try dsimp only
  have hagg : isAggTy codeCTy = true := rfl
  simp only [hagg, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [vcExprAgg_index_mk]
  have hfl_dc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "distcode" =
      some (128, .ptr codeConstTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "distcode" = some _)
  have hrd128 : Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (128 : Nat)))
      (.ptr codeConstTy) = some (.ptr tb toff) := by
    rw [← hlc]; exact r7 (by rw [hlc]; exact fun h => by cases h)
  refine ib_read_state_ptrf hc hfl_dc hrd128 (by simp) rfl ?_
  unfold ibBitsE
  have hh64 := ib_hold64 hc
  have hnbv : valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits sf.distbits) = (sf.distbits : Int) := by
    change ((BitVec.ofNat 32 sf.distbits).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine vc_bits_expr (n := sf.distbits) (ik := .u32) (nbv := BitVec.ofNat IntKind.u32.bits sf.distbits)
    rfl hh64 (by omega) hnbv (by simp)
    (fun K' hK' => ib_read_state_u32 hc (ib_fl_u32 ctx "distbits" 140 (by zlib_schema_field_tac)) r9 (by simp) rfl hK') ?_
  dsimp only [CTy.decay, CTy.unqual]
  let idx := rv.hold % 2 ^ sf.distbits
  have hidx : idx < 2 ^ sf.distbits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hidxc : idx < used := Nat.lt_of_lt_of_le hidx hpow
  have hidx32 : idx < 2 ^ 32 := Nat.lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (by omega))
  have hva : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 idx)) = some (.u32, (idx : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 idx).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx32]
  erw [hva]
  try dsimp only
  rw [ib_evalPtrAdd_code htb hto0 (by omega)]
  try dsimp only
  obtain ⟨tb2, off2, op, bits, val, hp2, hro, hrb, hrv, hop, hbits, hval, hslot⟩ := hctv.readSlot hidxc
  injection hp2 with h1 h2
  subst h1 h2
  have hso : Int64.ofInt (toff.toInt + (idx : Int) * 4) = Int64.ofInt (toff.toInt + 4 * (idx : Int)) := by
    rw [Int.mul_comm]
  rw [hso]
  have hsoi : (Int64.ofInt (toff.toInt + 4 * (idx : Int))).toInt = toff.toInt + 4 * (idx : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  let cv : CodeVal := ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩
  have hin4 : Mem.inBounds tblk (Int64.ofInt (toff.toInt + 4 * (idx : Int))) 4 = true := by
    rw [inBounds_iff, hsoi]; refine ⟨by omega, ?_⟩; omega
  obtain ⟨_, _, hereC, _⟩ := hc.stk_at
  obtain ⟨bs, m', hrbs, hbsl, hwr, hmut, hcell⟩ := copy_code4_to_stack (cv := cv) htb hin4 hro
    (by rw [hsoi]; exact hrb) (by rw [hsoi]; exact hrv) hereC
  unfold vcReadAggPlace
  have hszc : sizeofTy ctx.prog.tags codeConstTy = 4 := by
    rw [← sizeofTy_unqual, show codeConstTy.unqual = codeCTy.unqual from rfl, sizeofTy_unqual]
    exact sizeofTy_codeCTy _
  simp only [hszc]
  refine ⟨rfl, ⟨tblk, htb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrbs]
  try dsimp only
  unfold vcWriteAggPlace
  obtain ⟨⟨hblk, hhb, _⟩, _⟩ := hereC
  simp only [sizeofTy_codeCTy]
  refine ⟨rfl, ⟨hblk, hhb⟩, (fun _ hp => by cases hp), hbsl, ?_⟩
  rw [hwr]
  try dsimp only
  obtain ⟨hn_ne_h, _, hh_ne_l⟩ := ctx.hstk_nd
  obtain ⟨⟨nblk, hnb, hn1, hn2, hn3, hn4, hn5⟩, hrdn, _, hlastC⟩ := hc.stk_at
  have hsv' : IbStkAt ctx m' { sv with here := some cv } :=
    ⟨⟨nblk, (hmut.2.1 _ hn_ne_h).trans hnb, hn1, hn2, hn3, hn4, hn5⟩,
     (readVal_eq_of_blocks_eq _ (hmut.2.1 _ hn_ne_h) _ _).trans hrdn, hcell,
     hlastC.congr_block (hmut.2.1 _ (Ne.symm hh_ne_l))⟩
  have hc' := hc.step_stk_mut rv (by simp [IbCtx.stkBlks]) hmut hsv'
    (hc.in_buf.congr_blocks (fun ib _ _ _ h4 _ _ => hmut.2.1 ib (fun h => h4 (h ▸ by simp [IbCtx.stkBlks]))))
    hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le hc.hold_lt hc.have_lt hc.win_ok
  have hb1 : (BitVec.ofNat 8 bits).toNat = bits := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits]
  exact hk cv _ hc' rfl (fun b hb => hmut.2.1 b hb) (by show 1 ≤ (BitVec.ofNat 8 bits).toNat; rw [hb1]; exact hslot.1)
    (by show (BitVec.ofNat 8 bits).toNat ≤ 15; rw [hb1]; exact hslot.2.1) hrb hro hrv
    ⟨op, bits, val, rfl, hop, hbits, hval, hslot⟩

end Zlib.Proof.Infback
