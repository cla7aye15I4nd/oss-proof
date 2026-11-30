import Zlib.Proof.Infback.Modes.Len.Len60

/-!
# `Zlib.Proof.InfbackModesLen61` — `ByteCopyVC` proved: `left -= copy;` and
`do { *put++ = *from++; } while (--copy);` (invariant `ByteInv`, measure `copyRegOf`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Window-index facts for `from` at loop entry, from `FromOK` and the "too far back" check. -/
theorem ib_from_init {W left off c cA : Nat} {wh : Nat} {wo fo : Int}
    (hwh : wh = 0 ∨ wh = W) (hl : left ≤ W) (hoff1 : 1 ≤ off) (hoffW : off ≤ W)
    (hfar : off ≤ W - (if wh < W then left else 0))
    (hfok : (W - off < left ∧ fo = wo + ((W - left : Nat) : Int) + ((W - off : Nat) : Int) ∧ cA = left - (W - off)) ∨
      (left ≤ W - off ∧ fo = wo + ((W - left : Nat) : Int) - (off : Int) ∧ cA = left))
    (hc : c ≤ cA) :
    wo ≤ fo ∧ fo + c ≤ wo + (W : Nat) ∧ (wh = W ∨ fo < wo + ((W - left : Nat) : Int)) := by
  rcases hfok with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · have hwW : wh = W := by
      rcases hwh with h | h
      · subst h
        by_cases hW : 0 < W
        · simp only [hW, ↓reduceIte] at hfar; omega
        · omega
      · exact h
    refine ⟨by omega, by omega, Or.inl hwW⟩
  · refine ⟨by omega, by omega, Or.inr (by omega)⟩

theorem byteCopyVC_holds {ctx : IbCtx} {strict : Bool} :
    ByteCopyVC ctx strict (ByteInv ctx strict) copyRegOf := by
  intro n0 L0 c fo rv sf sv s k hc hcopy hfrom hc1 hcl hlen hkn hmo hoff hlt hb7 hme hfar hfrom2 hg hk
  obtain ⟨cA, hfok, hcA⟩ := hfrom2
  rcases s with ⟨regs, stk, mm, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hw15 : ctx.ibw.wbits ≤ 15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hw15
  have hleft : rv.left ≤ 2 ^ ctx.ibw.wbits := hc.win_ok.2.1
  have hl32 : rv.left < 2 ^ 32 := by omega
  have hc32 : c < 2 ^ 32 := by omega
  have hwhW : sf.whave ≤ 2 ^ ctx.ibw.wbits := hc.state_at.2.2.1
  have hwh01 : sf.whave = 0 ∨ sf.whave = 2 ^ ctx.ibw.wbits := hc.win_ok.1
  have hoffW : sf.offset ≤ 2 ^ ctx.ibw.wbits := by
    have := hfar; split at this <;> omega
  obtain ⟨hfo0, hfoc, hfoR⟩ := ib_from_init (wo := ctx.ibw.winOff.toInt) hwh01 hleft hoff.1 hoffW hfar
    hfok hcA
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_sub_copy (rv := rv) (rv' := { rv with left := rv.left - c }) (xv := rv.left) (c := c)
    rfl hcopy hcl hl32 rfl rfl ?_
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  unfold ibByteCopyA
  rw [vcStmtGen_doWhileLoop_mk]
  have hact0 : ibActRegs ctx rv c fo = { rv with left := rv.left - c } := by
    unfold ibActRegs; rw [← hfrom, ← hcopy]
  have hlm0 : ibLenMeas ctx ⟨mkIbRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, mm, os⟩ = sf.length := by
    have h := ibLenMeas_eq hc hkn; exact h
  have hinv0 : ∀ n, (strict = true → n = c) →
      ByteInv ctx strict n0 ⟨mkIbRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, mm, os⟩ n
        ⟨mkIbRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, mm, os⟩ :=
    fun n hn => ⟨rv, sf, sv, c, fo, hc, by rw [hact0], hc1, hcl, hfo0, hfoc, hfoR, hmo, hoff, hlt, hb7, hme,
      Nat.le_trans hfar (by split <;> omega), hlm0, hn⟩
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · have hm0 : copyRegOf ⟨mkIbRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, mm, os⟩ = c := copyRegOf_eq (rv := { rv with left := rv.left - c }) hcopy hc32
    cases strict
    · exact hinv0 0 (fun h => Bool.noConfusion h)
    · simp only [↓reduceIte]; exact hinv0 _ (fun _ => hm0)
  have hinv' : ByteInv ctx strict n0 ⟨mkIbRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, mm, os⟩
      n s1 := by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte] at hinv; obtain ⟨rfl, h⟩ := hinv; exact h
    · simpa using hinv
  obtain ⟨rvV, sf1, sv1, r, fo1, hcV, hregs1, hr1, hrL, hf0, hfB, hfR, hmo1, hoff1, hlt1, hb1, hme1,
    hfar1, hlm1, hn1⟩ := hinv'
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  dsimp only at hcV hregs1 hlt1 hme1
  subst hregs1
  have hstk1 : stk1 = ctx.stkEnv := hcV.stack_eq
  subst hstk1
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
  have hwinw := hcV.ibw_inv.2.2.2.2.2.1
  obtain ⟨_, _, wblk, hinj, hwb, hwp, hwinb⟩ := id hwinw
  cases hinj
  obtain ⟨h0w, hbw⟩ := inBounds_iff.mp hwinb
  have hwinV := hcV.win_ok
  obtain ⟨hwh1, hleft1, _, hrd1⟩ := id hwinV
  obtain ⟨_, _, blk', hp', hb', _, hbytes'⟩ := hrd1
  cases hp'
  rw [hwb] at hb'; cases hb'
  have hwhW1 : sf1.whave ≤ 2 ^ ctx.ibw.wbits := hcV.state_at.2.2.1
  have hfrd : ∃ u, wblk.bytes fo1.toInt.toNat = .byte u := by
    have hidx : fo1.toInt.toNat = ctx.ibw.winOff.toInt.toNat + (fo1.toInt - ctx.ibw.winOff.toInt).toNat := by
      omega
    rw [hidx]
    refine hbytes' _ ?_
    rcases hfR with h | h
    · have : ¬ sf1.whave = 0 := by have := Nat.two_pow_pos ctx.ibw.wbits; omega
      simp only [this, ↓reduceIte]; omega
    · split <;> omega
  refine vc_byte_copy_store (rv := ibActRegs ctx rvV r fo1) (L := rvV.left) (fo := fo1) hwinV hwb hwp hwinb
    (by omega) rfl (by omega) (by omega) hfrd ?_
  intro m' hmut hby
  dsimp only
  rw [exitBlock_same_len (by rfl) (by rfl)]
  -- after the body
  let P' : Val := .ptr ctx.ibw.winBid (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt +
    (2 ^ ctx.ibw.wbits - rvV.left : Nat))).toInt + 1))
  let F' : Int64 := Int64.ofInt (fo1.toInt + 1)
  let rvV' : IbRegs := { rvV with left := rvV.left - 1, put := P' }
  have hF' : F'.toInt = fo1.toInt + 1 := int64_ofInt_toInt (by omega) (by
    have := wblk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
  have hwin' : IbWin ctx m' sf1.whave rvV'.left rvV'.put :=
    ib_win_after_store hwinV hwinw (by omega) hmut hby
  have hcV' : IbCore ctx strict rvV' sf1 sv1
      ⟨mkIbRegs ctx rvV', ctx.stkEnv, m', os1⟩ :=
    hcV.step_win_mut rvV' hmut hwin' hcV.ret_ty hcV.len_ty hcV.from_ty hcV.copy_ty hcV.bits_le
      hcV.hold_lt hcV.have_lt hcV.in_buf
  have hlt' : IbLenTables ctx m' sf1 := hlt1.of_nonwin (fun b hb => hmut.2.1 b hb)
  have hL : rvV.left - 1 - (r - 1) = rvV.left - r := by omega
  have hEq : ({ ({ ibActRegs ctx rvV r fo1 with put := P', from_ := .ptr ctx.ibw.winBid F' } : IbRegs) with
      copy := .int .u32 (BitVec.ofNat 32 (r - 1)) } : IbRegs) = ibActRegs ctx rvV' (r - 1) F' := by
    unfold ibActRegs
    simp only [rvV', hL]
  refine vc_copy_predec (rv := { ibActRegs ctx rvV r fo1 with put := P', from_ := .ptr ctx.ibw.winBid F' })
    rfl hr1 (by omega) (fun hne => ?_) (fun heq => ?_)
  · rw [hEq]
    have hinvN : ∀ n', (strict = true → n' = r - 1) →
        ByteInv ctx strict n0 ⟨mkIbRegs ctx { rv with left := rv.left - c }, ctx.stkEnv, mm, os⟩ n'
          ⟨mkIbRegs ctx (ibActRegs ctx rvV' (r - 1) F'), ctx.stkEnv, m', os1⟩ :=
      fun n' hn' => ⟨rvV', sf1, sv1, r - 1, F', hcV', rfl, by omega, by show r - 1 ≤ rvV.left - 1; omega,
        by rw [hF']; omega, by rw [hF']; omega,
        by
          rcases hfR with h | h
          · exact Or.inl h
          · right; rw [hF']; show fo1.toInt + 1 < _ + ((2 ^ ctx.ibw.wbits - (rvV.left - 1) : Nat) : Int)
            omega,
        hmo1, hoff1, hlt', hb1, hme1, by show _ ≤ _ - (if _ then rvV.left - 1 - (r - 1) else 0); rw [hL]; exact hfar1,
        hlm1, hn'⟩
    have hm3 : copyRegOf ⟨mkIbRegs ctx (ibActRegs ctx rvV' (r - 1) F'), ctx.stkEnv, m', os1⟩ = r - 1 := copyRegOf_eq rfl (by omega)
    cases strict
    · exact hinvN 0 (fun h => Bool.noConfusion h)
    · simp only [↓reduceIte]
      rw [hm3]
      exact ⟨by rw [hn1 rfl]; omega, hinvN _ (fun _ => rfl)⟩
  · rw [hEq]
    have hr1' : r = 1 := by omega
    apply hk
    let rvF : IbRegs := ibActRegs ctx rvV' (r - 1) F'
    have hcF : IbCore ctx strict rvF sf1 sv1
        ⟨mkIbRegs ctx rvF, ctx.stkEnv, m', os1⟩ :=
      hcV'.with_regs rvF hcV.ret_ty hcV.len_ty (Or.inl (Or.inr ⟨_, _, rfl⟩)) (Or.inl ⟨_, rfl⟩) hcV.bits_le
        hcV.hold_lt hcV.have_lt hcV'.in_buf (by
          show IbWin ctx m' sf1.whave (rvV.left - 1 - (r - 1)) rvV'.put
          rw [heq, Nat.sub_zero]; exact hwin')
    have hlen1 : sf1.length < L0 := by
      rw [← hlm1, hlm0]; omega
    refine ⟨rvF, sf1, sv1, hcF, hmo1, hoff1, hlt', hb1, hme1, ?_, hlen1⟩
    show _ ≤ _ - (if _ then rvV.left - 1 - (r - 1) else 0)
    rw [hL]; exact hfar1

end Zlib.Proof.Infback
