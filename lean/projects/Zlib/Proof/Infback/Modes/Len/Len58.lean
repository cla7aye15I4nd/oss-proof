import Zlib.Proof.Infback.Modes.Len.Len57

/-!
# `Zlib.Proof.InfbackModesLen58` — `CopyBodyVC` from the byte-copy obligation `ByteCopyVC`
(`left -= copy; do { *put++ = *from++; } while (--copy);`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- OPEN: the last two statements of one copy-loop iteration (`left -= copy;` and the inner byte
loop), from `IbCore` with `copy = c`, `from = &window[fo]`, `state->length` already decreased. -/
def ByteCopyVC (ctx : IbCtx) (strict : Bool) (Inv2 : Nat → SymState → Nat → SymState → Prop)
    (meas2 : SymState → Nat) : Prop :=
  ∀ {n0 L0 c : Nat} {fo : Int64} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {k : ContPost},
    IbCore ctx strict rv sf sv s → rv.copy = .int .u32 (BitVec.ofNat 32 c) →
    rv.from_ = .ptr ctx.ibw.winBid fo → 1 ≤ c → c ≤ rv.left → sf.length + c = L0 → sf.length < 2 ^ 32 →
    sf.mode = MODE_LEN → (1 ≤ sf.offset ∧ sf.offset < 2 ^ 32) → IbLenTables ctx s.mem sf → rv.bits ≤ 7 →
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n0) →
    sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0) →
    (∃ cA, FromOK ctx rv.left sf.offset fo cA ∧ c ≤ cA) →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    (∀ s', CopyPost ctx strict n0 L0 s' → k.normal s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs) ctx.baseEnv
      (.int .i32) k s
      [.expr (.assign .subEq (.var "left") (.var "copy")), ibByteCopyA (Inv2 n0) meas2]

theorem ib_meas_budget {os os' : OSState} (h : os'.readBudget = os.readBudget) (hv b : Nat) :
    infbackProgMeas os' hv b = infbackProgMeas os hv b := by
  unfold infbackProgMeas; rw [h]

theorem copyBodyVC_of {ctx : IbCtx} {strict : Bool}
    (hbyte : ∃ Inv2 meas2, ByteCopyVC ctx strict Inv2 meas2) : CopyBodyVC ctx strict := by
  obtain ⟨Inv2, meas2, hby⟩ := hbyte
  refine ⟨Inv2, meas2, ?_⟩
  intro n0 rv sf sv s k hci hg hk
  obtain ⟨hc, hmo, hlen1, hoff1, hlt, hb7, hme, hfar⟩ := hci
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  have hG : ∀ s_g, GotoLeavePost ctx strict s_g →
      k.onGoto "inf_leave" (s_g.exitBlock regs.length stk.length) := fun s_g hgl => by
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  unfold ibCopyBodyL
  rw [vcStmtGen_block_cons_mk]
  -- `ROOM();`
  refine ib_seq1 (fun s' => ∃ left' put' whave',
      IbCore ctx strict { rv with left := left', put := put' } { sf with whave := whave' } sv s' ∧
      1 ≤ left' ∧ left' ≤ 2 ^ ctx.ibw.wbits ∧
      sf.offset ≤ 2 ^ ctx.ibw.wbits - (if whave' < 2 ^ ctx.ibw.wbits then left' else 0) ∧
      IbLenTables ctx s'.mem { sf with whave := whave' } ∧ s'.os.readBudget = os.readBudget)
    (fun _ => rfl) (fun _ => rfl)
    (vc_room' hc hG (fun left' put' whave' s' h1 h2 hcase hc' hbud hltp => ⟨left', put', whave', hc', h1, h2,
      by
        rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, _, rfl⟩
        · simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
          have : sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rv.left else 0) := hfar
          split at this <;> omega
        · exact hfar,
      hltp hlt, hbud⟩)) ?_
  rintro s1 ⟨left1, put1, whave1, hc1, hl1, hl2, hfar1, hlt1, hbud1⟩
  have hoffw : sf.offset ≤ 2 ^ ctx.ibw.wbits := by split at hfar1 <;> omega
  -- `copy = state->wsize - state->offset;`
  refine ib_seq1 (fun s' => IbCore ctx strict { rv with left := left1, put := put1, copy := .int .u32 (BitVec.ofNat 32 (2 ^ ctx.ibw.wbits - sf.offset)) } { sf with whave := whave1 } sv s' ∧
      s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_copy_wsoff hc1 hoffw (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
  rintro s2 ⟨hc2, hm2, ho2⟩
  -- the `from` / `copy` split
  refine ib_seq1 (fun s' => ∃ fo c', IbCore ctx strict { rv with left := left1, put := put1, from_ := .ptr ctx.ibw.winBid fo, copy := .int .u32 (BitVec.ofNat 32 c') } { sf with whave := whave1 }
      sv s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os ∧ FromOK ctx left1 sf.offset fo c')
    (fun _ => rfl) (fun _ => rfl)
    (vc_from_split hc2 rfl hoffw (fun s' fo c' hc' hm' ho' hok => ⟨fo, c', hc', hm'.trans hm2,
      ho'.trans ho2, hok⟩)) ?_
  rintro s3 ⟨fo, c', hc3, hm3, ho3, hfok⟩
  have hc'1 : 1 ≤ c' := by
    rcases hfok with ⟨h1, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  have hc'l : c' ≤ left1 := by
    rcases hfok with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  have hw15 : ctx.ibw.wbits ≤ 15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hw15
  -- `if (copy > state->length) copy = state->length;`
  refine ib_seq1 (fun s' => IbCore ctx strict { rv with left := left1, put := put1, from_ := .ptr ctx.ibw.winBid fo, copy := .int .u32 (BitVec.ofNat 32 (min c' sf.length)) }
      { sf with whave := whave1 } sv s' ∧ s'.mem = s1.mem ∧ s'.os = s1.os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_copy_min_len hc3 rfl (by omega) hlen1.2 (fun s' hc' hm' ho' => ⟨hc', hm'.trans hm3, ho'.trans ho3⟩)) ?_
  rintro s4 ⟨hc4, hm4, ho4⟩
  -- `state->length -= copy;`
  refine ib_seq1 (fun s' => ∃ m5, s' = { s4 with mem := m5 } ∧ MemMutRange s4.mem m5 ctx.ibw.stBid 108 112 ∧
      IbCore ctx strict { rv with left := left1, put := put1, from_ := .ptr ctx.ibw.winBid fo, copy := .int .u32 (BitVec.ofNat 32 (min c' sf.length)) }
      { sf with whave := whave1, length := sf.length - min c' sf.length } sv { s4 with mem := m5 })
    (fun _ => rfl) (fun _ => rfl)
    (vc_len_sub_copy hc4 rfl (Nat.min_le_right _ _) hlen1.2 (fun m5 hmut hc5 => ⟨m5, rfl, hmut, hc5⟩)) ?_
  rintro s5 ⟨m5, rfl, hmut5, hc5⟩
  have hlt5 : IbLenTables ctx m5 { sf with whave := whave1, length := sf.length - min c' sf.length } := by
    have h4 : IbLenTables ctx s4.mem { sf with whave := whave1 } := by rw [hm4]; exact hlt1
    exact IbLenTables.of_st_memMut_below_codes (by decide) hc4.frame hc5.frame hc4.ibw_inv hc5.ibw_inv hmut5 h4
  refine hby (n0 := n0) (L0 := sf.length) hc5 rfl rfl (show 1 ≤ min c' sf.length by omega)
    (show min c' sf.length ≤ left1 by omega) (show sf.length - min c' sf.length + min c' sf.length = sf.length by omega)
    (show sf.length - min c' sf.length < 2 ^ 32 by omega) hmo hoff1
    hlt5 hb7 (fun hs => ?_) hfar1 ⟨c', hfok, Nat.min_le_left _ _⟩ hG (fun s' hp => ?_)
  · show infbackProgMeas s4.os rv.have_ rv.bits + 1 < n0
    rw [ho4, ib_meas_budget hbud1]
    exact hme hs
  · show k.normal (s'.exitBlock _ _)
    obtain ⟨_, _, _, hcp, _⟩ := id hp
    rw [exitBlock_same_len (hcp.regs_len.trans hrl.symm) (hcp.stack_len.trans hsl.symm)]
    exact hk s' hp

end Zlib.Proof.Infback
