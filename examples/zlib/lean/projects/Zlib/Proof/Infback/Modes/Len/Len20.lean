import Zlib.Proof.Infback.Modes.Len.Len19

/-!
# `Zlib.Proof.InfbackModesLen20` — `if ((unsigned)(last.bits + here.bits) <= bits) break;`,
`last.fld` reads on raw states, subtable offset arithmetic
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_read_last' {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {ik : IntKind}
    {v : BitVec ik.bits} {hblk : Block}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : ∃ rv', s.regs = mkIbRegs ctx rv') (hstk : s.stack = ctx.stkEnv)
    (hhb : s.mem.blocks ctx.lastBid = some hblk)
    (hfl : fieldLayout? ctx.prog.tags codeCTy fld = some (off, .int ik))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.lastBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int ik) = some (.int ik v))
    (hmh : ∀ p ∈ mh, p.1 ≠ ctx.lastBid)
    (hK : K (.int ik v) (.int ik) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.member (.var "last") fld) K := by
  obtain ⟨rv', hr⟩ := hregs
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hr hstk hhb hrd hK
  subst hr hstk
  rw [vcExprR_member_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  have hlu : ctx.stkEnv.lookup "last" = some (ctx.lastBid, codeCTy) := rfl
  rw [hlu]
  try dsimp only
  rw [hfl]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  exact ⟨rfl, ⟨hblk, hhb⟩, fun p hp => Or.inl (hmh p hp), hK⟩

theorem ib_cast_i32_u32 {m : Mem} (n : Nat) (hn : n < 2 ^ 31) {K : Val → CTy → Prop}
    (hK : K (.int .u32 (BitVec.ofNat 32 n)) (.int .u32)) :
    vcCast m (.int .u32) (.int .i32 (BitVec.ofNat 32 n)) K := by
  show K (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofNat 32 n)))) (.int .u32)
  rw [ib_i32_ofNat_num n hn]
  change K (.int .u32 (BitVec.ofInt 32 (n : Int))) (.int .u32)
  rw [BitVec.ofInt_natCast]; exact hK

/-- `if ((unsigned)(last.bits + here.bits) <= bits) break;` -/
theorem vc_sub_break {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv lv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv) (hlast : sv.last = some lv)
    (hbrk : lv.bits.toNat + cv.bits.toNat ≤ rv.bits → k.onBreak s)
    (hnorm : rv.bits < lv.bits.toNat + cv.bits.toNat → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibSubBreak := by
  have hb56 := hc.bits_le
  obtain ⟨_, _, ⟨_, hcv⟩, ⟨_, hlcv⟩⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  obtain ⟨_, hl1, _⟩ := hlcv lv hlast
  have hb1 : cv.bits.toNat < 256 := cv.bits.isLt
  have hb2 : lv.bits.toNat < 256 := lv.bits.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibSubBreak
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine ib_read_last hc (ib_fl_code ctx).2.1 hl1 (fun _ hp => by cases hp) ?_
  try dsimp only
  refine ib_read_here hc (ib_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  try dsimp only
  refine vcBinary_add_u8_u8 _ _ ?_
  refine ib_cast_i32_u32 _ (by show lv.bits.toNat + cv.bits.toNat < 2 ^ 31; omega) ?_
  rw [vcExprR_var_mk]
  have hlu_b : (mkIbRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [vcBinary_le_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat 32 (lv.bits.toNat + cv.bits.toNat)).toNat = lv.bits.toNat + cv.bits.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.bits).toNat = rv.bits := by
    change (BitVec.ofNat 32 rv.bits).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun heq => hnorm ?_⟩
  · rw [vcStmtGen_breakStmt_mk]
    refine hbrk (Classical.byContradiction fun hcon => hne ?_)
    split
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h
      have h' : (((lv.bits.toNat + cv.bits.toNat : Nat)) : Int) ≤ (rv.bits : Int) := h
      omega
    · rfl
  · refine Classical.byContradiction fun hcon => heq ?_
    split
    · decide
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h
      have h' : ¬ (((lv.bits.toNat + cv.bits.toNat : Nat)) : Int) ≤ (rv.bits : Int) := h
      omega

theorem ib_sub_off {toff : Int64} {val j : Nat} {sz : Nat}
    (h0 : 0 ≤ toff.toInt) (hsz : toff.toInt.toNat + 4 * sz < 2 ^ 63) (hv : val ≤ sz) (c : Int) :
    Int64.ofInt (toff.toInt + 4 * ((val + j : Nat) : Int) + c) =
      Int64.ofInt ((Int64.ofInt (toff.toInt + 4 * (val : Int))).toInt + 4 * (j : Int) + c) := by
  rw [int64_ofInt_toInt (by omega) (by omega)]
  congr 1
  omega

end Zlib.Proof.Infback
