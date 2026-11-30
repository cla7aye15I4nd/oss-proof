import Zlib.Proof.Infback.Modes.Len.Len59

/-!
# `Zlib.Proof.InfbackModesLen60` — `--copy` and the byte-copy loop invariant `ByteInv`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `--copy` as the loop condition (`copy = r ≥ 1`). -/
theorem vc_copy_predec {ctx : IbCtx} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {r : Nat} {Kt Kf : SymState → Prop}
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 r)) (h1 : 1 ≤ r) (h32 : r < 2 ^ 32)
    (hT : r - 1 ≠ 0 → Kt { regs := mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (r - 1)) }, stack := stk, mem := m, os := os })
    (hF : r - 1 = 0 → Kf { regs := mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (r - 1)) }, stack := stk, mem := m, os := os }) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os } [] []
      (.incDec .preDec (.var "copy")) (fun vc _ s3 _ _ => vcBranch vc (Kt s3) (Kf s3)) := by
  rw [vcExprR_incDec_var_mk]
  have hlu : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu, vcIncDecVarCont_some, hcopy]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  erw [vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hdec : BitVec.ofNat IntKind.u32.bits r +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (r - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 r + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (r - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    have hsum : r + (2 ^ 32 - 1) = (r - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  erw [hdec, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst hbv
  have hset : (mkIbRegs ctx rv).set "copy"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (r - 1))) (.int .u32) =
      mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (r - 1)) } := rfl
  dsimp only
  rw [hset]
  unfold vcBranch vcTruthy
  dsimp only
  have hlt : r - 1 < 2 ^ 32 := by omega
  refine ⟨fun hne => hT (fun h => hne ?_), fun heq => hF ?_⟩
  · change BitVec.ofNat 32 (r - 1) = 0
    rw [h]; rfl
  · have e := congrArg BitVec.toNat (Classical.not_not.mp heq)
    change (BitVec.ofNat 32 (r - 1)).toNat = (0 : BitVec 32).toNat at e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at e
    exact e

/-- Actual registers inside the byte loop: virtual `rvV` (consistent with the window cursor) with
`left` already decreased by the `r` remaining bytes. -/
def ibActRegs (ctx : IbCtx) (rvV : IbRegs) (r : Nat) (fo : Int64) : IbRegs :=
  { rvV with left := rvV.left - r, from_ := .ptr ctx.ibw.winBid fo, copy := .int .u32 (BitVec.ofNat 32 r) }

/-- Byte-loop invariant (`s0` = loop entry). -/
def ByteInv (ctx : IbCtx) (strict : Bool) (n0 : Nat) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (rvV : IbRegs) (sf : IbFields) (sv : IbStkVals) (r : Nat) (fo : Int64),
    IbCore ctx strict rvV sf sv { regs := mkIbRegs ctx rvV, stack := s.stack, mem := s.mem, os := s.os } ∧
    s.regs = mkIbRegs ctx (ibActRegs ctx rvV r fo) ∧
    1 ≤ r ∧ r ≤ rvV.left ∧
    ctx.ibw.winOff.toInt ≤ fo.toInt ∧ fo.toInt + r ≤ ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits : Nat) ∧
    (sf.whave = 2 ^ ctx.ibw.wbits ∨ fo.toInt < ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rvV.left : Nat)) ∧
    sf.mode = MODE_LEN ∧ (1 ≤ sf.offset ∧ sf.offset < 2 ^ 32) ∧ IbLenTables ctx s.mem sf ∧ rvV.bits ≤ 7 ∧
    (strict = true → infbackProgMeas s.os rvV.have_ rvV.bits + 1 < n0) ∧
    sf.offset ≤ 2 ^ ctx.ibw.wbits - (if sf.whave < 2 ^ ctx.ibw.wbits then rvV.left - r else 0) ∧
    ibLenMeas ctx s0 = sf.length ∧
    (strict = true → n = r)

end Zlib.Proof.Infback
