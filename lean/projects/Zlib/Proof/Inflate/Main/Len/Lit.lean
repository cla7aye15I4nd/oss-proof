import Zlib.Proof.Inflate.Main.Len.Inv
import Zlib.Proof.Inflate.Main.Copy
import Zlib.Proof.Inflate.Main.Loop
import Zlib.Proof.Infback.Modes.Len.Len4

/-!
# `Zlib.Proof.InflateMainLenLit` — the LIT case (items 170..174) as a loop step; `lna_lit`

`case LIT: if (left == 0) goto inf_leave; *put++ = (unsigned char)(state->length); left--;
state->mode = LEN; break;`  Ported from `InfbackModesLen4` (`vc_lit_store`, `vc_left_dec`) with
`IfCore` / `IfOutBuf`: the byte goes to `next_out₀ + (out₀ - left)`, `left` drops by one (strict
measure decrease), the mode-16200 clause is carried over from the 16205 clause
(`ln_inv_mode_len`).  The `left == 0` exit reaches `IfLeavePostG` (`Z_OK` with `left = 0`).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (annotateInfbackListAux erase_annotateInfbackList)

set_option maxRecDepth 200000

def lnLitHead : List AnnStmt :=
  [ .ifStmt (.binary .eq (.var "left") (.lit 0)) (.gotoStmt "inf_leave") none,
    .expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
      (.cast (.int .u8) (.paren (.arrow (.var "state") "length")))),
    .expr (.incDec .postDec (.var "left")),
    .expr (.assign .eq (.arrow (.var "state") "mode") (.var "LEN")),
    .breakStmt ]

def lnLitAnn : List AnnStmt :=
  lnLitHead ++ (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 175)).1

theorem ln_erase_litHead : AnnStmt.eraseList lnLitHead = (ifSwitchList.drop 170).take 5 := rfl

theorem ln_erase_lit : AnnStmt.eraseList lnLitAnn = ifSwitchList.drop 170 := by
  unfold lnLitAnn
  rw [tl_eraseList_append, ln_erase_litHead, erase_annotateInfbackList]
  have : ifSwitchList.drop 175 = (ifSwitchList.drop 170).drop 5 := by rw [List.drop_drop]
  rw [this, List.take_append_drop]

/-- `if (left == 0) goto inf_leave;` -/
theorem ln_vc_left0 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hregs : s.regs = mkIfRegs ctx rv) (hl32 : rv.left < 2 ^ 32)
    (hz : rv.left = 0 → k.onGoto "inf_leave" s) (hnz : rv.left ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .eq (.var "left") (.lit 0 .i32 sfx lb raw)) (.gotoStmt "inf_leave") none) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs
  subst hregs
  have hlu : (mkIfRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat 32 rv.left), .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits rv.left).toNat = rv.left := by
    change (BitVec.ofNat 32 rv.left).toNat = rv.left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
  have e0 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  erw [e1, e0]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun h => ?_, fun h => hnz ?_⟩
  · have hc0 : rv.left = 0 := by
      refine Classical.byContradiction fun hne => ?_
      apply h; simp [Sem.cmpOrd]; omega
    rw [vcStmtGen_gotoStmt_mk]; exact hz hc0
  · intro hc0; apply h; simp [Sem.cmpOrd, hc0, IntKind.bits]

/-- `left--;` -/
theorem ln_vc_left_dec {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost}
    (hl1 : 1 ≤ rv.left) (hl32 : rv.left < 2 ^ 32)
    (hk : k.normal { regs := mkIfRegs ctx { rv with left := rv.left - 1 }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIfRegs ctx rv, stack := stk, mem := m, os := os } (.expr (.incDec .postDec (.var "left"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  rw [hlu, vcIncDecVarCont_some]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hdec : BitVec.ofNat IntKind.u32.bits rv.left +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.left - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 rv.left + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (rv.left - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
    have hsum : rv.left + (2 ^ 32 - 1) = (rv.left - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  rw [hdec, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst hbv
  have hset : (mkIfRegs ctx rv).set "left"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.left - 1))) (.int .u32) =
      mkIfRegs ctx { rv with left := rv.left - 1 } := rfl
  rw [hset]
  exact hk

/-- `*put++ = (unsigned char)(state->length);` at `put = .ptr ob po` inside the output block. -/
theorem ln_vc_lit_store {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {m : Mem} {os : OSState} {k : ContPost}
    {ob : BlockId} {po : Int64} {blk : Block}
    (hc : IfCore ctx rv sf sv { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hput : rv.put = .ptr ob po) (hb : m.blocks ob = some blk) (hperm : blk.perm = .rw)
    (h0 : 0 ≤ po.toInt) (hlt : po.toInt.toNat + 1 ≤ blk.size)
    (hk : ∀ m',
      MemMutRange m m' ob po.toInt.toNat (po.toInt.toNat + 1) →
      (∃ blk', m'.blocks ob = some blk' ∧ ∃ u, blk'.bytes po.toInt.toNat = .byte u) →
      k.normal { regs := mkIfRegs ctx { rv with put := .ptr ob (Int64.ofInt (po.toInt + 1)) }, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
        (.cast (.int .u8) (.paren (.arrow (.var "state") "length"))))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk, vcExprR_incDec_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [hlu, vcIncDecVarCont_some, hput]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  refine Zlib.Proof.Infback.vcBinary_ptr_add1_u8 hb h0 (by omega) ?_
  unfold vcCast
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  try dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : ((mkIfRegs ctx rv).set "put" (.ptr ob (Int64.ofInt (po.toInt + 1))) (.ptr (.int .u8))).lookup
      "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) := if_fl_u32 ctx "length" 108 (by zlib_schema_field_tac)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = Int64.ofNat 108 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 sf.length) :=
    hc.state_at (108, 4, .int .u32, fun sf => .int .u32 sf.length) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  rw [h108, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hin1 : Mem.inBounds blk po 1 = true := inBounds_iff.mpr ⟨h0, by omega⟩
  obtain ⟨m', hwr, hrd', hmut⟩ := Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut
    (tags := ctx.prog.tags) (ty := .int .u8) hb hperm (by rw [sizeofTy_int]; exact hin1)
    (by rw [alignofTy_int]; exact isAligned_one h0) rfl ⟨_, rfl⟩
  rw [hwr]
  try dsimp only
  have hmut' : MemMutRange m m' ob po.toInt.toNat (po.toInt.toNat + 1) := by
    rw [sizeofTy_int] at hmut; exact hmut
  obtain ⟨blk', hb', hmeta, _⟩ := hmut'.2.2 blk hb
  have hin1' : Mem.inBounds blk' po 1 = true := by simpa [Mem.inBounds, hmeta.1] using hin1
  obtain ⟨u, hu⟩ := Zlib.Proof.Infback.ib_readVal_u8_byte hb' hin1' hrd'
  exact hk m' hmut' ⟨blk', hb', u, hu⟩

end Zlib.Proof.InflateMain.Len
