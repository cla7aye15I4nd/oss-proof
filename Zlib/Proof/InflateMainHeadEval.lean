import Zlib.Proof.InflateMainHeadZlib
import Zlib.Proof.InfbackModesTable

/-!
# `Zlib.Proof.InflateMainHeadEval` — pure condition evaluations of `case HEAD:`
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem len_val (hold : Nat) (h : hold < 2 ^ 64) :
    BitVec.ofInt IntKind.u32.bits
      ↑((BitVec.ofInt IntKind.u32.bits ↑(BitVec.ofNat 64 hold).toNat &&&
            BitVec.ofInt IntKind.u32.bits 1 <<< (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat -
              BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt) +
          BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat =
      BitVec.ofNat 32 (hold % 16 + 8) := by
  have e1 : (BitVec.ofInt IntKind.u32.bits 1 <<< (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt) =
      BitVec.ofNat IntKind.u32.bits (2 ^ 4 - 1) := rfl
  have e2 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt =
      BitVec.ofNat IntKind.u32.bits 8 := rfl
  have e3 : (BitVec.ofNat 64 hold).toNat = hold := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [e1, e2, e3, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have h1 : hold % 16 + 8 < 2 ^ 32 := by omega
  have hm : hold % 2 ^ 32 % 2 ^ 4 = hold % 16 := Nat.mod_mod_of_dvd _ (by decide)
  have hx : (BitVec.ofNat 32 hold &&& BitVec.ofNat 32 (2 ^ 4 - 1)).toNat = hold % 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 32 by decide), Nat.and_two_pow_sub_one_eq_mod, hm]
  have hy : ((BitVec.ofNat 32 hold &&& BitVec.ofNat 32 (2 ^ 4 - 1)) + BitVec.ofNat 32 8).toNat =
      hold % 16 + 8 := by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega
  exact hy.trans ((Nat.mod_eq_of_lt h1).symm.trans (BitVec.toNat_ofNat _ _).symm)

theorem headMethodEval (ctx : IfCtx) (contracts : ContractEnv) : HeadMethodEval ctx contracts := by
  intro rv sf sv s hc K hK
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat 64 rv.hold), .int .u64) := rfl
  simp only [hdBitsE, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_var_mk,
    vcExprR_lit_mk, hlu, vcVarCont_some, vcCast, vcPureCast?, CTy.intKind?, CTy.unqual,
    CTy.isVoid, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, valIntNum, IntKind.signed,
    Zlib.Proof.Infback.vcBinary_shl_u32, Zlib.Proof.Infback.vcBinary_sub_u32_i32,
    Zlib.Proof.Infback.vcBinary_bitAnd_u32_u32, Zlib.Proof.Infback.vcBinary_ne_u32_i32]
  repeat' (first | exact hK _ _ _ _ _ (fun _ => trivial) | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro)

theorem vcUnary_logNot_i32 (bv : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcUnary .logNot (.int .i32 bv) K = (True ∧ K (.int .i32 (if bv == 0 then 1 else 0)) (.int .i32)) :=
  rfl

theorem vcBinary_bitAnd_i32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      (True ∧ K (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 a) &&&
        BitVec.ofInt IntKind.i32.bits (valIntNum .i32 b))) (.int .i32)) := rfl

theorem vcBinary_add_u32_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u32.bits) (b : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u32 a) (.int .u32) (.int .u64 b) (.int .u64) K =
      ((vcIntBinOp .add .u32 a .u64 b).1 ∧
        K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 a) +
          BitVec.ofInt IntKind.u64.bits (valIntNum .u64 b))) (.int .u64)) := rfl

theorem vcBinary_mod_u64_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .mod (.int .u64 a) (.int .u64) (.int .i32 b) (.int .i32) K =
      ((vcIntBinOp .mod .u64 a .i32 b).1 ∧
        K (.int .u64 (BitVec.ofInt IntKind.u64.bits
          (Int.tmod (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a)))
            (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 b)))))) (.int .u64)) := rfl

theorem headCheckEval (ctx : IfCtx) (contracts : ContractEnv) : HeadCheckEval ctx contracts := by
  intro rv sf sv s hc K hK
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat 64 rv.hold), .int .u64) := rfl
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hrd := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  simp only [ifHeadCheckC, hdBitsE, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_cast_mk,
    vcExprR_var_mk, vcExprR_lit_mk, vcExprR_logOr_mk, vcExprR_unary_mk, vcExprR_arrow_mk, hlu,
    hlu_st, vcVarCont_some, vcCast, vcPureCast?, CTy.intKind?, CTy.unqual,
    CTy.isVoid, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, valIntNum, IntKind.signed,
    Zlib.Proof.Infback.infStatePtrTy, CTy.decay, hfl, vcReadHeapPlace, h16, hrd,
    Zlib.Proof.Infback.vcBinary_shl_u32, Zlib.Proof.Infback.vcBinary_sub_u32_i32,
    Zlib.Proof.Infback.vcBinary_bitAnd_u32_u32, vcBranch, vcTruthy]
  repeat' (first | exact ⟨stblk, hstb⟩ | exact hK _ _ _ _ _ (fun _ => trivial) | decide |
    exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) |
    exact ⟨by decide, fun h => absurd h (by decide)⟩ | trivial | rfl | apply And.intro | intro _)

theorem headLenVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) :
    HeadLenVC ctx strict contracts := by
  intro rv sf sv s k hc hk
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  have hs : stk = ctx.stkEnv := hc.stack_eq
  subst hr hs
  have hlu : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat 64 rv.hold), .int .u64) := rfl
  have hlu_len : (mkIfRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_len, vcDiscardAssignVarCont_some]
  simp only [hdBitsE, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_cast_mk, vcExprR_var_mk,
    vcExprR_lit_mk, hlu, hlu_len, vcVarCont_some, vcCast, vcPureCast?, CTy.intKind?, CTy.unqual,
    CTy.isVoid, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, valIntNum, IntKind.signed,
    Zlib.Proof.Infback.vcBinary_shl_u32, Zlib.Proof.Infback.vcBinary_sub_u32_i32,
    Zlib.Proof.Infback.vcBinary_bitAnd_u32_u32, Zlib.Proof.Infback.vcBinary_add_u32_i32,
    vcDiscardAssignStepCont_some, Sem.assignOpToBin?, vcBindVal]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, by decide, fun h => h.elim, trivial,
    fun h => h.elim, List.not_mem_nil, rfl, trivial, ⟨_, rfl⟩, ?_⟩
  intro bv' hbv
  have hv : bv' = BitVec.ofNat 32 (rv.hold % 16 + 8) := hbv.trans (len_val rv.hold hc.hold_lt)
  subst hv
  have hset : (mkIfRegs ctx rv).set "len" (.int .u32 (BitVec.ofNat 32 (rv.hold % 16 + 8))) (.int .u32) =
      mkIfRegs ctx { rv with len := .int .u32 (BitVec.ofNat 32 (rv.hold % 16 + 8)) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty (Or.inl ⟨_, rfl⟩) hc.from_ty hc.copy_ty hc.bits_le
    hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

theorem headWinEval (ctx : IfCtx) (contracts : ContractEnv) : HeadWinEval ctx contracts := by
  intro rv sf sv s L hc hlen hL K hK
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu : (mkIfRegs ctx rv).lookup "len" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits L), .int .u32) := by
    show some (rv.len, CTy.int IntKind.u32) = _; rw [hlen]; rfl
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wbits" = some (68, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wbits" = some _)
  have h68 : Int64.ofInt ((0 : Int64).toInt + (68 : Nat)) = Int64.ofNat 68 := rfl
  have hLn : (BitVec.ofNat IntKind.u32.bits L).toNat = L :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hL)
  have hwn : (BitVec.ofNat IntKind.u32.bits sf.wbits.toNat).toNat = sf.wbits.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sf.wbits.isLt)
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 68) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits sf.wbits.toNat)) := by
    rw [hc.state_at.rd_wbits]
    have he : BitVec.ofNat IntKind.u32.bits sf.wbits.toNat = sf.wbits := BitVec.eq_of_toNat_eq hwn
    rw [he]
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have h15 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat = 15 := rfl
  have h0 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  simp only [ifHeadWinC, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk, vcExprR_lit_mk,
    vcExprR_logOr_mk, vcExprR_logAnd_mk, vcExprR_arrow_mk, hlu, hlu_st, vcVarCont_some,
    CTy.unqual, Sem.ofIntCast, Zlib.Proof.Infback.infStatePtrTy, CTy.decay, hfl,
    vcReadHeapPlace, h68, hrd, Zlib.Proof.Infback.vcBinary_gt_u32_i32,
    Zlib.Proof.Infback.vcBinary_ne_u32_i32, Zlib.Proof.Infback.vcBinary_gt_u32_u32,
    vcBranch, vcTruthy, hLn, hwn, h15, h0]
  repeat' (first | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | trivial | rfl | apply And.intro | intro _)
  all_goals refine hK _ _ _ _ _ (fun hz => ?_)
  all_goals simp_all [Sem.cmpOrd, IntKind.bits]
  all_goals omega

/-! ## The `case HEAD:` theorem with the proved pieces plugged in -/

/-- `case HEAD:` of `inflate()`.  Remaining explicit inputs: `hstep` (G11, shared
`InflateStateInv` transfer), `hgz` (gzip-magic arm: `crc32` calls and `hbuf` stores), `hset`
(items 10..14: `wbits`/`dmax`/`flags` stores, `adler32(0, NULL, 0)` into `strm->adler` and
`state->check`, the `DICTID`/`TYPE` mode store). -/
theorem vc_head_case_main {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hTI : HdTotalsInv ctx) (hstep : IfInvStep ctx) (hgz : HeadGzipVC ctx strict contracts)
    (hdone : HeadDoneVC ctx strict contracts) (hset : HeadSetVC ctx strict contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) :=
  vc_head_case hTI hstep
    (headRestVC_of hgz hdone (headZlibVC_of hTI hstep (headCheckEval ctx contracts)
      (headMethodEval ctx contracts) (headLenVC ctx strict contracts) (headWinEval ctx contracts)
      hset))
    hrest he hn hK

end Zlib.Proof.InflateMain
