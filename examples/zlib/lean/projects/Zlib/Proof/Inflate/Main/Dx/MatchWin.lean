import Zlib.Proof.Inflate.Main.Dx.MatchSrc

/-!
# `Zlib.Proof.InflateMainDxMatchWin` — pieces of MATCH's window branch (item 162, then-block)

Register / state statement lemmas: `copy = state->F - copy;`, `if (copy > state->F) S`,
`copy -= state->F;`, `copy = state->F;` for `u32` fields `F`.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Len

set_option maxRecDepth 200000

/-- `copy = state->F;` for a `u32` field `F` (value `v`). -/
theorem dx_vc_copy_set_st {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off : Nat} {v : BitVec 32}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 v.toNat) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") (.arrow (.var "state") fld))) := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine if_read_state_u32 hc0 hfl hrd (by simp) rfl ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hset' : BitVec.ofNat 32 v.toNat = bv1 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; first | exact hbv1.symm | exact hbv1
  rw [← hset']
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- `if (copy > state->F) S` (`copy = c`, field value `v`). -/
theorem dx_vc_copy_gt_st {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off c : Nat} {v : BitVec 32} {S : AnnStmt} {E : Option AnnStmt}
    (hc : IfCore ctx rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hT : v.toNat < c → vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s S)
    (hF : c ≤ v.toNat → match E with
      | none => k.normal s
      | some e => vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s e) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .gt (.var "copy") (.arrow (.var "state") fld)) S E) := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  have e1 : (BitVec.ofNat IntKind.u32.bits c).toNat = c := by
    change (BitVec.ofNat 32 c).toNat = c; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  cases E with
  | none =>
    rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    refine if_read_state_u32 hc0 hfl hrd (by simp) rfl ?_
    erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
    refine ⟨trivial, ?_⟩
    erw [e1]
    unfold vcBranch vcTruthy
    dsimp only
    refine ⟨fun hgt => hT ?_, fun hng => hF ?_⟩
    · refine Classical.byContradiction fun hcon => ?_
      apply hgt; simp [Sem.cmpOrd, IntKind.bits]; omega
    · refine Classical.byContradiction fun hcon => ?_
      apply hng; simp [Sem.cmpOrd, IntKind.bits]; omega
  | some e =>
    rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    refine if_read_state_u32 hc0 hfl hrd (by simp) rfl ?_
    erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
    refine ⟨trivial, ?_⟩
    erw [e1]
    unfold vcBranch vcTruthy
    dsimp only
    refine ⟨fun hgt => hT ?_, fun hng => hF ?_⟩
    · refine Classical.byContradiction fun hcon => ?_
      apply hgt; simp [Sem.cmpOrd, IntKind.bits]; omega
    · refine Classical.byContradiction fun hcon => ?_
      apply hng; simp [Sem.cmpOrd, IntKind.bits]; omega

/-- `copy = state->F - copy;` (`copy = c ≤ v`). -/
theorem dx_vc_copy_st_sub {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off c : Nat} {v : BitVec 32}
    (hc : IfCore ctx rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ v.toNat)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (v.toNat - c)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") (.binary .sub (.arrow (.var "state") fld) (.var "copy")))) := by
  have hc0 := hc
  have hvl := v.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some, vcExprR_binary_mk]
  refine if_read_state_u32 hc0 hfl hrd (by simp) rfl ?_
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsub : v - BitVec.ofNat 32 c = BitVec.ofNat 32 (v.toNat - c) := by
    have := Zlib.Proof.Infback.ib_bv_sub hle hvl
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hset' : BitVec.ofNat 32 (v.toNat - c) = bv1 := by
    rw [← hsub]; first | exact hbv1.symm | exact hbv1
  rw [← hset']
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- `copy -= state->F;` (`copy = c`, `v ≤ c`). -/
theorem dx_vc_copy_subEq_st {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off c : Nat} {v : BitVec 32}
    (hc : IfCore ctx rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : v.toNat ≤ c)
    (hc32 : c < 2 ^ 32)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (c - v.toNat)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.var "copy") (.arrow (.var "state") fld))) := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine if_read_state_u32 hc0 hfl hrd (by simp) rfl ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  rw [hcopy]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hsub : BitVec.ofNat 32 c - v = BitVec.ofNat 32 (c - v.toNat) := by
    have := Zlib.Proof.Infback.ib_bv_sub hle hc32
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  have hset' : BitVec.ofNat 32 (c - v.toNat) = bv1 := by
    rw [← hsub]; first | exact hbv1.symm | exact hbv1
  rw [← hset']
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

theorem dx_fl_window (ctx : IfCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "window" = some (88, .ptr (.int .u8)) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "window" = some _)

/-- `from = state->window + (state->F - copy);` with `window = wb + 0`, `copy = c ≤ v`. -/
theorem dx_vc_from_win {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off c : Nat} {v : BitVec 32} {wb : BlockId} {wblk : Block}
    (hc : IfCore ctx rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ v.toNat)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 v))
    (hwin : sf.window = .ptr wb 0) (hwb : s.mem.blocks wb = some wblk) (hsz : v.toNat - c ≤ wblk.size)
    (hk : ∀ s', IfCore ctx { rv with from_ := .ptr wb (Int64.ofInt ((0 : Int64).toInt + ((v.toNat - c : Nat) : Int))) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "from") (.binary .add (.arrow (.var "state") "window")
        (.paren (.binary .sub (.arrow (.var "state") fld) (.var "copy")))))) := by
  have hc0 := hc
  have hvl := v.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  dsimp only at hwb hrd
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_fr : (mkIfRegs ctx rv).lookup "from" = some (rv.from_, .ptr (.int .u8)) := rfl
  rw [hlu_fr, vcDiscardAssignVarCont_some, vcExprR_binary_mk]
  -- `state->window`
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, Zlib.Proof.Infback.infStatePtrTy]
  rw [dx_fl_window ctx]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrdw : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((88 : Nat) : Int)))
      (.ptr (.int .u8)) = some (.ptr wb 0) := by
    rw [← hwin]; exact hc.state_at (88, 8, .ptr (.int .u8), fun sf => sf.window) (by simp [ifFieldTable])
  rw [hrdw]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  -- `(state->F - copy)`
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine if_read_state_u32 hc0 hfl hrd (by simp) rfl ?_
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsub : v - BitVec.ofNat 32 c = BitVec.ofNat 32 (v.toNat - c) := by
    have := Zlib.Proof.Infback.ib_bv_sub hle hvl
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  erw [hsub]
  try dsimp only [CTy.decay]
  erw [vcBinary_ptr_add_int]
  have hpa : Sem.applyBinary zlibPointerConfig ctx.prog.tags m .add (.ptr wb 0) (.ptr (.int .u8))
      (.int .u32 (BitVec.ofNat 32 (v.toNat - c))) (.int .u32) =
      some (.ptr wb (Int64.ofInt ((0 : Int64).toInt + ((v.toNat - c : Nat) : Int))), .ptr (.int .u8)) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte]
    have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 (v.toNat - c))) = some (.u32, ((v.toNat - c : Nat) : Int)) := by
      simp [Sem.valAsInt?, IntKind.signed]
      have hx : (BitVec.ofNat 32 (v.toNat - c)).toNat = v.toNat - c := by
        rw [BitVec.toNat_ofNat]; omega
      exact_mod_cast hx
    rw [hv]
    dsimp only
    have h00 : (0 : Int64).toInt = 0 := rfl
    rw [hd_evalPtrAdd_u8 (sizeofTy_int _ _) hwb (by rw [h00]; omega) (by rw [h00]; omega)]
    rfl
  erw [hpa]
  dsimp only
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_fr, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  rw [vcCast_ptrTy_id _ _ _ (Or.inr ⟨_, _, rfl⟩)]
  refine ⟨rfl, Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty (Or.inl (Or.inr ⟨_, _, rfl⟩)) hc.copy_ty
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- The window facts of `InflateStateInv` in flat-state terms. -/
theorem dx_win_facts {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw) :
    sf.whave.toNat = 0 ∨
    ∃ wb wblk, sf.window = .ptr wb 0 ∧ s.mem.blocks wb = some wblk ∧ wb ≠ ctx.iw.stBid ∧
      wb ∈ ctx.iw.ownedList ∧ sf.wsize.toNat ≤ wblk.size ∧ sf.whave.toNat ≤ sf.wsize.toNat ∧
      sf.wnext.toNat < sf.wsize.toNat ∧ (sf.whave.toNat < sf.wsize.toNat → sf.wnext.toNat = sf.whave.toNat) ∧
      ∀ j < sf.whave.toNat, ∃ u : UInt8, wblk.bytes j = .byte u := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin, _⟩
  obtain ⟨rb, wbits, wsize, whave, wnext, wr, rwr, md, _, hwb, hws, hwh, hwn, _, _, _, _, _, _, _, _, hmatch⟩ := hwin
  have eS : wsize = sf.wsize.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "wsize") (off := 72) (get := fun sf => sf.wsize)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at hws
    exact (Option.some.inj hws).symm
  have eH : whave = sf.whave.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "whave") (off := 76) (get := fun sf => sf.whave)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at hwh
    exact (Option.some.inj hwh).symm
  have eN : wnext = sf.wnext.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "wnext") (off := 80) (get := fun sf => sf.wnext)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at hwn
    exact (Option.some.inj hwn).symm
  subst eS eH eN
  have hrw : readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "window" = some sf.window :=
    IfStateAt.readField_of hc.state_at (e := (88, 8, .ptr (.int .u8), fun sf => sf.window))
      (by simp [ifFieldTable]) (fd := ⟨"window", 88, .ptr (.int .u8), 8, 8⟩) (by zlib_schema_field_tac)
      rfl (fun _ => rfl)
  cases hw : ctx.iw.win? with
  | none =>
    rw [hw] at hmatch
    exact Or.inl hmatch.2.2.1
  | some wb =>
    rw [hw] at hmatch
    obtain ⟨_, _, hwf, wblk, hmb, _, _, hsz2, _, hcases⟩ := hmatch
    rw [hrw] at hwf
    rcases hcases with ⟨_, h0, _⟩ | ⟨hS, hHS, hNS, hHN, hinit⟩
    · exact Or.inl h0
    · refine Or.inr ⟨wb, wblk, Option.some.inj hwf, hmb, hc.base.win_ne wb hw, ?_, by omega, hHS, hNS, hHN, hinit⟩
      simp [InflateWitness.ownedList, hw]

theorem dx_cond_sane {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) :
    CondEval ctx contracts s (.arrow (.var "state") "sane") (sf.sane = 0) := by
  intro K hK
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "sane" = some (8312, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "sane" = some _)
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((8312 : Nat) : Int)))
      (.int .i32) = some (.int .i32 sf.sane) :=
    hc.state_at (8312, 4, .int .i32, fun sf => .int .i32 sf.sane) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hlu : s.regs.lookup "state" = some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := by
    rw [hc.regs_eq]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu hrd hstb
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual, Zlib.Proof.Infback.infStatePtrTy]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK _ _ _ _ _ (fun h => h)⟩

def dxW2 : AnnStmt :=
  .ifStmt (.binary .gt (.var "copy") (.arrow (.var "state") "whave"))
    (.block [.ifStmt (.arrow (.var "state") "sane") (ifBadBlock "invalid distance too far back") none]) none
def dxFromWin (f : String) : AnnStmt :=
  .expr (.assign .eq (.var "from") (.binary .add (.arrow (.var "state") "window")
    (.paren (.binary .sub (.arrow (.var "state") f) (.var "copy")))))
def dxW3 : AnnStmt :=
  .ifStmt (.binary .gt (.var "copy") (.arrow (.var "state") "wnext"))
    (.block [.expr (.assign .subEq (.var "copy") (.arrow (.var "state") "wnext")), dxFromWin "wsize"])
    (some (dxFromWin "wnext"))
def dxW4 : AnnStmt :=
  .ifStmt (.binary .gt (.var "copy") (.arrow (.var "state") "length"))
    (.expr (.assign .eq (.var "copy") (.arrow (.var "state") "length"))) none
def dxWin : AnnStmt :=
  .block [.expr (.assign .eq (.var "copy") (.binary .sub (.arrow (.var "state") "offset") (.var "copy"))),
    dxW2, dxW3, dxW4]

theorem dx_win_erase : dxWin.erase = dxWinBlk := rfl

theorem dx_fl_u32 (ctx : IfCtx) (fld : String) (off : Nat)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

theorem dx_rd_u32_at {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf)
    {off : Nat} {get : IfFields → BitVec 32}
    (hmem : (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 (get sf)) := by
  have e : Int64.ofInt ((0 : Int64).toInt + (off : Nat)) = Int64.ofNat off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; rfl
  rw [e]; exact h _ hmem

theorem dx_meas_bad' (a b c d e f g : Nat) (h : 16199 ≤ d ∧ d ≤ 16205) :
    ifMeasOf 16209 a b c = 0 ∧ 0 < ifMeasOf d e f g := by
  have ht : ifTerminal d = false := by
    show (decide (16208 ≤ d) || decide (d < 16180)) = false; simp; omega
  have ht' : ifTerminal 16209 = true := by decide
  unfold ifMeasOf
  rw [ht, ht']
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> first | trivial | omega

/-- The window branch of MATCH item 162 (modulo gap G50 for the "too far back" arm's tables). -/
theorem dx_win_holds {ctx : IfCtx} {strict : Bool} (hg50 : DxG50 ctx) : DxMatchWinVC ctx strict := by
  refine ⟨dxWin, dx_win_erase, fun lbl => rfl, ?_⟩
  intro n kp k rv sf sv s hK hbrk hh hm hnz hn hcopy hlt hpost
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  obtain ⟨lcode, dcode, lb, db, len, off, ex, was, back, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    _, _, _, _, _, m4⟩ := (tlModeCl_of_inv hh.inv) sf.mode.toNat hc.state_at.readNat_mode |>.2.2 hmo
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := m4 hm
  have eL : len = sf.length.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "length") (off := 108) (get := fun sf => sf.length)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g5
    exact (Option.some.inj g5).symm
  have eO : off = sf.offset.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "offset") (off := 112) (get := fun sf => sf.offset)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g6
    exact (Option.some.inj g6).symm
  subst eL eO
  have hsane : sf.sane ≠ 0 := by
    have hinv0 := hh.inv
    rcases hinv0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsc, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, h12b, _⟩ := hsc
    have hr : readIntField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "sane" = some sf.sane.toInt := by
      unfold readIntField?
      rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
        readField?_state_eq (ctx := ctx) (fd := ⟨"sane", 8312, .int .i32, 4, 4⟩),
        hc.state_at (8312, 4, .int .i32, fun sf => .int .i32 sf.sane) (by simp [ifFieldTable])]
      rfl
    rw [hr] at h12; cases h12
    intro h0; rw [h0] at h12b; exact absurd h12b (by decide)
  have hwf := dx_win_facts hc hh.inv
  have hle := hc.left_le
  have hout := hc.out_le
  have hA32 := hc.out_lt
  have hO32 := sf.offset.isLt
  have hW32 := sf.wnext.isLt
  have hS32 := sf.wsize.isLt
  have hH32 := sf.whave.isLt
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold dxWin
  rw [vcStmtGen_block_cons_mk]
  -- `copy = state->offset - copy;`
  refine if_seq1 (fun s1 => IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (sf.offset.toNat - (rv.out - rv.left))) } sf sv s1 ∧
      s1.mem = m ∧ s1.os = os) (fun _ => rfl) (fun _ => rfl)
    (dx_vc_copy_st_sub hc0 hcopy (by omega) (dx_fl_offset ctx) (dx_rd_offset hc0.state_at)
      (fun s' a b c => ⟨a, b, c⟩)) ?_
  rintro s1 ⟨hc1, hm1, ho1⟩
  -- `if (copy > state->whave) { if (state->sane) { …; BAD; break; } }`
  refine if_seq1 (fun s2 => IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (sf.offset.toNat - (rv.out - rv.left))) } sf sv s2 ∧
      s2.mem = m ∧ s2.os = os ∧ sf.offset.toNat - (rv.out - rv.left) ≤ sf.whave.toNat) (fun _ => rfl) (fun _ => rfl)
    (dx_vc_copy_gt_st (fld := "whave") (off := 76) (E := none) hc1 rfl (by omega)
      (dx_fl_u32 ctx "whave" 76 (by zlib_schema_field_tac)) (dx_rd_u32_at hc1.state_at (get := fun sf => sf.whave) (by simp [ifFieldTable]))
      (fun hlt2 => ?_) (fun hge => ⟨hc1, hm1, ho1, hge⟩)) ?_
  · rcases s1 with ⟨r1, st1, m1, os1⟩
    dsimp only at hm1 ho1
    subst m1 os1
    have hr1 := hc1.regs_eq
    have hs1 := hc1.stack_eq
    dsimp only at hr1 hs1
    subst r1 st1
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    refine dx_vc_if_badS (by decide) hc1 (dx_cond_sane hc1) (fun s' bid hc' hin hrd hblk _ hfr2 htf htb hcs => ?_)
      (fun h0 => absurd h0 hsane)
    show k.onBreak ((s'.exitBlock _ _).exitBlock _ _)
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hc'.regs_eq]; try simp [mkIfRegs]) (by rw [hc'.stack_eq]; try rfl)]
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hc'.regs_eq]; try simp [mkIfRegs]) (by rw [hc'.stack_eq]; try rfl)]
    refine hbrk s' ?_
    have tabs := dx_tabsT hg50 hc0 hh.inv (DxFrT.of_bad htb)
    have hmd' : ({ sf with mode := BitVec.ofNat 32 M_BAD } : IfFields).mode.toNat = 16209 := rfl
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      dxInvStep (sf := sf) (sf' := { sf with mode := BitVec.ofNat 32 M_BAD }) hh.inv hc0.state_at hc'.state_at rfl hmo (Or.inr hmd') hc0.base hc'.base hc0.frame hc'.frame
        tabs.1 tabs.2 (by have := dx_back_bounds hh.inv hc0.state_at; exact this)
        ⟨fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide),
          fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide)⟩
    have hh' := tl_head_mk2 hh hmr hc' hinv' (IfMsgOk.of_fresh hrd hin hblk) (by rw [hmd']; decide)
      (fun h => absurd hmd' h) rfl (Nat.le_refl _) rfl rfl
      (fun b h1 h2 h3 => by
        have hbid : b ≠ bid := fun e => by subst e; rw [hin] at h3; cases h3
        exact hfr2 b h1 h2 hbid) (htf hh.lf.2.2) rfl
      (by obtain ⟨blk, hb, hk, hp⟩ := hblk; exact IfMsgC.of_lit hrd hin hb hk hp hcs)
    refine hK.1 s' _ _ _ hh' (fun hs => ?_)
    have := hn hs
    rw [hc0.ifMeas_eq', hm] at this
    rw [hc'.ifMeas_eq', hmd']
    have hmb := fun a b c => dx_meas_bad' a b c 16204 rv.left rv.have_ rv.bits ⟨by decide, by decide⟩
    rw [(hmb _ _ _).1]
    have := (hmb 0 0 0).2
    omega
  rintro s2 ⟨hc2, hm2, ho2, hle2⟩
  have hc1pos : 1 ≤ sf.offset.toNat - (rv.out - rv.left) := by omega
  obtain ⟨wb, wblk, hwin, hwb, hwst, hwown, hwsz, hHS, hNS, hHN, hinit⟩ : ∃ wb wblk, sf.window = .ptr wb 0 ∧
      m.blocks wb = some wblk ∧ wb ≠ ctx.iw.stBid ∧
      wb ∈ ctx.iw.ownedList ∧ sf.wsize.toNat ≤ wblk.size ∧ sf.whave.toNat ≤ sf.wsize.toNat ∧
      sf.wnext.toNat < sf.wsize.toNat ∧ (sf.whave.toNat < sf.wsize.toNat → sf.wnext.toNat = sf.whave.toNat) ∧
      ∀ j < sf.whave.toNat, ∃ u : UInt8, wblk.bytes j = .byte u := by
    rcases hwf with h | h
    · omega
    · exact h
  have hpos : 0 < rv.left := Nat.pos_of_ne_zero hnz
  have hA : 0 < ctx.availOut0 := by omega
  have hwout : ∀ ob oo, ctx.nextOut0 = .ptr ob oo → wb ≠ ob := by
    intro ob oo hno he
    subst he
    have hpb : PtrBlock ctx.nextOut0 = some wb := by rw [hno]; rfl
    exact (ctx.out_foreign hA wb hpb).1 hwown
  have hszl := wblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have h00 : (0 : Int64).toInt = 0 := rfl
  -- `if (copy > state->wnext) { copy -= state->wnext; from = window + (wsize - copy); } else from = window + (wnext - copy);`
  refine if_seq1 (fun s3 => ∃ (c2 idx : Nat), IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 c2), from_ := .ptr wb (Int64.ofInt ((0 : Int64).toInt + (idx : Int))) } sf sv s3 ∧
      s3.mem = m ∧ s3.os = os ∧ 1 ≤ c2 ∧ idx + c2 ≤ sf.whave.toNat) (fun _ => rfl) (fun _ => rfl)
    (dx_vc_copy_gt_st (fld := "wnext") (off := 80) (E := some (dxFromWin "wnext")) hc2 rfl (by omega)
      (dx_fl_u32 ctx "wnext" 80 (by zlib_schema_field_tac))
      (dx_rd_u32_at hc2.state_at (get := fun sf => sf.wnext) (by simp [ifFieldTable]))
      (fun hgt => ?_) (fun hle3 => ?_)) ?_
  · rcases s2 with ⟨r2, st2, m2, os2⟩
    dsimp only at hm2 ho2
    subst m2 os2
    have hrX := hc2.regs_eq
    have hsX := hc2.stack_eq
    dsimp only at hrX hsX
    subst r2 st2
    rw [vcStmtGen_block_cons_mk]
    refine if_seq1 (fun s' => IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32
        (sf.offset.toNat - (rv.out - rv.left) - sf.wnext.toNat)) } sf sv s' ∧ s'.mem = m ∧ s'.os = os)
      (fun _ => rfl) (fun _ => rfl)
      (dx_vc_copy_subEq_st hc2 rfl (by omega) (by omega) (dx_fl_u32 ctx "wnext" 80 (by zlib_schema_field_tac))
        (dx_rd_u32_at hc2.state_at (get := fun sf => sf.wnext) (by simp [ifFieldTable]))
        (fun s' a b c => ⟨a, b, c⟩)) ?_
    rintro s3 ⟨hc3, hm3, ho3⟩
    rcases s3 with ⟨r3, st3, m3, os3⟩
    dsimp only at hm3 ho3
    subst m3 os3
    have hrX := hc3.regs_eq
    have hsX := hc3.stack_eq
    dsimp only at hrX hsX
    subst r3 st3
    rw [vcStmtListGen_singleton_mk]
    have hHW : sf.whave.toNat = sf.wsize.toNat := by
      rcases Nat.lt_or_ge sf.whave.toNat sf.wsize.toNat with h | h
      · have := hHN h; omega
      · omega
    refine dx_vc_from_win (fld := "wsize") (off := 72) hc3 rfl (by omega)
      (dx_fl_u32 ctx "wsize" 72 (by zlib_schema_field_tac))
      (dx_rd_u32_at hc3.state_at (get := fun sf => sf.wsize) (by simp [ifFieldTable])) hwin hwb (by omega)
      (fun s' hc' hm' ho' => ?_)
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hc'.regs_eq]; try simp [mkIfRegs]) (by rw [hc'.stack_eq]; try rfl)]
    exact ⟨_, _, hc', hm', ho', by omega, by omega⟩
  · rcases s2 with ⟨r2, st2, m2, os2⟩
    dsimp only at hm2 ho2
    subst m2 os2
    have hrX := hc2.regs_eq
    have hsX := hc2.stack_eq
    dsimp only at hrX hsX
    subst r2 st2
    have hNH : sf.wnext.toNat ≤ sf.whave.toNat := by
      rcases Nat.lt_or_ge sf.whave.toNat sf.wsize.toNat with h | h
      · have := hHN h; omega
      · omega
    refine dx_vc_from_win (fld := "wnext") (off := 80) hc2 rfl hle3
      (dx_fl_u32 ctx "wnext" 80 (by zlib_schema_field_tac))
      (dx_rd_u32_at hc2.state_at (get := fun sf => sf.wnext) (by simp [ifFieldTable])) hwin hwb (by omega)
      (fun s' hc' hm' ho' => ⟨_, _, hc', hm', ho', hc1pos, by omega⟩)
  rintro s3 ⟨c2, idx, hc3, hm3, ho3, hc21, hidx⟩
  have hidx' : (Int64.ofInt ((0 : Int64).toInt + (idx : Int))).toInt = idx := by
    rw [h00, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by omega)
  have hrdW : ∀ C, C ≤ c2 → Readable m (.ptr wb (Int64.ofInt ((0 : Int64).toInt + (idx : Int)))) C := by
    intro C hC
    refine ⟨wb, _, wblk, rfl, hwb, inBounds_iff.mpr ⟨by rw [hidx']; omega, by rw [hidx']; omega⟩, fun i hi => ?_⟩
    have := hinit (idx + i) (by omega)
    rw [hidx']; simpa using this
  rcases s3 with ⟨r3, st3, m3, os3⟩
  dsimp only at hm3 ho3
  subst m3 os3
  have hrX := hc3.regs_eq
  have hsX := hc3.stack_eq
  dsimp only at hrX hsX
  subst r3 st3
  rw [vcStmtListGen_singleton_mk]
  have hc32 : c2 < 2 ^ 32 := by omega
  refine dx_vc_copy_gt_st (fld := "length") (off := 108) (E := none) hc3 rfl hc32 (dx_fl_length ctx)
    (dx_rd_u32_at hc3.state_at (get := fun sf => sf.length) (by simp [ifFieldTable])) (fun hgt => ?_) (fun hle4 => ?_)
  · refine dx_vc_copy_set_st hc3 (dx_fl_length ctx)
      (dx_rd_u32_at hc3.state_at (get := fun sf => sf.length) (by simp [ifFieldTable])) (fun s' hc' hm' ho' => ?_)
    show k.normal (s'.exitBlock _ _)
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hc'.regs_eq]; try simp [mkIfRegs]) (by rw [hc'.stack_eq]; try rfl)]
    exact hpost _ _ s' hc' hm' ho' c1 (Nat.le_refl _)
      (Or.inl ⟨wb, _, rfl, hwst, hwout, hrdW _ (by omega)⟩)
  · show k.normal (SymState.exitBlock _ _ _)
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc3.regs_eq]; try simp [mkIfRegs]) (by rw [hc3.stack_eq]; try rfl)]
    exact hpost _ _ _ hc3 rfl rfl hc21 hle4 (Or.inl ⟨wb, _, rfl, hwst, hwout, hrdW _ (Nat.le_refl _)⟩)

end Zlib.Proof.InflateMain.Dx
