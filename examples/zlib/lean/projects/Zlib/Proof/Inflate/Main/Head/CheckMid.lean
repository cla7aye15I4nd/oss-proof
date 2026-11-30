import Zlib.Proof.Inflate.Main.Head.Check
import Zlib.Proof.Inflate.Main.Head.DictRet

/-!
# `Zlib.Proof.InflateMainHeadCheckMid` — the middle of the CHECK block (G17)

`HdMid`: `IfCore` at the register file with the *old* `out`, while the actual `out` register holds
`out − left` (the bytes written in this call). Proved: `out -= left`, `strm->total_out += out`,
`state->total += out`, `out = left`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

/-- Mid-CHECK state: the core invariant holds for `rv` at the register file of `rv`, the actual
register file has `out := o` with `o + left = out`. -/
def HdMid (ctx : IfCtx) (rv : IfRegs) (o : Nat) (sf : IfFields) (sv : IfStkVals) (s : SymState) : Prop :=
  IfCore ctx rv sf sv ⟨mkIfRegs ctx rv, s.stack, s.mem, s.os⟩ ∧
    s.regs = mkIfRegs ctx { rv with out := o } ∧ o + rv.left = rv.out

def hdOutSub : AnnStmt := .expr (.assign .subEq (.var "out") (.var "left"))
def hdTotOut : AnnStmt := .expr (.assign .addEq (.arrow (.var "strm") "total_out") (.var "out"))
def hdTotSt : AnnStmt := .expr (.assign .addEq (.arrow (.var "state") "total") (.var "out"))
def hdOutSet : AnnStmt := .expr (.assign .eq (.var "out") (.var "left"))

def hdChkUpd : AnnStmt := (hdChkMid.drop 3).headD .nop
def hdChkCmp : AnnStmt := (hdChkMid.drop 5).headD .nop

theorem hd_chkMid_eq : hdChkMid = [hdOutSub, hdTotOut, hdTotSt, hdChkUpd, hdOutSet, hdChkCmp] := rfl

/-- `out -= left;` -/
theorem hd_vc_out_sub {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', HdMid ctx rv (rv.out - rv.left) sf sv s' → s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s hdOutSub := by
  have hle := hc.left_le
  have hx32 : rv.out < 2 ^ 32 := by have := hc.out_le; have := hc.out_lt; omega
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu : (mkIfRegs ctx rv).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.out), .int .u32) := rfl
  have hlu_l : (mkIfRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  unfold hdOutSub
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu, vcDiscardAssignVarCont_some,
    vcExprR_var_mk, hlu_l, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hsub := Zlib.Proof.Infback.ib_bv_sub hle hx32
  change k.normal ⟨(mkIfRegs ctx rv).set "out" (.int .u32 (BitVec.ofNat 32 rv.out - BitVec.ofNat 32 rv.left))
    (.int .u32), _, m, os⟩
  rw [hsub]
  exact hk _ ⟨hc, rfl, by omega⟩ rfl rfl

/-- `out = left;` (back to the core invariant). -/
theorem hd_vc_out_set {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hm : HdMid ctx rv o sf sv s)
    (hk : ∀ s', IfCore ctx { rv with out := rv.left } sf sv s' → s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s hdOutSet := by
  obtain ⟨hc, hregs, ho⟩ := hm
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc
  subst hregs
  have hlu : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hlu_l : (mkIfRegs ctx { rv with out := o }).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  unfold hdOutSet
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu, vcDiscardAssignVarCont_some,
    vcExprR_var_mk, hlu_l, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, ?_⟩
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hc' := hc.with_regs { rv with out := rv.left } hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le
    hc.hold_lt hc.in_eq (Nat.le_refl _) (by have := hc.left_le; have := hc.out_le; dsimp only; omega)
    hc.in_buf hc.out_buf
  exact hk _ hc' rfl rfl

theorem hd_vcBinary_add_u64_u32' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.u32.bits) {K : Val → CTy → Prop}
    (hK : K (.int .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 a) +
      BitVec.ofInt IntKind.u64.bits (valIntNum .u32 b))) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 a) (.int .u64) (.int .u32 b) (.int .u32) K :=
  show _ ∧ _ from ⟨fun h => Bool.noConfusion h, hK⟩

/-- Value of `x += out` for a `u64` field holding `t`. -/
abbrev hdAddOut (t : BitVec 64) (o : Nat) : BitVec 64 :=
  BitVec.ofInt IntKind.u64.bits (valIntNum .u64 t) +
    BitVec.ofInt IntKind.u64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits o))

set_option linter.unusedSimpArgs false in
/-- `strm->total_out += out;` -/
theorem hd_vc_tot_out {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hm : HdMid ctx rv o sf sv s) (htot : IfTotals ctx s.mem)
    (hk : ∀ s', HdMid ctx rv o sf sv s' → SetFr ctx s s' → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s hdTotOut := by
  obtain ⟨hc, hregs, ho⟩ := hm
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc
  subst hregs
  obtain ⟨t, hrdt⟩ := htot.2.1
  dsimp only at hrdt
  have hlu_strm : (mkIfRegs ctx { rv with out := o }).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hlu_out : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hfl_to : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "total_out" =
      some (40, hdULongTy) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "total_out" = some _)
  obtain ⟨sblk, hsb, hsp, h0, hsize, hal1⟩ := hc.strm_bounds
  dsimp only at hsb
  unfold hdTotOut
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL
  rw [vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, strmParamTy]
  rw [hfl_to]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcAssignPlaceFinish
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hrdt]
  try dsimp only
  refine hd_vcBinary_add_u64_u32 _ _ ?_
  erw [hd_vcCast_ulong]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho40 : (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int))).toInt = ctx.soff.toInt + 40 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz8 : sizeofTy ctx.prog.tags hdULongTy = 8 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags hdULongTy = 8 := by rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (sizeofTy ctx.prog.tags hdULongTy) = true := by
    rw [inBounds_iff, ho40, hsz8]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (alignofTy ctx.prog.tags hdULongTy) = true := by
    rw [hal8]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho40]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    refine ⟨⟨by omega, by decide⟩, ?_⟩
    have h1 : (sblk.baseAddr.toNat + ctx.soff.toInt.toNat) % 8 = 0 := hal1.2
    have h2 : (ctx.soff.toInt + (40 : Int)).toNat = ctx.soff.toInt.toNat + 40 := by omega
    rw [h2]; omega
  obtain ⟨m3, hwr, hrb, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int))) (ty := hdULongTy)
      (v := .int .u64 (hdAddOut t o)) hsb hsp hin halg rfl ⟨_, rfl⟩
  have htn : (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 40 := by rw [ho40]; omega
  rw [htn, hsz8] at hmut
  erw [hwr]
  try dsimp only
  have hc3 := hc.step_sb_mut hmut (by omega) (by omega) (Or.inl (by omega))
  refine hk ⟨_, stk, m3, os⟩ ⟨hc3, rfl, ho⟩ ⟨fun b _ _ hb _ => hmut.2.1 b hb, ?_, ?_⟩ rfl
  rotate_left
  · intro ht
    obtain ⟨⟨ti, h1⟩, _, hacc⟩ := ht
    refine ⟨⟨ti, ?_⟩, ⟨_, hrb⟩, fun hA => ?_⟩
    rotate_left
    · obtain ⟨⟨a, ha⟩, _, ⟨c, hc'⟩, ⟨d, hd⟩⟩ := hacc hA
      have hbB : ∃ blk, m.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧
          ctx.soff.toInt.toNat + 112 ≤ blk.size := ⟨sblk, hsb, h0, hsize⟩
      have hto3 : ∃ b, readNatField? ctx.prog.tags m3 ctx.strm "z_stream_s" "total_out" = some b := by
        unfold readNatField?
        rw [readField?_strm_eq (fd := ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩)]
        erw [hrb]
        exact ⟨_, rfl⟩
      refine ⟨⟨a, ?_⟩, hto3, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
      · unfold readNatField? at ha ⊢
        rw [ifacc_rf_pres (fld := "total_in") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega)]; exact ha
      · unfold readNatField? at hc' ⊢
        rw [ifacc_rf_pres (fld := "adler") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega)]; exact hc'
      · unfold readIntField? at hd ⊢
        rw [ifacc_rf_pres (fld := "data_type") (by zlib_schema_field_tac) hmut hbB (by dsimp only; omega)]; exact hd
    have ho16 : (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int))).toInt = ctx.soff.toInt + 16 :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [ho16]; omega)
      (by rw [hsz8, ho16]; omega) (Or.inr (by rw [hsz8, ho16]; omega))]
    exact h1
  show readField? ctx.prog.tags m3 ctx.strm _ _ = readField? ctx.prog.tags m ctx.strm _ _
  rw [readField?_strm_eq, readField?_strm_eq]
  have ho48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt = ctx.soff.toInt + 48 :=
    int64_ofInt_toInt (by omega) (by omega)
  try dsimp only
  refine Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [ho48]; omega)
    (by rw [ho48, sizeofTy_ptr]; omega) (Or.inl (by rw [ho48]; omega))

set_option linter.unusedSimpArgs false in
/-- `state->total += out;` -/
theorem hd_vc_tot_st {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hm : HdMid ctx rv o sf sv s)
    (hk : ∀ s', HdMid ctx rv o { sf with total := hdAddOut sf.total o } sv s' → SetFr ctx s s' →
      s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s hdTotSt := by
  obtain ⟨hc, hregs, ho⟩ := hm
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc
  subst hregs
  have hlu_st : (mkIfRegs ctx { rv with out := o }).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hfl_tt : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "total" = some (48, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "total" = some _)
  have hrd_tt : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 48) (.int .u64) =
      some (.int .u64 sf.total) :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))))))))
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold hdTotSt
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL
  rw [vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_tt]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcAssignPlaceFinish
  have h48 : Int64.ofInt ((0 : Int64).toInt + ((48 : Nat) : Int)) = Int64.ofNat 48 := rfl
  rw [h48]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hrd_tt]
  try dsimp only
  refine hd_vcBinary_add_u64_u32' _ _ ?_
  erw [Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m) hc.base.st_meta 48 (.int .u64)
    (.int .u64 (hdAddOut sf.total o)) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl
    ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m ctx.iw.stBid (Int64.ofNat 48) (.int .u64) _ = some m8 at hwr
  erw [hwr]
  try dsimp only
  have hsa8 : IfStateAt ctx m8 { sf with total := hdAddOut sf.total o } :=
    IfStateAt.write1 (sf' := { sf with total := hdAddOut sf.total o }) (off := 48) (sz := 8)
      hc.state_at hc.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc8 := hc.step_st_mut hmut8 hsa8
  exact hk ⟨_, stk, m8, os⟩ ⟨hc8, rfl, ho⟩ (SetFr.of_st (fun b hb => hmut8.2.1 b hb)) rfl

/-- G17 (narrowed): `if ((state->wrap & 4) && out) strm->adler = state->check = UPDATE_CHECK(…);` -/
abbrev HdChkUpdVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (rv : IfRegs) (o : Nat) (sf : IfFields) (sv : IfStkVals) (s : SymState) (k' : ContPost),
    HdMid ctx rv o sf sv s →
    (∀ s' ck, HdMid ctx rv o { sf with check := ck } sv s' → SetFr ctx s s' → k'.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s hdChkUpd

theorem hd_vcBinary_ne_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .u64 a) (.int .u64) (.int .u64 b) (.int .u64) K =
      ((vcIntBinOp .ne .u64 a .u64 b).1 ∧ K (vcIntBinOp .ne .u64 a .u64 b).2.1 (vcIntBinOp .ne .u64 a .u64 b).2.2) :=
  rfl

theorem hd_vcBinary_bitAnd_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      ((vcIntBinOp .bitAnd .i32 a .i32 b).1 ∧
        K (vcIntBinOp .bitAnd .i32 a .i32 b).2.1 (vcIntBinOp .bitAnd .i32 a .i32 b).2.2) :=
  rfl

theorem hd_vcBranch_both {k : IntKind} {v : BitVec k.bits} {Kt Kf : Prop} (ht : Kt) (hf : Kf) :
    vcBranch (.int k v) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => ht, fun _ => hf⟩

def hdChkCmpC : CExpr :=
  .logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 4)))
    (.binary .ne (.paren (.cond (.arrow (.var "state") "flags") (.var "hold") zswapE)) (.arrow (.var "state") "check"))

theorem hd_chkCmp_eq : hdChkCmp = .ifStmt hdChkCmpC (ifBadBlock "incorrect data check") none := rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem hd_chkCmp_eval {ctx : IfCtx} {contracts : ContractEnv} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hc : IfCore ctx rv sf sv s) : CondEval ctx contracts s hdChkCmpC True := by
  intro K hK
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" = some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h40 : Int64.ofInt ((0 : Int64).toInt + (40 : Nat)) = Int64.ofNat 40 := rfl
  have hrd_wr := hc.state_at.rd_wrap
  have hrd_fl := hc.state_at.rd_flags
  have hrd_ck : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) = some (.int .u64 sf.check) :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrdP : ∀ {s : SymState} {mv : List String} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
      {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop},
      isNonAggRvalTy ty = true → (∀ a n, ty.unqual ≠ .array a n) → (∃ blk, s.mem.blocks b = some blk) →
      Sem.readVal ctx.prog.tags s.mem b off ty = some v → K v ty.decay s mv [] →
      vcReadHeapPlace ctx.prog s mv [] b off ty K := by
    intro s mv b off ty v K hna hua hblk hrd hK
    unfold vcReadHeapPlace
    split
    · rename_i a n h; exact absurd h (hua a n)
    · exact ⟨hna, hblk, fun _ h => absurd h List.not_mem_nil, by rw [hrd]; exact hK⟩
  have hua : ∀ (k : IntKind) a n, (CTy.int k).unqual ≠ .array a n := fun _ _ _ h => by cases h
  unfold hdChkCmpC
  rw [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st,
    vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_wr]
  try dsimp only
  rw [h16]
  refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hrd_wr ?_
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [hd_vcBinary_bitAnd_i32]
  refine ⟨trivial, hd_vcBranch_both ?_ (hK _ _ _ _ _ (fun _ => trivial))⟩
  rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st,
    vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_fl]
  try dsimp only
  rw [h28]
  refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hrd_fl (hd_vcBranch_both ?_ ?_)
  · rw [vcExprR_var_mk, hlu_h, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
    rw [hfl_ck]
    try dsimp only
    rw [h40]
    refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hrd_ck ?_
    try dsimp only [CTy.decay]
    erw [hd_vcBinary_ne_u64]
    exact ⟨trivial, hd_vcBranch_both (hK _ _ _ _ _ (fun _ => trivial)) (hK _ _ _ _ _ (fun _ => trivial))⟩
  · unfold zswapE
    simp only [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_h, vcVarCont_some,
      vcExprR_lit_mk, Sem.ofIntCast, CTy.decay, vcBinary_shr_u64_any, vcBinary_shl_u64_any,
      vcBinary_bitAnd_u64_i32, vcBinary_add_u64_u64_any]
    repeat' (first | exact Val.noConfusion | exact List.not_mem_nil | apply And.intro | decide | trivial | exact (fun h => absurd h (by decide)))
    rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
    rw [hfl_ck]
    try dsimp only
    rw [h40]
    refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hrd_ck ?_
    try dsimp only [CTy.decay]
    erw [hd_vcBinary_ne_u64]
    exact ⟨trivial, hd_vcBranch_both (hK _ _ _ _ _ (fun _ => trivial)) (hK _ _ _ _ _ (fun _ => trivial))⟩


/-- The middle of the CHECK block from the `UPDATE_CHECK` statement (`hupd`). -/
theorem hd_chkMid_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hupd : HdChkUpdVC ctx strict contracts) : HdChkMidVC ctx strict contracts := by
  intro n rv rv2 sf sv s s2 k' hh hmode hn hc2 hag hhv hmem hlo hbrk
  have hc := hh.core
  rw [hd_chkMid_eq]
  refine if_seq1 (fun s3 => HdMid ctx rv2 (rv2.out - rv2.left) sf sv s3 ∧ s3.mem = s2.mem) (fun _ => rfl)
    (fun _ => rfl) (hd_vc_out_sub hc2 (fun s' hm hme _ => ⟨hm, hme⟩)) ?_
  rintro s3 ⟨hm3, hme3⟩
  refine if_seq1 (fun s4 => HdMid ctx rv2 (rv2.out - rv2.left) sf sv s4 ∧ SetFr ctx s3 s4) (fun _ => rfl)
    (fun _ => rfl) (hd_vc_tot_out hm3 (hd_tot_of_eq hh.lf.2.2 (hme3.trans hmem)) (fun s' hm hf _ => ⟨hm, hf⟩)) ?_
  rintro s4 ⟨hm4, hf4⟩
  refine if_seq1 (fun s5 => HdMid ctx rv2 (rv2.out - rv2.left)
      { sf with total := hdAddOut sf.total (rv2.out - rv2.left) } sv s5 ∧ SetFr ctx s4 s5) (fun _ => rfl)
    (fun _ => rfl) (hd_vc_tot_st hm4 (fun s' hm hf _ => ⟨hm, hf⟩)) ?_
  rintro s5 ⟨hm5, hf5⟩
  refine if_seq1 (fun s6 => ∃ ck, HdMid ctx rv2 (rv2.out - rv2.left)
      { { sf with total := hdAddOut sf.total (rv2.out - rv2.left) } with check := ck } sv s6 ∧
      SetFr ctx s5 s6) (fun _ => rfl) (fun _ => rfl) (hupd _ _ _ _ _ _ hm5 (fun s' ck hm hf => ⟨ck, hm, hf⟩)) ?_
  rintro s6 ⟨ck, hm6, hf6⟩
  refine if_seq1 (fun s7 => IfCore ctx { rv2 with out := rv2.left }
      { { sf with total := hdAddOut sf.total (rv2.out - rv2.left) } with check := ck } sv s7 ∧ s7.mem = s6.mem)
    (fun _ => rfl) (fun _ => rfl) (hd_vc_out_set hm6 (fun s' hc' hme _ => ⟨hc', hme⟩)) ?_
  rintro s7 ⟨hc7, hme7⟩
  have hfr : SetFr ctx s s7 :=
    (SetFr.of_mem_eq' (hme3.trans hmem)).trans (hf4.trans (hf5.trans (hf6.trans (SetFr.of_mem_eq' hme7))))
  have hw8 := wbits_ge8_of_mode hh.inv hc.state_at ⟨by omega, by omega⟩
  have hinv7 : InflateStateInv ctx.prog.tags ctx.gEnv s7.mem ctx.strm ctx.iw :=
    ifInvStep_holds ctx s.mem s7.mem s.os s7.os sf _ hh.inv hc.state_at hc7.state_at
      ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, Or.inl rfl,
        fun _ => hw8, by dsimp only; omega⟩ hc.base hc7.base hc.frame hc7.frame
  have hho7 : IfHeadOk ctx s7.mem := (IfHeadOk.ofHead hh.headC hh.headFix hh.lf.2.2).of_fr hfr
  rcases s7 with ⟨regs7, stk7, m7, os7⟩
  rw [vcStmtListGen_singleton_mk, hd_chkCmp_eq]
  refine vc_if_bad (P := True) (by decide) hc7 (hd_chkCmp_eval hc7) (fun s' bid hc' hin hrd hblk hfr' htf hcs => ?_)
    (fun _ => ⟨_, ck, hdAddOut sf.total (rv2.out - rv2.left), hc7, hfr, by dsimp only; omega, rfl, rfl, rfl, rfl⟩)
  have hcons : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → ({ rv2 with out := rv2.left } : IfRegs).have_ < ctx.availIn0 := by
    intro hm0 hb0
    have hle0 := hc.in_buf.1
    dsimp only
    rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
    · omega
    · obtain ⟨_, _, hmo⟩ := hh.ghost.noInput hm0 hb0 (by omega)
      have e1 : M_HEAD = 16180 := rfl; have e2 : M_TYPEDO = 16192 := rfl
      rcases hmo with h1 | h1 <;> omega
  obtain ⟨_, hinv'⟩ := hdr_bad_brk (sf := { { sf with total := hdAddOut sf.total (rv2.out - rv2.left) } with check := ck })
    (ifInvStep_holds ctx) hh.lf.2.1 hc7 hinv7
    (by show ifTerminal sf.mode.toNat = false; rw [hmode]; decide) hh.head_eq hho7 hfr' hcons hc' hin hrd hblk (htf hho7.2)
    ((HdOutFr.of_oth hc hfr.1 hfr.2.1).ou hh.lf.1.2.1 hag.2.2.2.2.2.2.1) hcs
  refine hbrk s' ?_ hinv'
  rw [hn, ifMeas_eq hc' hc'.state_at.hd_readNat_mode, ifMeas_eq hc hc.state_at.hd_readNat_mode]
  exact ifMeasOf_lt_of_terminal (by rw [hmode]; decide) (by dsimp only; decide)

end Zlib.Proof.InflateMain
