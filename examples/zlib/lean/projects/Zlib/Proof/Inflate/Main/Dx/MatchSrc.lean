import Zlib.Proof.Inflate.Main.Dx.MatchMid
import Zlib.Proof.Inflate.Main.Head.CheckUpd
import Zlib.Proof.Infback.Modes.Stored

/-!
# `Zlib.Proof.InflateMainDxMatchSrc` — MATCH item 162: the output branch

`dx_src_of_win`: `DxMatchSrcVC` from `DxMatchWinVC` (the window branch only:
`copy = state->offset - copy; if (copy > state->whave) { if (state->sane) { …; BAD; break; } } …`).
The guard `state->offset > copy` and the output branch `from = put - state->offset;
copy = state->length;` are proved here (the source lies `offset ≤ out - left` bytes behind `put`,
inside the prefix written in this call, readable by `IfOutBuf`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Len

set_option maxRecDepth 200000

def dxWinBlk : CStmt :=
  match dxMatchItem 162 with
  | .ifStmt _ b _ => b
  | _ => .nop

def dxSrcCond : CExpr := .binary .gt (.arrow (.var "state") "offset") (.var "copy")
def dxFromOut : AnnStmt :=
  .expr (.assign .eq (.var "from") (.binary .sub (.var "put") (.arrow (.var "state") "offset")))
def dxCopyLen : AnnStmt := .expr (.assign .eq (.var "copy") (.arrow (.var "state") "length"))

theorem dx_item162 : dxMatchItem 162 =
    .ifStmt dxSrcCond dxWinBlk (some (AnnStmt.erase (.block [dxFromOut, dxCopyLen]))) := rfl

/-- **Open** (narrowed): the window branch of item 162. -/
def DxMatchWinVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ W : AnnStmt, W.erase = dxWinBlk ∧ (∀ lbl, AnnStmt.annHasLabel lbl W = false) ∧
  ∀ (n : Nat) (kp k : ContPost) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState),
    IfStepK ctx strict n kp → (∀ s', kp.onBreak s' → k.onBreak s') →
    IfHead ctx rv sf sv s → sf.mode.toNat = 16204 → rv.left ≠ 0 → (strict = true → ifMeas ctx s ≤ n) →
    rv.copy = .int .u32 (BitVec.ofNat 32 (rv.out - rv.left)) → rv.out - rv.left < sf.offset.toNat →
    (∀ (C : Nat) (F : Val) (s' : SymState),
      IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 C), from_ := F } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → 1 ≤ C → C ≤ sf.length.toNat → DxSrcOK ctx F rv.put s.mem C →
      k.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s W

/-- `from = put - state->offset;` with `put = ob + po` and `off ≤ po`. -/
theorem dx_vc_from_out {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {ob : BlockId} {po : Int64} {blk : Block}
    (hc : IfCore ctx rv sf sv s) (hput : rv.put = .ptr ob po) (hb : s.mem.blocks ob = some blk)
    (h0 : 0 ≤ po.toInt - sf.offset.toNat) (h1 : po.toInt ≤ blk.size)
    (hk : ∀ s', IfCore ctx { rv with from_ := .ptr ob (Int64.ofInt (po.toInt + -(sf.offset.toNat : Int))) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s dxFromOut := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  dsimp only at hb
  unfold dxFromOut
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_fr : (mkIfRegs ctx rv).lookup "from" = some (rv.from_, .ptr (.int .u8)) := rfl
  rw [hlu_fr, vcDiscardAssignVarCont_some]
  have hlu_put : (mkIfRegs ctx rv).lookup "put" = some (.ptr ob po, .ptr (.int .u8)) := by
    show some (rv.put, _) = _; rw [hput]
  rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_put, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine if_read_state_u32 hc0 (dx_fl_offset ctx) (dx_rd_offset hc0.state_at) (by simp) rfl ?_
  try dsimp only [CTy.decay]
  erw [hd_vcBinary_ptr_sub_int]
  have hoff := sf.offset.isLt
  have hpa : Sem.applyBinary zlibPointerConfig ctx.prog.tags m .sub (.ptr ob po) (.ptr (.int .u8))
      (.int .u32 sf.offset) (.int .u32) =
      some (.ptr ob (Int64.ofInt (po.toInt + -(sf.offset.toNat : Int))), .ptr (.int .u8)) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
    have hv : Sem.valAsInt? (.int .u32 sf.offset) = some (.u32, (sf.offset.toNat : Int)) := by
      simp [Sem.valAsInt?, IntKind.signed]; rfl
    rw [hv]
    dsimp only
    rw [hd_evalPtrAdd_u8 (sizeofTy_int _ _) hb (by omega) (by omega)]
    rfl
  erw [hpa]
  dsimp only
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_fr, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  rw [vcCast_ptrTy_id _ _ _ (Or.inr ⟨_, _, rfl⟩)]
  refine ⟨rfl, Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  have hset : (mkIfRegs ctx rv).set "from" (.ptr ob (Int64.ofInt (po.toInt + -(sf.offset.toNat : Int))))
      (.ptr (.int .u8)) =
      mkIfRegs ctx { rv with from_ := .ptr ob (Int64.ofInt (po.toInt + -(sf.offset.toNat : Int))) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty (Or.inl (Or.inr ⟨_, _, rfl⟩)) hc.copy_ty
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- `copy = state->length;` -/
theorem dx_vc_copy_len {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 sf.length.toNat) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s dxCopyLen := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold dxCopyLen
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine if_read_state_u32 hc0 (dx_fl_length ctx) (dx_rd_length hc0.state_at) (by simp) rfl ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hset' : BitVec.ofNat 32 sf.length.toNat = bv1 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; first | exact hbv1.symm | exact hbv1
  rw [← hset']
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

theorem dx_src_of_win {ctx : IfCtx} {strict : Bool} (hw : DxMatchWinVC ctx strict) : DxMatchSrcVC ctx strict := by
  obtain ⟨W, hWe, hWl, hWv⟩ := hw
  refine ⟨.ifStmt dxSrcCond W (some (.block [dxFromOut, dxCopyLen])), ?_, fun lbl => ?_, ?_⟩
  · rw [dx_item162]; show CStmt.ifStmt dxSrcCond W.erase _ = _; rw [hWe]
  · show (AnnStmt.annHasLabel lbl W || AnnStmt.annHasLabel lbl (.block [dxFromOut, dxCopyLen])) = false
    rw [hWl lbl]; rfl
  intro n kp k rv sf sv s hK hbrk hh hm hnz hn hcopy hpost
  have hc := hh.core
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
  have hnb : sf.mode.toNat ≠ M_BAD := by rw [hm]; decide
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      rw [hm] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hc.out_le hge
  have hle := hc.left_le
  have h32 := hc.out_lt
  have hoc : (BitVec.ofNat IntKind.u32.bits (rv.out - rv.left)).toNat = rv.out - rv.left := by
    change (BitVec.ofNat 32 (rv.out - rv.left)).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_some_mk]
  unfold dxSrcCond
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc0 (dx_fl_offset ctx) (dx_rd_offset hc0.state_at) (by simp) rfl ?_
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  erw [hoc]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hgt => ?_, fun hng => ?_⟩
  · have hlt : rv.out - rv.left < sf.offset.toNat := by
      refine Classical.byContradiction fun hcon => ?_
      apply hgt; simp [Sem.cmpOrd, IntKind.bits]; omega
    exact hWv n kp k rv sf sv _ hK hbrk hh hm hnz hn hcopy hlt hpost
  · have hle' : sf.offset.toNat ≤ rv.out - rv.left := by
      refine Classical.byContradiction fun hcon => ?_
      apply hng; simp [Sem.cmpOrd, IntKind.bits]; omega
    have hpos : 0 < rv.left := Nat.pos_of_ne_zero hnz
    obtain ⟨ob, oo, po, blk, hno, hput, hb, _, hoo0, hsz, hpo, hpo0, hpob⟩ := hc.out_buf.put_bounds hpos
    have hrdO : Readable m ctx.nextOut0 (ctx.availOut0 - rv.left) := by
      rcases hc.out_buf.2.2.2 with h | h
      · omega
      · exact h
    rw [vcStmtGen_block_cons_mk]
    refine if_seq1 (fun s1 => IfCore ctx { rv with from_ := .ptr ob (Int64.ofInt (po.toInt + -(sf.offset.toNat : Int))) }
        sf sv s1 ∧ s1.mem = m ∧ s1.os = os) (fun _ => rfl) (fun _ => rfl)
      (dx_vc_from_out hc0 hput hb (by omega) (by omega) (fun s' h1 h2 h3 => ⟨h1, h2, h3⟩)) ?_
    rintro s1 ⟨hc1, hm1, ho1⟩
    rcases s1 with ⟨r1, st1, m1, os1⟩
    rw [vcStmtListGen_singleton_mk]
    refine dx_vc_copy_len hc1 (fun s' hc' hm' ho' => ?_)
    show k.normal (s'.exitBlock _ _)
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
      (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
    dsimp only at hm1 ho1
    refine hpost sf.length.toNat _ s' hc' (hm'.trans hm1) (ho'.trans ho1) c1 (Nat.le_refl _) (Or.inr ?_)
    refine ⟨ob, po, sf.offset.toNat, hput, rfl, c3, ?_⟩
    rw [hno] at hrdO
    have hr := hd_readable_sub hrdO (k := ctx.availOut0 - rv.left - sf.offset.toNat) (n' := sf.offset.toNat)
      (by omega)
    have he : Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left - sf.offset.toNat : Nat) : Int)) =
        Int64.ofInt (po.toInt + -(sf.offset.toNat : Int)) := by
      congr 1; omega
    rw [he] at hr
    exact hr

end Zlib.Proof.InflateMain.Dx
