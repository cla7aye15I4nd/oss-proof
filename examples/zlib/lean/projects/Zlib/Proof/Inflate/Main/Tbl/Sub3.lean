import Zlib.Proof.Inflate.Main.Tbl.Sub2
import Zlib.Proof.Infback.Modes.Len.Len20

/-!
# `Zlib.Proof.InflateMainTblSub3` — `if ((unsigned)(last.bits + here.bits) <= bits) break;`,
`DROPBITS(last.bits);`, `state->back += last.bits;`
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (infStatePtrTy CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlSubBreak : AnnStmt :=
  .ifStmt (.binary .le (.cast (.int .u32)
      (.paren (.binary .add (.member (.var "last") "bits") (.member (.var "here") "bits")))) (.var "bits"))
    .breakStmt none

theorem tl_vc_sub_break {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv lv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv) (hlast : sv.last = some lv)
    (hbrk : lv.bits.toNat + cv.bits.toNat ≤ rv.bits → k.onBreak s)
    (hnorm : rv.bits < lv.bits.toNat + cv.bits.toNat → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlSubBreak := by
  have hb56 := hc.bits_le
  obtain ⟨_, ⟨_, hcv⟩, ⟨_, hlcv⟩⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  obtain ⟨_, hl1, _⟩ := hlcv lv hlast
  have hb1 : cv.bits.toNat < 256 := cv.bits.isLt
  have hb2 : lv.bits.toNat < 256 := lv.bits.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlSubBreak
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine tl_read_last hc (tl_fl_code ctx).2.1 hl1 (fun _ hp => by cases hp) ?_
  try dsimp only
  refine tl_read_here hc (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  try dsimp only
  refine Zlib.Proof.Infback.vcBinary_add_u8_u8 _ _ ?_
  refine Zlib.Proof.Infback.ib_cast_i32_u32 _ (by show lv.bits.toNat + cv.bits.toNat < 2 ^ 31; omega) ?_
  rw [vcExprR_var_mk]
  have hlu_b : (mkIfRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_le_u32_u32]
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

/-- `DROPBITS(last.bits);` -/
def tlDropLast : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren (.member (.var "last") "bits"))),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren (.member (.var "last") "bits")))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

theorem tl_vc_drop_last {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.last = some cv)
    (hn_le : cv.bits.toNat ≤ rv.bits)
    (hk : ∀ s',
      IfCore ctx { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlDropLast := by
  obtain ⟨_, _, ⟨_, hcv⟩⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  have hnbv : valIntNum IntKind.u8 cv.bits = (cv.bits.toNat : Int) := rfl
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hn_lt64 : cv.bits.toNat < 64 := by have := hc.bits_le; omega
  have hn_lt32 : cv.bits.toNat < 2 ^ 32 := by omega
  unfold tlDropLast
  refine Zlib.Proof.Infback.vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [hlu_h]
  dsimp only
  refine tl_read_last hc (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  rw [hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  erw [Zlib.Proof.Infback.vcBinary_shr_u64 _ IntKind.u8 cv.bits]
  rw [hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (cv.bits.toNat : Int) < 64; omega⟩, ?_⟩
  rw [bv64_shr_eq hc.hold_lt, Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ cv.bits.toNat }
  have hset_h : (mkIfRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ cv.bits.toNat))) (.int .u64) =
      mkIfRegs ctx rv1 := rfl
  rw [hset_h]
  have hc1 : IfCore ctx rv1 sf sv { regs := mkIfRegs ctx rv1, stack := ctx.stkEnv, mem := m, os := os } :=
    hc.with_regs rv1 hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le (div_pow_lt64 hc.hold_lt)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIfRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_paren_mk]
  refine tl_read_last hc1 (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  rw [hlu_b1]
  have hcast_n : vcCast m (.int .u32) (.int .u8 cv.bits) =
      fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits cv.bits.toNat)) (.int .u32) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
    rw [hnbv, BitVec.ofInt_natCast]
  rw [hcast_n]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hsub_eq : BitVec.ofNat IntKind.u32.bits rv.bits - BitVec.ofNat IntKind.u32.bits cv.bits.toNat =
      BitVec.ofNat IntKind.u32.bits (rv.bits - cv.bits.toNat) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 rv.bits - BitVec.ofNat 32 cv.bits.toNat).toNat =
      (BitVec.ofNat 32 (rv.bits - cv.bits.toNat)).toNat
    rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32]; exact hn_le),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_eq, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ cv.bits.toNat, bits := rv.bits - cv.bits.toNat }
  have hset_b : (mkIfRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - cv.bits.toNat))) (.int .u32) =
      mkIfRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) (div_pow_lt64 hc.hold_lt)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl⟩

def tlBackAddU8 (b : BitVec 32) (w : BitVec 8) : BitVec 32 :=
  BitVec.ofInt 32 b.toInt + BitVec.ofInt 32 (w.toNat : Int)

theorem tlBackAddU8_toInt {b : BitVec 32} {w : BitVec 8} (h0 : 0 ≤ b.toInt)
    (hlt : b.toInt + w.toNat < 2 ^ 31) : (tlBackAddU8 b w).toInt = b.toInt + w.toNat := by
  have hbl := b.isLt
  have hwl := w.isLt
  have hbn : b.toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢; split at h0 <;> simp_all <;> omega
  have hsum : (tlBackAddU8 b w).toNat = b.toNat + w.toNat := by
    unfold tlBackAddU8
    rw [BitVec.toNat_add, hbn, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_cond, hsum, hbn]
  split <;> omega

theorem tl_vcBinary_add_i32_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.i32.bits) (b : BitVec IntKind.u8.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .u8 b) (.int .u8) K =
      ((vcIntBinOp .add .i32 a .u8 b).1 ∧
        K (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 a) +
          BitVec.ofInt IntKind.i32.bits (valIntNum .u8 b))) (.int .i32)) := rfl

/-- `state->back += last.bits;` -/
theorem tl_vc_back_add_last {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.last = some cv)
    (hB0 : 0 ≤ sf.back.toInt) (hB : sf.back.toInt + cv.bits.toNat < 2 ^ 31)
    (hk : ∀ s', IfCore ctx rv { sf with back := tlBackAddU8 sf.back cv.bits } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "state") "back") (.member (.var "last") "bits"))) := by
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "back" = some (8316, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "back" = some _)
  have hold : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 8316) (.int .i32) =
      some (.int .i32 sf.back) := hc.state_at (8316, 4, .int .i32, fun sf => .int .i32 sf.back) (by simp [ifFieldTable])
  obtain ⟨_, _, ⟨_, hcv⟩⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL
  unfold vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy]
  refine tl_read_last hc0 (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((8316 : Nat) : Int)) = Int64.ofNat 8316 := rfl
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  rw [h0]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only at hold
  rw [hold]
  dsimp only
  erw [tl_vcBinary_add_i32_u8]
  have hbl := cv.bits.isLt
  have hv1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 sf.back)) = sf.back.toInt := by
    show (BitVec.ofInt 32 sf.back.toInt).toInt = sf.back.toInt
    rw [BitVec.ofInt_toInt]
  have hv2 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .u8 cv.bits)) = (cv.bits.toNat : Int) := by
    show (BitVec.ofInt 32 (cv.bits.toNat : Int)).toInt = _
    rw [BitVec.toInt_ofInt]
    have : (cv.bits.toNat : Int) < 256 := by omega
    simp only [Int.bmod]
    have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
    rw [h32]
    have hx : (cv.bits.toNat : Int) % 4294967296 = (cv.bits.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hx]; split <;> omega
  refine ⟨fun _ => ?_, ?_⟩
  · show IntKind.i32.inRange (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 sf.back)) +
      valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .u8 cv.bits))) = true
    rw [hv1, hv2]
    have hbt := BitVec.le_toInt sf.back
    unfold IntKind.inRange
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> (simp [IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed]; omega)
  have hsum : BitVec.ofInt IntKind.i32.bits (valIntNum .i32 sf.back) +
      BitVec.ofInt IntKind.i32.bits (valIntNum .u8 cv.bits) = tlBackAddU8 sf.back cv.bits := rfl
  rw [hsum, vcCast_i32_id]
  have hsz4 : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have hal4 : alignofTy ctx.prog.tags (.int .i32) = 4 := alignofTy_int _ _
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta 8316 (.int .i32)
    (.int .i32 (tlBackAddU8 sf.back cv.bits))
    (by rw [hsz4]; decide) (by rw [hal4]; decide) (by rw [hal4]) rfl ⟨_, rfl⟩
  rw [hsz4] at hmut
  have hsa := IfStateAt.write1 (sf' := { sf with back := tlBackAddU8 sf.back cv.bits }) (off := 8316) (sz := 4) hc.state_at hmeta hmut hrd
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc.step_st_mut hmut hsa
  refine ⟨⟨_, rfl⟩, ?_⟩
  erw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut

end Zlib.Proof.InflateMain.Tbl
