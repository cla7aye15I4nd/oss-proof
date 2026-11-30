import Zlib.Proof.Inflate.Main.Tbl.ArmB

/-!
# `Zlib.Proof.InflateMainTblArmC` — CODELENS repeat arm 16

`{ NEEDBITS(here.bits + 2); DROPBITS(here.bits); if (state->have == 0) { BAD } ;
   len = (unsigned)(state->lens[state->have - 1]); copy = 3 + BITS(2); DROPBITS(2); }`
(port of `InfbackModesTable29.rep_arm16`). Delivers `tl_arm16 : TlArm16VC … tlArm16`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlHave0Cond : CExpr := .binary .eq (.arrow (.var "state") "have") (.lit 0)

def tlLensPrevE : CExpr :=
  .index (.arrow (.var "state") "lens") (.binary .sub (.arrow (.var "state") "have") (.lit 1))

def tlArm16 (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .block [tlNeedHere ctx strict 2, tlDropHere,
    .ifStmt tlHave0Cond tlRepBad none,
    .expr (.assign .eq (.var "len") tlLensPrevE),
    .expr (.assign .eq (.var "copy") (.binary .add (.lit 3) (ifBitsE (.lit 2)))),
    tlDropLit 2]

theorem tl_erase_arm16 (ctx : IfCtx) (strict : Bool) : (tlArm16 ctx strict).erase = tlArm16Raw := rfl

theorem tl_arm16_nolbl (ctx : IfCtx) (strict : Bool) :
    ∀ lbl, AnnStmt.annHasLabel lbl (tlArm16 ctx strict) = false := fun _ => rfl

/-- `if (state->have == 0) { ...; BAD; break; }` -/
theorem tl_vc_have0 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hbad : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hok : sf.shave.toNat ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt tlHave0Cond tlRepBad none) := by
  have r14 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((156 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hthen : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ tlRepBad := by
    unfold tlRepBad
    rw [vcStmtGen_block_cons_mk]
    refine vc_msg_bad_brkS (by decide) hc (fun s' bid hc' hos hr hs h1 h2 h3 h4 h5 h6 => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr]) (by rw [hs])]
    exact hbad s' bid hc' hos h1 h2 h3 h4 h5 h6
  unfold tlHave0Cond
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => hthen, fun h0 => hok fun hz => h0 ?_⟩
  have hz' : sf.shave = 0 := BitVec.eq_of_toNat_eq (by rw [hz]; rfl)
  rw [hz']
  decide

theorem tl_cast_u16_u32 {m : Mem} (bv : BitVec IntKind.u16.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u32) (.int .u16 bv) K = K (.int .u32 (BitVec.ofNat 32 bv.toNat)) (.int .u32) := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast,
    valIntNum, IntKind.signed]
  rw [BitVec.ofInt_natCast]; rfl

/-- `state->lens[state->have - 1]` -/
theorem tl_lens_prev_expr {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {mv : List String} {v : BitVec 16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s) (h1 : 1 ≤ sf.shave.toNat) (hsh : sf.shave.toNat ≤ 320)
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * (sf.shave.toNat - 1)))
      (.int .u16) = some (.int .u16 v))
    (hmv : "state" ∉ mv)
    (hK : K (.int .u16 v) (.int .u16) s mv []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] tlLensPrevE K := by
  have r14 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((156 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hc.base.st_meta
  have hlt32 := sf.shave.isLt
  rcases s with ⟨regs, stk, m, os⟩
  unfold tlLensPrevE
  rw [vcExprR_index_mk]
  refine tl_read_state_arr hc (tl_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac)) hmv ?_
  try dsimp only [CTy.decay, CTy.unqual]
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 hmv rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_sub_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsub : (sf.shave - BitVec.ofInt 32 (BitVec.ofInt IntKind.i32.bits 1).toInt : BitVec 32) =
      BitVec.ofNat 32 (sf.shave.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have e1 : (BitVec.ofInt 32 (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := by decide
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, e1]
    simp only [Nat.reducePow] at hlt32 ⊢
    omega
  erw [hsub]
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 (sf.shave.toNat - 1))) =
      some (.u32, ((sf.shave.toNat - 1 : Nat) : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 (sf.shave.toNat - 1)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [hv]
  try dsimp only
  have h168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [h168]
  rw [Zlib.Proof.Infback.ib_evalPtrAdd_u16 hstb (by decide)
    (by change 168 + 2 * (sf.shave.toNat - 1) ≤ _; omega)]
  try dsimp only
  have hoff2 : Int64.ofInt ((Int64.ofNat 168).toInt + ((sf.shave.toNat - 1 : Nat) : Int) * 2) =
      Int64.ofNat (168 + 2 * (sf.shave.toNat - 1)) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + ((sf.shave.toNat - 1 : Nat) : Int) * 2 =
        ((168 + 2 * (sf.shave.toNat - 1) : Nat) : Int) by omega]
    exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
  rw [hoff2]
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual]
  refine ⟨rfl, ⟨stblk, hstb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp (List.not_mem_nil), ?_⟩
  rw [hrd]
  exact hK

/-- `len = rhs;` with an `unsigned short` right-hand side. -/
theorem tl_vc_set_len16 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {v : BitVec 16}
    (hc : IfCore ctx rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.int .u16 v) (.int .u16) s mv [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] rhs K)
    (hk : ∀ s', IfCore ctx { rv with len := .int .u32 (BitVec.ofNat 32 v.toNat) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "len") rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine he _ _ (by simp) ?_
  refine ⟨by simp, by first | rfl | decide | simp, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [tl_cast_u16_u32]
  refine ⟨by first | rfl | decide | simp, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hb1 : bv1 = BitVec.ofNat 32 v.toNat := by first | exact hbv1 | exact hbv1.symm
  rw [hb1]
  dsimp only
  have hset : (mkIfRegs ctx rv).set "len" (.int .u32 (BitVec.ofNat 32 v.toNat)) (.int .u32) =
      mkIfRegs ctx { rv with len := .int .u32 (BitVec.ofNat 32 v.toNat) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty (Or.inl ⟨_, rfl⟩) hc.from_ty hc.copy_ty
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

end Zlib.Proof.InflateMain.Tbl
