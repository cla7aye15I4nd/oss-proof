import Zlib.Proof.Inflate.Main.Tbl.Rep4

/-!
# `Zlib.Proof.InflateMainTblArmA` — CODELENS repeat arms 17 / 18

`{ NEEDBITS(here.bits + k); DROPBITS(here.bits); len = 0; copy = base + BITS(k); DROPBITS(k); }`
with `(k, base) ∈ {(3, 3), (7, 11)}` (port of `InfbackModesTable27.rep_arm1718`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlHereBitsOf (ctx : IfCtx) (s : SymState) : Nat :=
  match Sem.readVal ctx.prog.tags s.mem ctx.hereBid 1 (.int .u8) with
  | some (.int _ b) => b.toNat
  | _ => 0

/-- `(here.bits + k)`. -/
theorem tl_here_bits_plus {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {cv : CodeVal} {kb : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv) (hk : kb < 2 ^ 15)
    (hK : K (.int .i32 (BitVec.ofNat 32 (cv.bits.toNat + kb))) (.int .i32) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.paren (.binary .add (.member (.var "here") "bits") (.lit kb))) K := by
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine tl_read_here hc (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  exact Zlib.Proof.Infback.vcBinary_add_u8_lit _ kb hk hK

/-- `copy = rhs;` -/
theorem tl_vc_set_copy {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {bv : BitVec IntKind.u32.bits}
    (hc : IfCore ctx rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      "hold" ∉ mv → K (.int .u32 bv) (.int .u32) s mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh rhs K)
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 bv } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine he _ _ _ (by simp) ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hb1 : bv1 = bv := by first | exact hbv1 | exact hbv1.symm
  rw [hb1]
  dsimp only
  have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 bv) (.int .u32) =
      mkIfRegs ctx { rv with copy := .int .u32 bv } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- `len = 0;` -/
theorem tl_vc_set_len0 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx { rv with len := .int .u32 (BitVec.ofNat 32 0) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "len") (.lit 0))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [hlu, vcDiscardAssignVarCont_some]
  rw [vcExprR_lit_mk]
  refine ⟨by simp, by first | rfl | trivial, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨by first | rfl | trivial, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIfRegs ctx rv).set "len" (.int .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) (.int .u32) =
      mkIfRegs ctx { rv with len := .int .u32 (BitVec.ofNat 32 0) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty (Or.inl ⟨_, rfl⟩) hc.from_ty hc.copy_ty
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

def tlNeedHere (ctx : IfCtx) (strict : Bool) (kb : Nat) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop
        (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.paren (.binary .add (.member (.var "here") "bits") (.lit kb))))))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInv2 ctx strict (fun s => tlHereBitsOf ctx s + kb)) ifNeedbitsMeas ])
    (.lit 0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def tlDropLit (kb : Nat) : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren (.lit kb))),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren (.lit kb)))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def tlArm1718 (ctx : IfCtx) (strict : Bool) (kb base : Nat) : AnnStmt :=
  .block [tlNeedHere ctx strict kb, tlDropHere,
    .expr (.assign .eq (.var "len") (.lit 0)),
    .expr (.assign .eq (.var "copy") (.binary .add (.lit base) (ifBitsE (.lit kb)))),
    tlDropLit kb]

theorem tl_arm1718 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {kb base : Nat}
    (hkb : (kb = 3 ∧ base = 3) ∨ (kb = 7 ∧ base = 11))
    {rv rv1 : IfRegs} {sf : IfFields} {sv sv1 : IfStkVals} {s s1 : SymState} {cv : CodeVal}
    {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198)
    (hc1 : IfCore ctx rv1 sf sv1 s1) (hhere : sv1.here = some cv) (hag : NbAgree rv rv1)
    (hhv : rv1.have_ ≤ rv.have_) (hblk : ∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s.mem.blocks b)
    (hbits15 : cv.bits.toNat ≤ 15)
    (hk : ∀ rv2 sv2 s2 (c L : Nat), IfHead ctx rv2 sf sv2 s2 → rv2.copy = .int .u32 (BitVec.ofNat 32 c) →
      rv2.len = .int .u32 (BitVec.ofNat 32 L) → L ≤ 15 → 3 ≤ c → c ≤ 138 →
      ifMeas ctx s2 ≤ ifMeas ctx s → k.normal s2)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s1
      (tlArm1718 ctx strict kb base) := by
  have hkb7 : kb ≤ 7 := by omega
  have hbase : base + 2 ^ kb ≤ 139 := by rcases hkb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hbase3 : 3 ≤ base := by omega
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by rw [hmode]; decide
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc1.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  have hexit : ∀ (s' : SymState) rv' sf' sv', IfCore ctx rv' sf' sv' s' →
      s'.exitBlock (mkIfRegs ctx rv1).length ctx.stkEnv.length = s' := fun s' _ _ _ hc' =>
    Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
      (by rw [hc'.stack_eq])
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv1 := hc1.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc1.stack_eq
  subst hregs0 hstk0
  have hhb : tlHereBitsOf ctx { regs := mkIfRegs ctx rv1, stack := ctx.stkEnv, mem := m, os := os } =
      cv.bits.toNat := by
    unfold tlHereBitsOf; erw [hr1]; rfl
  unfold tlArm1718 tlNeedHere
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vc_needbits2 (nValFn := fun s => tlHereBitsOf ctx s + kb) (ik := .i32)
    (nbv := BitVec.ofNat 32 (cv.bits.toNat + kb)) hc1
    (by show tlHereBitsOf ctx _ + kb ≤ 32; rw [hhb]; omega)
    (by show _ = ((tlHereBitsOf ctx _ + kb : Nat) : Int); rw [hhb];
        exact Zlib.Proof.Infback.ib_i32_ofNat_num _ (by omega))
    (fun rv1' s1' K hc1' _ _ hK => tl_here_bits_plus hc1' hhere (by omega) hK)
    (fun rv' s' hc' h0 _ hag' hm' _ => ⟨rfl, ?_⟩) (fun rv2 s2 hc2 hlo hhi hag2 hhv2 hm2 ho2 => ?_)
  · dsimp only
    rw [hexit s' _ _ _ hc']
    refine hg _ (tl_leave_here hh hmr hc' h0 (tl_nb_trans hag hag') (fun b hb => ?_))
    rw [hm']; exact hblk b hb
  change tlHereBitsOf ctx _ + kb ≤ rv2.bits at hlo
  rw [hhb] at hlo
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hm2 ho2
  subst hr2 hs2
  have hm2' := hm2.symm
  have ho2' := ho2.symm
  subst hm2' ho2'
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_drop_here hc2 hhere (by omega) (fun s3 hc3 hm3 ho3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  have hr3 := hc3.regs_eq
  have hs3 := hc3.stack_eq
  simp only at hr3 hs3 hm3 ho3
  subst hr3 hs3 hm3 ho3
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_set_len0 hc3 (fun s4 hc4 hm4 ho4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  have hr4 := hc4.regs_eq
  have hs4 := hc4.stack_eq
  simp only at hr4 hs4 hm4 ho4
  subst hr4 hs4 hm4 ho4
  dsimp only
  rw [vcStmtListGen_cons_mk]
  have hh3 : rv2.hold / 2 ^ cv.bits.toNat < 2 ^ 64 := div_pow_lt64 hc2.hold_lt
  have hx : (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ kb < 2 ^ kb := Nat.mod_lt _ (Nat.two_pow_pos kb)
  have hx32 : (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ kb < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  refine tl_vc_set_copy (bv := BitVec.ofNat 32 (base + (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ kb)) hc4 (fun K mv mh hmv hK => ?_) (fun s5 hc5 hm5 ho5 => ?_)
  · rw [vcExprR_binary_mk, vcExprR_lit_mk]
    try dsimp only
    unfold ifBitsE
    refine vc_bits_reg (ctx := ctx) (n := kb) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits (kb : Int))
      rfl hh3 (by omega) (Zlib.Proof.Infback.ib_i32_ofInt_nat_num kb (by omega)) hmv
      (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
    exact Zlib.Proof.Infback.vcBinary_add_lit_u32 base _ (by omega) hx32 hK
  rcases s5 with ⟨r5, st5, m5, os5⟩
  have hr5 := hc5.regs_eq
  have hs5 := hc5.stack_eq
  simp only at hr5 hs5 hm5 ho5
  subst hr5 hs5 hm5 ho5
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits (kb : Int)) (n := kb) hc5
    (by dsimp only; omega) (Zlib.Proof.Infback.ib_i32_ofInt_nat_num kb (by omega))
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s6 hc6 hm6 ho6 => ?_)
  dsimp only
  rw [hexit s6 _ _ _ hc6]
  have hag6 := tl_nb_trans hag hag2
  have hh6 := tl_head_regs hh hmr hc6 (fun b hb => by rw [hm6]; exact hblk b hb) hag6.1
    hag6.2.2.2.2.1 (by dsimp only; omega) hag6.2.2.2.2.2.2.1
  refine hk _ _ _ (base + (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ kb) 0 hh6 rfl rfl (by decide)
    (by omega) (by omega) ?_
  rw [hc6.ifMeas_eq', hh.core.ifMeas_eq']
  dsimp only
  rw [hag6.2.2.2.2.2.2.1]
  exact tl_meas_mono (by have := hag6.2.2.2.2.2.2.2.2; omega)

end Zlib.Proof.InflateMain.Tbl
