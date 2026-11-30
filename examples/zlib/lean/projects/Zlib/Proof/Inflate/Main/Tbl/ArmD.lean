import Zlib.Proof.Inflate.Main.Tbl.ArmC

/-!
# `Zlib.Proof.InflateMainTblArmD` — `tl_arm16 : TlArm16VC … (tlArm16 …)`; the closed repeat chain
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

theorem tl_arm16 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} :
    TlArm16VC ctx strict contracts (tlArm16 ctx strict) := by
  intro rv sf sv s rv1 sv1 s1 cv k hh hmode hlt hc1 hhere hag hhv hblk hbits15 hk hbrk hg
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by rw [hmode]; decide
  obtain ⟨_, _, _, b4, b5, _, _, hlens⟩ := tl_cdl_facts hh hmode
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_ne : ctx.iw.stBid ≠ ctx.hereBid := hne_mIn _ (by rw [hstb0]; rfl)
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc1.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  have hexit : ∀ (s' : SymState) rv' sf' sv', IfCore ctx rv' sf' sv' s' →
      s'.exitBlock (mkIfRegs ctx rv1).length ctx.stkEnv.length = s' := fun s' _ _ _ hc' =>
    Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
      (by rw [hc'.stack_eq])
  -- the repeated length, read before any change
  have hlensP : 1 ≤ sf.shave.toNat → ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s1.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * (sf.shave.toNat - 1)))
        (.int .u16) = some (.int .u16 v) ∧ v.toNat ≤ 15 := fun h1 => by
    obtain ⟨v, hv, hv15⟩ := hlens (sf.shave.toNat - 1) (by omega)
    exact ⟨v, (readVal_eq_of_blocks_eq ctx.prog.tags (hblk _ hst_ne) _ _).trans hv, hv15⟩
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv1 := hc1.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc1.stack_eq
  subst hregs0 hstk0
  have hhb : tlHereBitsOf ctx { regs := mkIfRegs ctx rv1, stack := ctx.stkEnv, mem := m, os := os } =
      cv.bits.toNat := by
    unfold tlHereBitsOf; erw [hr1]; rfl
  unfold tlArm16 tlNeedHere
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vc_needbits2 (nValFn := fun s => tlHereBitsOf ctx s + 2) (ik := .i32)
    (nbv := BitVec.ofNat 32 (cv.bits.toNat + 2)) hc1
    (by show tlHereBitsOf ctx _ + 2 ≤ 32; rw [hhb]; omega)
    (by show _ = ((tlHereBitsOf ctx _ + 2 : Nat) : Int); rw [hhb];
        exact Zlib.Proof.Infback.ib_i32_ofNat_num _ (by omega))
    (fun rv1' s1' K hc1' _ _ hK => tl_here_bits_plus hc1' hhere (by omega) hK)
    (fun rv' s' hc' h0 _ hag' hm' _ => ⟨rfl, ?_⟩) (fun rv2 s2 hc2 hlo hhi hag2 hhv2 hm2 ho2 => ?_)
  · dsimp only
    rw [hexit s' _ _ _ hc']
    refine hg _ (tl_leave_here hh hmr hc' h0 (tl_nb_trans hag hag') (fun b hb => ?_))
    rw [hm']; exact hblk b hb
  change tlHereBitsOf ctx _ + 2 ≤ rv2.bits at hlo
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
  have hag3 := tl_nb_trans hag hag2
  have hh3 := tl_head_regs hh hmr hc3 (fun b hb => hblk b hb) hag3.1 hag3.2.2.2.2.1 (by dsimp only; omega)
    hag3.2.2.2.2.2.2.1
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_have0 hc3 (fun s' bid hc' _ _ hbin hrd hblkm hch hcs => ?_) (fun hne => ?_)
  · have hhb' := (tl_bad_head hh3 hmr hc' hch hbin hrd hblkm hcs).1
    show k.onBreak (s'.exitBlock _ _)
    rw [hexit s' _ _ _ hc']
    exact hbrk _ _ _ _ hhb' rfl
  have h1 : 1 ≤ sf.shave.toNat := by omega
  obtain ⟨v, hv, hv15⟩ := hlensP h1
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_set_len16 hc3 (fun K mv hmv hK => tl_lens_prev_expr hc3 h1 (by omega) hv hmv hK)
    (fun s4 hc4 hm4 ho4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  have hr4 := hc4.regs_eq
  have hs4 := hc4.stack_eq
  simp only at hr4 hs4 hm4 ho4
  subst hr4 hs4 hm4 ho4
  dsimp only
  rw [vcStmtListGen_cons_mk]
  have hh3' : rv2.hold / 2 ^ cv.bits.toNat < 2 ^ 64 := div_pow_lt64 hc2.hold_lt
  have hx : (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ 2 < 2 ^ 2 := Nat.mod_lt _ (Nat.two_pow_pos 2)
  have hx32 : (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ 2 < 2 ^ 32 := by omega
  refine tl_vc_set_copy (bv := BitVec.ofNat 32 (3 + (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ 2)) hc4
    (fun K mv mh hmv hK => ?_) (fun s5 hc5 hm5 ho5 => ?_)
  · rw [vcExprR_binary_mk, vcExprR_lit_mk]
    try dsimp only
    unfold ifBitsE
    refine vc_bits_reg (ctx := ctx) (n := 2) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits (2 : Int))
      rfl hh3' (by omega) (Zlib.Proof.Infback.ib_i32_ofInt_nat_num 2 (by omega)) hmv
      (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
    exact Zlib.Proof.Infback.vcBinary_add_lit_u32 3 _ (by omega) hx32 hK
  rcases s5 with ⟨r5, st5, m5, os5⟩
  have hr5 := hc5.regs_eq
  have hs5 := hc5.stack_eq
  simp only at hr5 hs5 hm5 ho5
  subst hr5 hs5 hm5 ho5
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits (2 : Int)) (n := 2) hc5
    (by dsimp only; omega) (Zlib.Proof.Infback.ib_i32_ofInt_nat_num 2 (by omega))
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s6 hc6 hm6 ho6 => ?_)
  dsimp only
  rw [hexit s6 _ _ _ hc6]
  have hh6 := tl_head_regs hh hmr hc6 (fun b hb => by rw [hm6]; exact hblk b hb) hag3.1
    hag3.2.2.2.2.1 (by dsimp only; omega) hag3.2.2.2.2.2.2.1
  refine hk _ _ _ (3 + (rv2.hold / 2 ^ cv.bits.toNat) % 2 ^ 2) v.toNat hh6 rfl rfl hv15
    (by omega) (by omega) ?_
  rw [hc6.ifMeas_eq', hh.core.ifMeas_eq']
  dsimp only
  rw [hag3.2.2.2.2.2.2.1]
  exact tl_meas_mono (by have := hag3.2.2.2.2.2.2.2.2; omega)

/-- The closed CODELENS repeat chain. -/
theorem tl_rep_arms_closed {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} :
    TlRepArmsVC ctx strict contracts (tlRepChain ctx strict (tlArm16 ctx strict)) :=
  tl_rep_arms tl_arm16

end Zlib.Proof.InflateMain.Tbl
