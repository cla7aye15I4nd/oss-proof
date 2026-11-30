import Zlib.Proof.Inflate.Main.Tbl.Lens5

/-!
# `Zlib.Proof.InflateMainTblLens6` — `TlCdlTablesVC` (CODELENS items 117..125)

`tl_cdl_tables`: `TlCdlTablesVC` from the `inflate_table` contract, the callee-gap clauses
`TlG40Lens` / `TlG40Dists`, and the invariant-gap clause `TlG3` (a CODELENS head's `distcode` lies
in `codes`; needed only on the `"invalid literal/lengths set"` exit, where `lencode` already points
at `codes` but `distcode` has not been reassigned yet).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-- Gap G3 (invariant): in mode CODELENS, `distcode` points into `codes` (true: LENLENS sets
`lencode = distcode = codes` and nothing else enters CODELENS; `InflateStateInv`'s tables clause
also admits the fixed tables). -/
def TlG3 (ctx : IfCtx) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16198 →
    ∃ doff : Nat, sf.distcode = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732

theorem tl_cdl_tables {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx) :
    TlCdlTablesVC ctx strict contracts := by
  intro rv sf sv s k hh hmode hhave hbad hok
  obtain ⟨b1, b2, b3, b4, _, _, _, hlens0⟩ := tl_cdl_facts hh hmode
  have hdc0 := hG3 rv sf sv s hh hmode
  have hc := hh.core
  have hstb0 := hc.st_blk8328
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [tl_cdlSegT_eq, vcStmtListGen_cons_mk]
  refine tl_vc_a106 hc (fun s1 hc1 hos1 hmut1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 := hc1.regs_eq
  have hs1 := hc1.stack_eq
  simp only at hr1 hs1 hos1 hmut1
  subst hr1 hs1 hos1
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_b118 hc1 ⟨_, _, rfl⟩ (fun s2 hc2 hos2 hmut2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hos2 hmut2
  subst hr2 hs2 hos2
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_b119 hc2 (fun s3 hc3 hos3 hmut3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  have hr3 := hc3.regs_eq
  have hs3 := hc3.stack_eq
  simp only at hr3 hs3 hos3 hmut3
  subst hr3 hs3 hos3
  dsimp only
  have hmut13 : MemMutRange m m3 ctx.iw.stBid 120 168 :=
    ((hmut1.widen (by omega) (by omega)).trans (hmut2.widen (by omega) (by omega))).trans
      (hmut3.widen (by omega) (by omega))
  have hlens3 : ∀ i < sf.nlen.toNat + sf.ndist.toNat, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m3 ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 15 := fun i hi => by
    obtain ⟨v, hv, hv15⟩ := hlens0 i (by omega)
    refine ⟨v, ?_, hv15⟩
    rw [tl_st_readVal_disj' hstb0 hmut13 _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      (Or.inr (by omega))]
    exact hv
  have hrdT : Sem.readVal ctx.prog.tags m3 ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat 1384)) := by
    rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ codeCTy]
    exact hc3.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  have hrdB : Sem.readVal ctx.prog.tags m3 ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 10)) :=
    hc3.state_at (136, 4, .int .u32, fun sf => .int .u32 sf.lenbits) (by simp [ifFieldTable])
  have hpre := tl_table_pre hc3 1 168 sf.nlen.toNat 136 10 1384 1332
    (by decide) ⟨fun h => absurd h (by decide), fun _ => ⟨by omega, by omega⟩, fun h => absurd h (by decide)⟩
    ⟨fun h => absurd h (by decide), fun _ => by decide, fun h => absurd h (by decide)⟩ (by decide) (by decide)
    (Nat.le_refl _) (by omega) (by decide) (Or.inl rfl)
    (fun i hi => (hlens3 i (by omega)).imp fun _ h => ⟨h.1, by simpa using h.2⟩) hrdT hrdB
    (Nat.le_refl _) (by decide) (by decide) (by decide)
  have r12 : Sem.readVal ctx.prog.tags m3 ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((148 : Nat) : Int)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.nlen.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hc3.state_at (148, 4, .int .u32, fun sf => .int .u32 sf.nlen) (by simp [ifFieldTable])
  have henum : Sem.enumConst? ctx.prog.tags "LENS" = some ((1 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_LENS
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_table_call (en := "LENS") (ev := 1) (lo := 168) (c := sf.nlen.toNat)
    (bo := 136) hcon hc3 rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))) henum
    (by decide) (by omega)
    (fun K mv hmv hK => tl_read_state_arr hc3
      (tl_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac)) hmv hK)
    (fun K mv hmv hK => if_read_state_u32 hc3 (if_fl_u32 ctx "nlen" 148 (by zlib_schema_field_tac)) r12
      hmv rfl hK)
    (if_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) rfl hpre (fun rv' m' os' hpo => ?_)
  obtain ⟨r, hrv, hos', ⟨mA, hmA, hroA, hstA⟩, hlensR, hfail, hsucc⟩ := tl_lens_post hGL hc3 rfl rfl hpo
  refine ⟨r, hrv, ?_⟩
  have hmS : MemMutRange m mA ctx.iw.stBid 120 8312 :=
    (hmut13.widen (by omega) (by omega)).trans (hmA.widen (by omega) (Nat.le_refl _))
  simp only at hos'
  dsimp only
  rw [vcStmtListGen_cons_mk]
  unfold tlB121 tlRetBad
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx { rv with ret := .int .i32 r }).lookup "ret" =
      some (.int .i32 r, .int .i32) := rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have h0' : r.toInt ≠ 0 := fun h => hne (by rw [← BitVec.ofInt_toInt (x := r), h]; rfl)
    have hcf := hfail h0'
    have hc7 := hcf.with_regs { rv with ret := .int .i32 r } (Or.inl ⟨_, rfl⟩)
      hcf.len_ty hcf.from_ty hcf.copy_ty hcf.bits_le hcf.hold_lt hcf.in_eq hcf.left_le hcf.out_le
      hcf.in_buf hcf.out_buf
    rw [vcStmtGen_block_cons_mk]
    refine vc_msg_bad_brkS (by decide) hc7 (fun s' bid hc' _ hr' hs' _ hbin hrd hblk hch hcs => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr']) (by rw [hs'])]
    obtain ⟨doff, hdoff, hdoff'⟩ := hdc0
    refine hbad s' ⟨_, _, _, tl_bad_head_tbl
      (sf1 := { sf with snext := tlPc ctx, lencode := tlPc ctx, lenbits := 10 })
      (rv1 := { rv with ret := .int .i32 r }) (hc' := hc') (hch := hch) (hbin := hbin) (hrd := hrd)
      (hblkm := hblk) (hcs := hcs) (hlft := rfl) hh hmode hmS hroA hstA rfl (Nat.le_refl _) rfl rfl rfl
      ⟨doff, hdoff, hdoff'⟩ ⟨0, by decide, rfl⟩, by show (BitVec.ofNat 32 M_BAD).toNat = M_BAD; decide⟩
  · have hr0 : r = 0 := Classical.byContradiction fun hne => h0 hne
    subst hr0
    obtain ⟨L, u1, hL, hu1, hc4, hlct⟩ := hsucc rfl
    have hc4' := hc4.with_regs { rv with ret := .int .i32 0 } (Or.inl ⟨_, rfl⟩)
      hc4.len_ty hc4.from_ty hc4.copy_ty hc4.bits_le hc4.hold_lt hc4.in_eq hc4.left_le hc4.out_le
      hc4.in_buf hc4.out_buf
    have hlens4 : ∀ i < sf.nlen.toNat + sf.ndist.toNat, ∃ v : BitVec 16,
        Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
          some (.int .u16 v) ∧ v.toNat ≤ 15 := fun i hi => by
      obtain ⟨v, hv, hv15⟩ := hlens3 i hi
      refine ⟨v, ?_, hv15⟩
      rw [hlensR _ 2 _ (sizeofTy_int _ _) (by omega) (by omega)]
      exact hv
    exact tl_tables_dists hcon hGD hh hmode hc4' hos' ⟨mA, hmS, hroA, hstA⟩ hL hu1 hlct hlens4 hbad hok

end Zlib.Proof.InflateMain.Tbl
