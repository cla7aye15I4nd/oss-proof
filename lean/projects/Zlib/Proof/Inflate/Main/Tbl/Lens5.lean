import Zlib.Proof.Inflate.Main.Tbl.Lens4

/-!
# `Zlib.Proof.InflateMainTblLens5` — CODELENS items 122..125 (the DISTS table)

`tl_tables_dists`: after a successful LENS call (`lencode = codes`, `next = codes + used`), the
statements `distcode = next; distbits = DISTBITS; ret = inflate_table(DISTS, …); if (ret) BAD;`
reach the `TlCdlTablesVC` continuations.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-- The `TlCdlTablesVC` success continuation. -/
def TlTabOk (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) (k : ContPost) : Prop :=
  ∀ (L D : Nat) (nx dc : Val) (lcnt dcnt : Nat) s' m3,
      IfCore ctx { rv with ret := .int .i32 0 }
        { sf with snext := nx, lencode := .ptr ctx.iw.stBid 1384, distcode := dc, lenbits := BitVec.ofNat 32 L, distbits := BitVec.ofNat 32 D } sv s' →
      s'.os = s.os →
      MemMutRange s.mem m3 ctx.iw.stBid 120 8312 → ROExt m3 s'.mem →
      s'.mem.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid →
      L ≤ 10 → D ≤ 8 →
      CodeTableValid ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 1384) L lcnt false → lcnt ≤ 1332 →
      (∃ doff : Nat, dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) →
      CodeTableValid ctx.prog.tags s'.mem dc D dcnt true → (∀ doff : Nat, doff ≤ 1732 → dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + dcnt ≤ 1732) →
      (∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) →
      k.normal s'

theorem tl_tables_dists {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hGD : TlG40Dists ctx)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s s4 : SymState} {k : ContPost} {L u1 : Nat}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198)
    (hc4 : IfCore ctx { rv with ret := .int .i32 0 }
      { sf with snext := .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1)), lencode := .ptr ctx.iw.stBid 1384, lenbits := BitVec.ofNat 32 L }
      sv s4)
    (hos4 : s4.os = s.os)
    (hm4 : ∃ m3, MemMutRange s.mem m3 ctx.iw.stBid 120 8312 ∧ ROExt m3 s4.mem ∧
      s4.mem.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid)
    (hL : L ≤ 10) (hu1 : u1 ≤ 1332)
    (hlct : CodeTableValid ctx.prog.tags s4.mem (.ptr ctx.iw.stBid (Int64.ofNat 1384)) L u1 false)
    (hlens : ∀ i < sf.nlen.toNat + sf.ndist.toNat, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s4.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 15)
    (hbad : ∀ s', (∃ rv' sf' sv', IfHead ctx rv' sf' sv' s' ∧ sf'.mode.toNat = M_BAD) → k.onBreak s')
    (hok : TlTabOk ctx rv sf sv s k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s4
      [tlB122, tlB123, .expr tlDistsCallE, tlB125] := by
  obtain ⟨b1, b2, b3, b4, _, _, _, _⟩ := tl_cdl_facts hh hmode
  obtain ⟨m3, hmA, hroA, hstA⟩ := hm4
  have hstb1 := hh.core.st_blk8328
  have hstb3 := tl_st_blk_of_mut hmA hstb1
  have hlt3 : ctx.iw.stBid < m3.nextBlock := by obtain ⟨blk, hb, _⟩ := hstb3; exact mem_lt_nextBlock hb
  have hstb4 : ∃ blk, s4.mem.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by rw [hstA]; exact hstb3
  rcases s4 with ⟨r4, st4, m4, os4⟩
  have hr4 := hc4.regs_eq
  have hs4 := hc4.stack_eq
  simp only at hr4 hs4 hos4 hstb4 hlens hlct hstA hroA
  subst hr4 hs4 hos4
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_b122 hc4 ⟨_, _, rfl⟩ (fun s5 hc5 hos5 hmut5 => ?_)
  rcases s5 with ⟨r5, st5, m5, os5⟩
  have hr5 := hc5.regs_eq
  have hs5 := hc5.stack_eq
  simp only at hr5 hs5 hos5 hmut5
  subst hr5 hs5 hos5
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_b123 hc5 (fun s6 hc6 hos6 hmut6 => ?_)
  rcases s6 with ⟨r6, st6, m6, os6⟩
  have hr6 := hc6.regs_eq
  have hs6 := hc6.stack_eq
  simp only at hr6 hs6 hos6 hmut6
  subst hr6 hs6 hos6
  dsimp only
  have hstb5 := tl_st_blk_of_mut hmut5 hstb4
  have hmut46 : MemMutRange m4 m6 ctx.iw.stBid 128 144 :=
    (hmut5.widen (by omega) (by omega)).trans (hmut6.widen (by omega) (by omega))
  -- DISTS pre
  have hnl : sf.nlen.toNat ≤ 286 := b2
  have hreads : ∀ i < sf.ndist.toNat, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofNat (168 + 2 * sf.nlen.toNat + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ (if 2 = 0 then 7 else 15) := fun i hi => by
    obtain ⟨v, hv, hv15⟩ := hlens (sf.nlen.toNat + i) (by omega)
    refine ⟨v, ?_, by simpa using hv15⟩
    rw [show 168 + 2 * sf.nlen.toNat + 2 * i = 168 + 2 * (sf.nlen.toNat + i) by omega,
      tl_st_readVal_disj' hstb4 hmut46 _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
        (Or.inr (by omega))]
    exact hv
  have r15 : Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
      some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1))) :=
    hc6.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  have hrdT : Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1))) := by
    rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ codeCTy, r15]
  have hrdB : Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofNat 140) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 8)) :=
    hc6.state_at (140, 4, .int .u32, fun sf => .int .u32 sf.distbits) (by simp [ifFieldTable])
  have hpre := tl_table_pre hc6 2 (168 + 2 * sf.nlen.toNat) sf.ndist.toNat 140 8 (1384 + 4 * u1) 400
    (by decide) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨by omega, by omega⟩⟩
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => by decide⟩ (by decide) (by decide)
    (by omega) (by omega) (by omega) (Or.inr rfl) hreads hrdT hrdB (by omega) (by omega) (Nat.le_refl _)
    (by omega)
  have r13 : Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((152 : Nat) : Int)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.ndist.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hc6.state_at (152, 4, .int .u32, fun sf => .int .u32 sf.ndist) (by simp [ifFieldTable])
  have henum : Sem.enumConst? ctx.prog.tags "DISTS" = some ((2 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_DISTS
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_table_call (en := "DISTS") (ev := 2) (lo := 168 + 2 * sf.nlen.toNat) (c := sf.ndist.toNat)
    (bo := 140) hcon hc6 rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))) henum
    (by decide) (by omega)
    (fun K mv hmv hK => tl_lens_plus_nlen_expr hc6 hmv (by show sf.nlen.toNat ≤ 320; omega) hK)
    (fun K mv hmv hK => if_read_state_u32 hc6 (if_fl_u32 ctx "ndist" 152 (by zlib_schema_field_tac)) r13
      hmv rfl hK)
    (if_fl_u32 ctx "distbits" 140 (by zlib_schema_field_tac)) rfl hpre (fun rv' m' os' hpo => ?_)
  obtain ⟨r, hrv, hos', ⟨mB, hmB, hroB, hstB⟩, hlensT, hfail, hsucc⟩ :=
    tl_dists_post hGD hu1 hc6 rfl rfl hpo
  refine ⟨r, hrv, ?_⟩
  -- the composite footprint
  have hX : MemMutRange m4 mB ctx.iw.stBid 120 8312 :=
    (hmut46.widen (by omega) (by omega)).trans (hmB.widen (by omega) (Nat.le_refl _))
  obtain ⟨d, hmd, hrod, hstd⟩ := tl_roext_mmr hroA hX hlt3
  have hmS : MemMutRange s.mem d ctx.iw.stBid 120 8312 := hmA.trans hmd
  have hroS : ROExt d m' := hrod.trans hroB
  have hstS : m'.blocks ctx.iw.stBid = d.blocks ctx.iw.stBid := hstB.trans hstd.symm
  simp only at hos'
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  unfold tlB125 tlRetBad
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx { { rv with ret := .int .i32 0 } with ret := .int .i32 r }).lookup "ret" =
      some (.int .i32 r, .int .i32) := rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have h0' : r.toInt ≠ 0 := fun h => hne (by rw [← BitVec.ofInt_toInt (x := r), h]; rfl)
    have hcf := hfail h0'
    have hc7 := hcf.with_regs { { rv with ret := .int .i32 0 } with ret := .int .i32 r } (Or.inl ⟨_, rfl⟩)
      hcf.len_ty hcf.from_ty hcf.copy_ty hcf.bits_le hcf.hold_lt hcf.in_eq hcf.left_le hcf.out_le
      hcf.in_buf hcf.out_buf
    rw [vcStmtGen_block_cons_mk]
    refine vc_msg_bad_brkS (by decide) hc7 (fun s' bid hc' _ hr' hs' _ hbin hrd hblk hch hcs => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr']) (by rw [hs'])]
    refine hbad s' ⟨_, _, _, tl_bad_head_tbl
      (sf1 := { sf with snext := .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1)), lencode := .ptr ctx.iw.stBid 1384, lenbits := BitVec.ofNat 32 L, distcode := .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * u1)), distbits := 8 })
      (rv1 := { { rv with ret := .int .i32 0 } with ret := .int .i32 r }) (hc' := hc') (hch := hch) (hbin := hbin) (hrd := hrd)
      (hblkm := hblk) (hcs := hcs) (hlft := rfl) hh hmode hmS hroS hstS rfl (Nat.le_refl _) rfl rfl rfl
      ⟨u1, rfl, by omega⟩ ⟨u1, by omega, rfl⟩, by show (BitVec.ofNat 32 M_BAD).toNat = M_BAD; decide⟩
  · have hr0 : r = 0 := Classical.byContradiction fun hne => h0 hne
    subst hr0
    obtain ⟨D, u2, hD, hu2, hc8, hdct⟩ := hsucc rfl
    have hlct6 : CodeTableValid ctx.prog.tags m6 (.ptr ctx.iw.stBid (Int64.ofNat 1384)) L u1 false :=
      CodeTableValid.of_mut_low hmut46 (fun off h => by cases h; decide) hlct
    exact hok L D _ _ u1 u2 _ d hc8 (by rw [hos']) hmS hroS hstS hL hD (hlensT L u1 (Nat.le_refl _) hlct6)
      hu1 ⟨u1, rfl, by omega⟩ hdct (fun doff hdoff heq => by
        have h1 := congrArg Int64.toInt (Val.ptr.inj heq).2
        rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at h1
        omega) ⟨u1 + u2, by omega, rfl⟩

end Zlib.Proof.InflateMain.Tbl
