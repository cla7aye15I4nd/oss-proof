import Zlib.Proof.Infback.Modes.Len.Len25

/-!
# `Zlib.Proof.InfbackModesLen26` — `RESTORE();`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_sb_read_pres {ctx : IbCtx} {m m' : Mem} {lo hi off : Nat} {ty : CTy}
    (htc : TypedCell ctx.prog.tags m (.ptr ctx.sb 0) (.structTy "z_stream_s"))
    (hmut : MemMutRange m m' ctx.sb lo hi) (hb : off + sizeofTy ctx.prog.tags ty ≤ 112)
    (hd : hi ≤ off ∨ off + sizeofTy ctx.prog.tags ty ≤ lo) :
    Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofNat off) ty =
      Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofNat off) ty := by
  rcases htc with ⟨_, _, sblk, hinj, hsb, _, hsin, _⟩; cases hinj
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hb' := inBounds_iff.mp hsin
  have htn0 : (0 : Int64).toInt.toNat = 0 := rfl
  rw [hsz_z, htn0] at hb'
  have hoi : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  have htn : (Int64.ofNat off).toInt.toNat = off := by rw [hoi]; rfl
  exact readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [hoi]; omega) (by rw [htn]; omega)
    (by rw [htn]; exact hd)

/-- Fields written by `RESTORE()`. -/
def RestoreFacts (ctx : IbCtx) (rv : IbRegs) (sv : IbStkVals) (m : Mem) : Prop :=
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofNat 24) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
    some rv.put ∧
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofNat 32) (.typedef "uInt" (.int .u32)) =
    some (.int .u32 (BitVec.ofNat 32 rv.left)) ∧
  Sem.readVal ctx.prog.tags m ctx.sb 0 (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) =
    some sv.next ∧
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofNat 8) (.typedef "uInt" (.int .u32)) =
    some (.int .u32 (BitVec.ofNat 32 rv.have_)) ∧
  Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat 96) (.int .u64) =
    some (.int .u64 (BitVec.ofNat 64 rv.hold)) ∧
  Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat 104) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 rv.bits))

theorem vc_restore {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hk : ∀ m', IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      RestoreFacts ctx rv sv m' →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os } ibRestoreA := by
  unfold ibRestoreA
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  have hsz_u32 : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hsz_p1 : sizeofTy ctx.prog.tags (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 8 :=
    sizeofTy_ptr _ _
  have hsz_p2 : sizeofTy ctx.prog.tags (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = 8 :=
    sizeofTy_ptr _ _
  have hne_sb_st : ctx.ibw.stBid ≠ ctx.sb := ctx.blocks_disj.1.symm
  refine ib_seq1 (fun s' => ∃ m1, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os } ∧
      Sem.readVal ctx.prog.tags m1 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put)
    (fun _ => rfl) (fun _ => rfl) (vc_strm_store_put hc (fun m1 _ hrd hc1 => ⟨m1, rfl, hc1, hrd⟩)) ?_
  rintro s1 ⟨m1, rfl, hc1, r_no1⟩
  refine ib_seq1 (fun s' => ∃ m2, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m2, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m2, os := os } ∧
      Sem.readVal ctx.prog.tags m2 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put ∧
      Sem.readVal ctx.prog.tags m2 ctx.sb (Int64.ofNat 32) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 rv.left)))
    (fun _ => rfl) (fun _ => rfl)
    (vc_strm_store_u32 (fld := "avail_out") (off := 32) hc1
      ((zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
        (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)) rfl (by decide) (by decide) rfl
      (fun m2 hmut hrd hc2 => ⟨m2, rfl, hc2,
        (ib_sb_read_pres hc1.sb_tc hmut (by rw [hsz_p1]; decide) (Or.inr (by rw [hsz_p1]; decide))).trans r_no1, hrd⟩)) ?_
  rintro s2 ⟨m2, rfl, hc2, r_no2, r_ao2⟩
  refine ib_seq1 (fun s' => ∃ m3, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m3, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m3, os := os } ∧
      Sem.readVal ctx.prog.tags m3 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put ∧
      Sem.readVal ctx.prog.tags m3 ctx.sb (Int64.ofNat 32) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 rv.left)) ∧
      Sem.readVal ctx.prog.tags m3 ctx.sb 0
        (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some sv.next)
    (fun _ => rfl) (fun _ => rfl)
    (vc_strm_store_next hc2 (fun m3 hmut hrd hc3 => ⟨m3, rfl, hc3,
      (ib_sb_read_pres hc2.sb_tc hmut (by rw [hsz_p1]; decide) (Or.inl (by decide))).trans r_no2,
      (ib_sb_read_pres hc2.sb_tc hmut (by rw [hsz_u32]; decide) (Or.inl (by decide))).trans r_ao2, hrd⟩)) ?_
  rintro s3 ⟨m3, rfl, hc3, r_no3, r_ao3, r_ni3⟩
  refine ib_seq1 (fun s' => ∃ m4, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m4, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m4, os := os } ∧
      Sem.readVal ctx.prog.tags m4 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put ∧
      Sem.readVal ctx.prog.tags m4 ctx.sb (Int64.ofNat 32) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 rv.left)) ∧
      Sem.readVal ctx.prog.tags m4 ctx.sb 0
        (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some sv.next ∧
      Sem.readVal ctx.prog.tags m4 ctx.sb (Int64.ofNat 8) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 rv.have_)))
    (fun _ => rfl) (fun _ => rfl)
    (vc_strm_store_u32 (fld := "avail_in") (off := 8) hc3
      ((zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
        (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)) rfl (by decide) (by decide) rfl
      (fun m4 hmut hrd hc4 => ⟨m4, rfl, hc4,
        (ib_sb_read_pres hc3.sb_tc hmut (by rw [hsz_p1]; decide) (Or.inl (by decide))).trans r_no3,
        (ib_sb_read_pres hc3.sb_tc hmut (by rw [hsz_u32]; decide) (Or.inl (by decide))).trans r_ao3,
        (ib_sb_read_pres (off := 0) hc3.sb_tc hmut (by rw [hsz_p2]; decide) (Or.inr (by rw [hsz_p2]; decide))).trans r_ni3,
        hrd⟩)) ?_
  rintro s4 ⟨m4, rfl, hc4, r_no4, r_ao4, r_ni4, r_ai4⟩
  refine ib_seq1 (fun s' => ∃ m5, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m5, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m5, os := os } ∧
      m5.blocks ctx.sb = m4.blocks ctx.sb ∧
      Sem.readVal ctx.prog.tags m5 ctx.ibw.stBid (Int64.ofNat 96) (.int .u64) =
        some (.int .u64 (BitVec.ofNat 64 rv.hold)))
    (fun _ => rfl) (fun _ => rfl)
    (vc_state_store_hold hc4 (fun m5 hmut hrd hc5 => ⟨m5, rfl, hc5, hmut.2.1 _ hne_sb_st.symm, hrd⟩)) ?_
  rintro s5 ⟨m5, rfl, hc5, hsb5, r_h5⟩
  rw [vcStmtListGen_singleton_mk]
  refine vc_state_store_bits hc5 (fun m6 hmut hrd hc6 => ?_)
  refine ⟨rfl, rfl, hk m6 hc6 ?_⟩
  have hsb6 : m6.blocks ctx.sb = m4.blocks ctx.sb := (hmut.2.1 _ hne_sb_st.symm).trans hsb5
  have rw6 := fun off ty => (readVal_eq_of_blocks_eq (off := off) (ty := ty) ctx.prog.tags hsb6)
  refine ⟨(rw6 _ _).trans r_no4, (rw6 _ _).trans r_ao4, (rw6 _ _).trans r_ni4, (rw6 _ _).trans r_ai4,
    ?_, hrd⟩
  exact (state_readVal_disj (m1 := m5) hc5.ibw_inv hmut 96 (.int .u64) (by rw [sizeofTy_int]; decide)
    (Or.inl (by rw [sizeofTy_int]; decide))).trans r_h5

end Zlib.Proof.Infback
