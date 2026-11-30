import Zlib.Proof.Infback.Modes.Len.Len28

/-!
# `Zlib.Proof.InfbackModesLen29` — `RESTORE()` carrying `IbLenTables`; the fast-path body
`LenFastBodyVC` from the post-call obligation `LenFastPostVC`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_lt_sb {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s s' : SymState} {lo hi : Nat}
    (_hc : IbCore ctx strict rv sf sv s) (hc' : IbCore ctx strict rv sf sv s')
    (hmut : MemMutRange s.mem s'.mem ctx.sb lo hi) (h : IbLenTables ctx s.mem sf) :
    IbLenTables ctx s'.mem sf := by
  refine IbLenTables.of_non_st_eq (fun b hb hne => hmut.2.1 b ?_) (hmut.2.1 _ ctx.blocks_disj.1.symm)
    hc'.ibw_inv h
  rcases ctx.hsb_tc with ⟨_, _, _, hinj, hsb0, hsperm0, _⟩; cases hinj
  exact ctx.hInv0.m0_blocks_disjoint_of_writable hsb0 hsperm0 _ hb hne

theorem vc_restore_lt {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hlt : IbLenTables ctx m sf)
    (hk : ∀ m', IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      IbLenTables ctx m' sf → RestoreFacts ctx rv sv m' →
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
      IbLenTables ctx m1 sf ∧
      Sem.readVal ctx.prog.tags m1 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put)
    (fun _ => rfl) (fun _ => rfl) (vc_strm_store_put hc (fun m1 hmut hrd hc1 => ⟨m1, rfl, hc1, ib_lt_sb hc hc1 hmut hlt, hrd⟩)) ?_
  rintro s1 ⟨m1, rfl, hc1, hlt1, r_no1⟩
  refine ib_seq1 (fun s' => ∃ m2, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m2, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m2, os := os } ∧
      IbLenTables ctx m2 sf ∧
      Sem.readVal ctx.prog.tags m2 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put ∧
      Sem.readVal ctx.prog.tags m2 ctx.sb (Int64.ofNat 32) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 rv.left)))
    (fun _ => rfl) (fun _ => rfl)
    (vc_strm_store_u32 (fld := "avail_out") (off := 32) hc1
      ((zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
        (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)) rfl (by decide) (by decide) rfl
      (fun m2 hmut hrd hc2 => ⟨m2, rfl, hc2, ib_lt_sb hc1 hc2 hmut hlt1,
        (ib_sb_read_pres hc1.sb_tc hmut (by rw [hsz_p1]; decide) (Or.inr (by rw [hsz_p1]; decide))).trans r_no1, hrd⟩)) ?_
  rintro s2 ⟨m2, rfl, hc2, hlt2, r_no2, r_ao2⟩
  refine ib_seq1 (fun s' => ∃ m3, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m3, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m3, os := os } ∧
      IbLenTables ctx m3 sf ∧
      Sem.readVal ctx.prog.tags m3 ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put ∧
      Sem.readVal ctx.prog.tags m3 ctx.sb (Int64.ofNat 32) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 rv.left)) ∧
      Sem.readVal ctx.prog.tags m3 ctx.sb 0
        (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some sv.next)
    (fun _ => rfl) (fun _ => rfl)
    (vc_strm_store_next hc2 (fun m3 hmut hrd hc3 => ⟨m3, rfl, hc3, ib_lt_sb hc2 hc3 hmut hlt2,
      (ib_sb_read_pres hc2.sb_tc hmut (by rw [hsz_p1]; decide) (Or.inl (by decide))).trans r_no2,
      (ib_sb_read_pres hc2.sb_tc hmut (by rw [hsz_u32]; decide) (Or.inl (by decide))).trans r_ao2, hrd⟩)) ?_
  rintro s3 ⟨m3, rfl, hc3, hlt3, r_no3, r_ao3, r_ni3⟩
  refine ib_seq1 (fun s' => ∃ m4, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m4, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m4, os := os } ∧
      IbLenTables ctx m4 sf ∧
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
      (fun m4 hmut hrd hc4 => ⟨m4, rfl, hc4, ib_lt_sb hc3 hc4 hmut hlt3,
        (ib_sb_read_pres hc3.sb_tc hmut (by rw [hsz_p1]; decide) (Or.inl (by decide))).trans r_no3,
        (ib_sb_read_pres hc3.sb_tc hmut (by rw [hsz_u32]; decide) (Or.inl (by decide))).trans r_ao3,
        (ib_sb_read_pres (off := 0) hc3.sb_tc hmut (by rw [hsz_p2]; decide) (Or.inr (by rw [hsz_p2]; decide))).trans r_ni3,
        hrd⟩)) ?_
  rintro s4 ⟨m4, rfl, hc4, hlt4, r_no4, r_ao4, r_ni4, r_ai4⟩
  refine ib_seq1 (fun s' => ∃ m5, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m5, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m5, os := os } ∧
      IbLenTables ctx m5 sf ∧
      m5.blocks ctx.sb = m4.blocks ctx.sb ∧
      Sem.readVal ctx.prog.tags m5 ctx.ibw.stBid (Int64.ofNat 96) (.int .u64) =
        some (.int .u64 (BitVec.ofNat 64 rv.hold)))
    (fun _ => rfl) (fun _ => rfl)
    (vc_state_store_hold hc4 (fun m5 hmut hrd hc5 => ⟨m5, rfl, hc5,
      IbLenTables.of_st_memMut_below_codes (by decide) hc4.frame hc5.frame hc4.ibw_inv hc5.ibw_inv hmut hlt4,
      hmut.2.1 _ hne_sb_st.symm, hrd⟩)) ?_
  rintro s5 ⟨m5, rfl, hc5, hlt5, hsb5, r_h5⟩
  rw [vcStmtListGen_singleton_mk]
  refine vc_state_store_bits hc5 (fun m6 hmut hrd hc6 => ?_)
  refine ⟨rfl, rfl, hk m6 hc6
    (IbLenTables.of_st_memMut_below_codes (by decide) hc5.frame hc6.frame hc5.ibw_inv hc6.ibw_inv hmut hlt5) ?_⟩
  have hsb6 : m6.blocks ctx.sb = m4.blocks ctx.sb := (hmut.2.1 _ hne_sb_st.symm).trans hsb5
  have rw6 := fun off ty => (readVal_eq_of_blocks_eq (off := off) (ty := ty) ctx.prog.tags hsb6)
  refine ⟨(rw6 _ _).trans r_no4, (rw6 _ _).trans r_ao4, (rw6 _ _).trans r_ni4, (rw6 _ _).trans r_ai4,
    ?_, hrd⟩
  exact (state_readVal_disj (m1 := m5) hc5.ibw_inv hmut 96 (.int .u64) (by rw [sizeofTy_int]; decide)
    (Or.inl (by rw [sizeofTy_int]; decide))).trans r_h5

/-- OPEN (part 1, after the call): `LOAD(); break;` from `InfbackFastPost` back to `IbLoopInv`. -/
def LenFastPostVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {n : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost},
    IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os } →
    sf.mode = MODE_LEN → IbLenTables ctx m sf → rv.bits ≤ 7 →
    (strict = true → infbackProgMeas os rv.have_ rv.bits < n) → RestoreFacts ctx rv sv m →
    ∀ rv' m' os', InfbackFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (ibFastArgs ctx) rv' m' os' →
    (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      k.onBreak s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os' }
      [ibLoadA, .breakStmt]

theorem lenFastBodyVC_of {ctx : IbCtx} {strict : Bool} (hpost : LenFastPostVC ctx strict) :
    LenFastBodyVC ctx strict := by
  intro n rv sf sv s k hent h6 h258 hbrk _
  obtain ⟨hc, hmo, hlt, hb7, hme⟩ := hent
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibLenFastBodyA
  rw [vcStmtGen_block_cons_mk]
  refine ib_seq1 (fun s' => ∃ m1, s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os } ∧
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os } ∧
      IbLenTables ctx m1 sf ∧ RestoreFacts ctx rv sv m1) (fun _ => rfl) (fun _ => rfl)
    (vc_restore_lt hc hlt (fun m1 hc1 hlt1 hrf => ⟨m1, rfl, hc1, hlt1, hrf⟩)) ?_
  rintro s1 ⟨m1, rfl, hc1, hlt1, hrf⟩
  refine ib_seq1 (fun s' => ∃ rv' m' os', s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os' } ∧
      InfbackFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m1 os (ibFastArgs ctx) rv' m' os') (fun _ => rfl)
    (fun _ => rfl)
    (vc_call_inflate_fast hc1 (ib_fast_pre hc1 hmo hlt1 hb7 h6 h258 hrf)
      (fun rv' m' os' hpo => ⟨rv', m', os', rfl, hpo⟩)) ?_
  rintro s2 ⟨rv', m', os', rfl, hpo⟩
  exact hpost hc1 hmo hlt1 hb7 hme hrf rv' m' os' hpo (fun s' hs hinv => by
    obtain ⟨_, _, _, hc', _⟩ := id hinv
    show k.onBreak (s'.exitBlock _ _)
    rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
    exact hbrk s' hs hinv)

end Zlib.Proof.Infback
