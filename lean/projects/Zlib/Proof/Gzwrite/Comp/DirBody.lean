import Zlib.Proof.Gzwrite.Comp.Dir
import Zlib.Proof.Gzwrite.Vacate.Move

/-! # `gz_comp`, segment 3c: the head of the direct-loop body (`Zlib.Proof.GzwriteCompDirBody`)

`errno = 0; state->again = 0; put = strm->avail_in > max ? max : strm->avail_in;` -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcExprDiscard_assign_errno_w {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {cfg : PointerConfig} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {rhs : CExpr}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hreg : s.regs.lookup "errno" = none) (hstk : s.stack.lookup "errno" = none)
    (hk : vcExprR prog cfg contracts gEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg .eq s2 mv2 mh2 os0.errnoBlk 0 (.int .i32) rval rty
        fun _ _ s3 mv3 mh3 => K s3 mv3 mh3) :
    vcExprDiscard prog cfg contracts gEnv s mv mh (.assign .eq (.var "errno") rhs) K := by
  unfold vcExprDiscard
  rw [hreg]; dsimp only
  unfold vcExprL
  rw [hreg, hstk, h.base.errno_env]
  refine ⟨rfl, ?_⟩
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  exact hk

theorem vcAssignPlaceFinish_errno_w {prog : Prog} {cfg : PointerConfig}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {eb : BlockId} {eblk : Block} {v : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hb : s.mem.blocks eb = some eblk) (hsz : eblk.size = 4) (hal : eblk.align = 4) (hrw : eblk.perm = .rw)
    (hmh : ∀ p ∈ mh, p.1 ≠ eb)
    (hk : ∀ m', Sem.writeVal s.mem eb 0 (.int .i32) (.int .i32 v) = some m' →
      K (.int .i32 v) (.int .i32) { s with mem := m' } mv ((eb, 0, sizeofTy prog.tags (.int .i32)) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh eb 0 (.int .i32) (.int .i32 v) (.int .i32) K := by
  have hal' : Mem.isAligned eblk 0 IntKind.i32.align = true := by
    have h0 := eblk.baseAligned; rw [hal] at h0
    have h4 : IntKind.i32.align = 4 := rfl
    rw [h4]; simp [Mem.isAligned, h0]
  have h4b : IntKind.i32.bytes = 4 := rfl
  have hin : Mem.inBounds eblk 0 IntKind.i32.bytes = true := by
    rw [h4b]; simp [Mem.inBounds, hsz]
  obtain ⟨m', hm'⟩ := writeVal_int_some (ty := .int .i32) (v := .int .i32 v) rfl rfl hb hrw hal' hin rfl
  unfold vcAssignPlaceFinish
  refine ⟨⟨eblk, hb⟩, fun p hp => Or.inl (hmh p hp), ?_⟩
  simp only [Sem.assignOpToBin?]
  refine vcCast_i32 ⟨⟨v, rfl⟩, ?_⟩
  rw [hm']
  exact hk m' hm'

/-- The direct-loop body statements. -/
def gzCompDirList (cfg : AnnConfig) : List AnnStmt :=
  match gzCompDirBody cfg with
  | .block l => l
  | _ => []

theorem gzComp_dirHead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m : Mem} {os : OSState}
    {put writ : Val} {eblk : Block} {a : Nat}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (hst : StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty)
    (hav : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (heb : m.blocks os0.errnoBlk = some eblk) (hesz : eblk.size = 4) (heal : eblk.align = 4)
    (herw : eblk.perm = .rw) (hne : gz ≠ os0.errnoBlk)
    (H : ∀ m1, Sem.writeVal m os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m1 →
      ∀ m2, MemMutRange m1 m2 gz 76 80 →
      readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 0 →
      ∀ pv : Val, ((2 ^ 30 < a ∧ pv = Sem.ofIntCast .u32 (valIntNum .u32 (BitVec.ofNat 32 (2 ^ 30)))) ∨
          (a ≤ 2 ^ 30 ∧ pv = Sem.ofIntCast .u32 (valIntNum .u32 (BitVec.ofNat 32 a)))) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk K 8)
        { regs := gzCompRegsV gz flush pv .undef writ .undef, stack := [], mem := m2, os := os }
        ((gzCompDirList cfg).drop 3)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegsV gz flush put .undef writ .undef, stack := [], mem := m, os := os } (gzCompDirBody cfg) := by
  have hok_z := zStreamLayoutOK_of_init h
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav
  have hstv := hst.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav).2
  unfold gzCompDirList at H
  unfold gzCompDirBody gzCompDirBlock gzCompBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hl0] at H ⊢
  rw [vcStmtGen_block_cons_mk]
  -- errno = 0;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_errno_w h rfl rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte]
  refine vcAssignPlaceFinish_errno_w heb hesz heal herw (fun _ hp => by cases hp) (fun m1 hm1 => ?_)
  dsimp only
  have hsat1 : StructAt prog.tags m1 gz 0 gzStateSchema true FieldVals.empty :=
    hsat.of_blocks_eq (writeVal_blocks_ne hm1 hne)
  have hstv1 := hstv.of_blocks_eq (writeVal_blocks_ne hm1 hne)
  -- state->again = 0;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat1 (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_int rfl ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
  have hr2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 0 :=
    hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
  have hstv2 := hstv1.of_memMut_disjoint hmut2 (Or.inl (by decide))
  -- put = strm->avail_in > max ? max : strm->avail_in;
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcDiscardAssignVarCont_some, vcExprR_cond_mk, vcExprR_binary_mk]
  refine sh_vcExprR_arrow hstv2 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcBinary_u32_gt rfl rfl ?_
  have hna : (BitVec.ofNat 32 a).toNat = a := Nat.mod_eq_of_lt hav_lt
  have hn30 : (BitVec.ofNat 32 (2 ^ 30)).toNat = 2 ^ 30 := by decide
  by_cases hgt : 2 ^ 30 < a
  · have hc : Sem.cmpOrd .gt ((BitVec.ofNat 32 a).toNat : Int) ((BitVec.ofNat 32 (2 ^ 30)).toNat : Int) = true := by
      rw [hna, hn30]; simp only [Sem.cmpOrd, decide_eq_true_eq]; omega
    erw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    exact H m1 hm1 m2 hmut2 hr2 _ (Or.inl ⟨hgt, rfl⟩)
  · have hc : Sem.cmpOrd .gt ((BitVec.ofNat 32 a).toNat : Int) ((BitVec.ofNat 32 (2 ^ 30)).toNat : Int) = false := by
      rw [hna, hn30]; simp only [Sem.cmpOrd, decide_eq_false_iff_not]; omega
    erw [hc]
    refine vcBranch_int_eq_zero rfl ?_
    refine sh_vcExprR_arrow hstv2 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    exact H m1 hm1 m2 hmut2 hr2 _ (Or.inr ⟨Nat.le_of_not_lt hgt, rfl⟩)

end Zlib.Proof
