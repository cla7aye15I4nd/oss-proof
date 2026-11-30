import Zlib.Proof.Gzwrite.Comp.Pend
import Zlib.Proof.Gzwrite.Comp.DirBody
import Zlib.Proof.Gzwrite.PtrArith

/-! # `gz_comp`, segment 5f: head of the pending-output loop body (`Zlib.Proof.GzwriteCompPendHead`)

`errno = 0; state->again = 0; put = strm->next_out - state->x.next > (int)max ? max : (unsigned)(strm->next_out - state->x.next);` -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzCompPendList (cfg : AnnConfig) : List AnnStmt :=
  match gzCompPendBody cfg with
  | .block l => l
  | _ => []

theorem gzComp_pendHead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A) {A2 : LoopAnn}
    (hl2 : cfg.loops 2 = some A2)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush r : BitVec 32} {m : Mem} {os : OSState}
    {put hv writ : Val} {eblk : Block} {o1 o2 : Nat} {vz vx : FieldVals} {ob : BlockId} {blk : Block}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (hsz : StructAt prog.tags m gz 136 zStreamSchema true vz) (hvz : vz "next_out" = some (.ptr ob (Int64.ofNat o1)))
    (hsx : StructAt prog.tags m gz 0 gzFileSchema true vx) (hvx : vx "next" = some (.ptr ob (Int64.ofNat o2)))
    (hb : m.blocks ob = some blk) (h1 : o1 ≤ blk.size) (h2 : o2 ≤ blk.size) (hobg : ob ≠ gz)
    (hobe : ob ≠ os0.errnoBlk) (hlt : o2 < o1)
    (heb : m.blocks os0.errnoBlk = some eblk) (hesz : eblk.size = 4) (heal : eblk.align = 4)
    (herw : eblk.perm = .rw) (hne : gz ≠ os0.errnoBlk)
    (H : ∀ m2, (∃ m1, Sem.writeVal m os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m1 ∧ MemMutRange m1 m2 gz 76 80) →
      readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 0 →
      ∀ pb : BitVec 32, pb.toNat = min (o1 - o2) (2 ^ 30) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk K 8)
        { regs := (gzCompRegsV gz flush (.int .u32 pb) hv writ (.int .i32 r)), stack := [], mem := m2, os := os }
        ((gzCompPendList cfg).drop 3)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m, os := os } (gzCompPendBody cfg) := by
  have hbl := block_size_lt_2_63 blk
  have L1 : (BitVec.ofInt 64 ((o1 : Int) - o2)).toInt = ((o1 - o2 : Nat) : Int) := by
    rw [BitVec.toInt_ofInt]; exact (Int.bmod_eq_of_le (by omega) (by omega)).trans (by omega)
  unfold gzCompPendList at H
  unfold gzCompPendBody gzCompFlushBlock at H ⊢
  unfold gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList at H
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H
  simp only [List.drop, hjoins, hgl, hl1, hl2] at H
  unfold gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl1, hl2]
  rw [vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_errno_w h rfl rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte]
  refine vcAssignPlaceFinish_errno_w heb hesz heal herw (fun _ hp => by cases hp) (fun m1 hm1 => ?_)
  dsimp only
  have hsat1 : StructAt prog.tags m1 gz 0 gzStateSchema true FieldVals.empty :=
    hsat.of_blocks_eq (writeVal_blocks_ne hm1 hne)
  have hsz1 := hsz.of_blocks_eq (writeVal_blocks_ne hm1 hne)
  have hsx1 := hsx.of_blocks_eq (writeVal_blocks_ne hm1 hne)
  have hb1 : m1.blocks ob = some blk := by rw [writeVal_blocks_ne hm1 hobe]; exact hb
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat1 (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_int rfl ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
  have hr2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 0 :=
    hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
  have hsz2 := hsz1.of_memMut_disjoint hmut2 (Or.inl (by decide))
  have hsx2 := hsx1.of_memMut_disjoint hmut2 (Or.inr (by decide))
  have hb2 : m2.blocks ob = some blk := by rw [hmut2.2.1 ob hobg]; exact hb1
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcDiscardAssignVarCont_some, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  have hel : max 1 (sizeofTy prog.tags (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 1 := by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .u8)) = 1; rw [sizeofTy_int]; rfl
  have hsub : ∀ {s : SymState} {K' : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop},
      s = { regs := (gzCompRegsV gz flush put hv writ (.int .i32 r)), stack := [], mem := m2, os := os } →
      K' (.int .i64 (BitVec.ofInt 64 ((o1 : Int) - o2))) (.int .i64) s [] [] →
      vcExprR prog zlibPointerConfig contracts gEnv s [] [] (.binary .sub ((CExpr.var "strm").arrow "next_out")
        (((CExpr.var "state").arrow "x").member "next")) K' := by
    intro s K' hs hk; subst hs
    rw [vcExprR_binary_mk]
    refine sh_vcExprR_arrow hsz2 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
      (fun _ hp => by cases hp) hvz ?_
    refine vcExprR_member_arrow_gzFile h rfl List.not_mem_nil hsx2
      (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (fun _ hp => by cases hp) hvx ?_
    refine vcBinary_ptr_sub_byte hel hb2 h1 h2 ?_
    exact hk
  refine sh_vcExprR_arrow hsz2 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) hvz ?_
  refine vcExprR_member_arrow_gzFile h rfl List.not_mem_nil hsx2
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (fun _ hp => by cases hp) hvx ?_
  refine vcBinary_ptr_sub_byte hel hb2 h1 h2 ?_
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  refine vcBinary_i64_gt_i32 ?_
  refine vcBranch_ite_i32 (fun hgt => ?_) (fun hgt => ?_)
  · rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    refine H m2 ⟨m1, hm1, hmut2⟩ hr2 _ ?_
    have L2 : (BitVec.ofInt IntKind.i32.bits (valIntNum .u32 (BitVec.ofNat 32 (2 ^ 30)))).toInt = 2 ^ 30 := by decide
    erw [L1, L2] at hgt
    have hd : 2 ^ 30 < o1 - o2 := by simp [Sem.cmpOrd] at hgt; omega
    have e : (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat 32 (2 ^ 30)))).toNat = 2 ^ 30 := by decide
    erw [e]
    omega
  · rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine hsub rfl ?_
    refine vcCast_int rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    refine H m2 ⟨m1, hm1, hmut2⟩ hr2 _ ?_
    have L2 : (BitVec.ofInt IntKind.i32.bits (valIntNum .u32 (BitVec.ofNat 32 (2 ^ 30)))).toInt = 2 ^ 30 := by decide
    erw [L1, L2] at hgt
    have hd : ¬ 2 ^ 30 < o1 - o2 := by simp [Sem.cmpOrd] at hgt; omega
    show (BitVec.ofInt 32 (((BitVec.ofInt 32 ((BitVec.ofInt 64 ((o1 : Int) - o2)).toInt)).toNat : Nat) : Int)).toNat = _
    rw [L1]
    simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega

end Zlib.Proof
