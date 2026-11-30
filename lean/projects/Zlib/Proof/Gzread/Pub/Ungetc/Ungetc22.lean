import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc21

/-! # `gzungetc`: the move-to-end block (`GzrpUngetcCopyHyp`) (`Zlib.Proof.GzreadPubUngetc22`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_vcBinary_ptr_gt0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o1 : Nat}
    {blk : Block} {el1 el2 : CTy} (hb : m.blocks b = some blk) (h1 : o1 ≤ blk.size)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (if 0 < o1 then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.ptr b (Int64.ofNat o1)) (.ptr el1) (.ptr b 0) (.ptr el2) K := by
  have hx1 := gzrp_i64_ofNat_toInt (Nat.lt_of_le_of_lt h1 (gzrp_blk_size_lt blk))
  have hx2 : (0 : Int64).toInt = 0 := by decide
  change match Option.map (·, CTy.int .i32) (Sem.evalPtrCmp m .gt (.ptr b (Int64.ofNat o1)) (.ptr b 0)) with
    | some (rv, rt) => K rv rt | none => False
  have hg : (0 ≤ (o1 : Int) && (o1 : Int) ≤ (blk.size : Int) && 0 ≤ (0 : Int) && (0 : Int) ≤ (blk.size : Int)) = true := by
    simp; omega
  have hc : Sem.cmpOrd .gt (o1 : Int) (0 : Int) = decide (0 < o1) := by
    simp [Sem.cmpOrd]
  simp only [Sem.evalPtrCmp, beq_self_eq_true, guard, hb, hx1, hx2, hg, hc, ↓reduceIte, bind, Option.bind, pure,
    Pure.pure, Option.map]
  by_cases hle : 0 < o1 <;> simpa [hle] using hk

theorem gzrp_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have e := congrArg Int64.toInt h
  rw [gzrp_i64_ofNat_toInt ha, gzrp_i64_ofNat_toInt hb] at e
  exact_mod_cast e

theorem gzrp_ungetc_copy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} :
    GzrpUngetcCopyHyp prog gEnv m0 os0 strict contracts := by
  intro m os cb gw K m1 os1 gw1 hc0 hgw hmode St hbud sz xh ob hsz hsz0 hhv hx0 hx2 hout hnx hsk HK
  have hinv1 := St.2.2.1
  have hnd := hinv1.1
  have hmode1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := St.1.2.2.1
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  obtain ⟨hblk1, hpath1, _, _, _⟩ := gzrp_ungetc_fields hinv1
  obtain ⟨ob', blk, hout', hof, hobb, hosz, hsz31⟩ := gzrp_out_field hinv1 hsz hsz0 hmode1
  rw [hout] at hout'; cases hout'
  obtain ⟨ob2, xOff, blk2, hout2, hnx2, _, hxr, hobb2, _, hby⟩ := gzrp_next_of_inv hinv1 hsz hsz0 hmode1 hhv (by omega)
  rw [hout] at hout2; cases hout2
  rw [hobb] at hobb2; cases hobb2
  have hbl := gzrp_blk_size_lt blk
  have hxlt : xOff < 2 ^ 63 := by omega
  have hx00 : xOff = 0 := by
    rw [hnx] at hnx2
    simp only [Option.some.injEq, Val.ptr.injEq, true_and] at hnx2
    exact gzrp_ofNat_inj hxlt (by decide) (hnx2.symm.trans (rfl : (0 : Int64) = Int64.ofNat 0))
  subst hx00
  have hgo : gw1.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hog : ob ≠ gw1.gzBid := fun e => hgo e.symm
  have hobmem : ob ∈ gw1.ownedList := by simp [GzWitness.ownedList, hout]
  obtain ⟨blk', hobb', _, hobp⟩ := hinv1.owned_heap _ hobmem
  rw [hobb] at hobb'; cases hobb'
  have hsat0 := gzState_to_structAt_empty h hblk1 hpath1
  obtain ⟨_, hsrv⟩ := readVal_u32_of_readNatField?_schema hok_g rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have hsatO := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hof)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsrv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x :
      StructAt prog.tags m1 gw1.gzBid 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  have hxh32 : xh < 2 ^ 32 := by omega
  have e1 : (BitVec.ofNat IntKind.u32.bits xh).toNat = xh := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hxh32
  have e2 : ((BitVec.ofNat IntKind.u32.bits sz) <<< 1).toNat = 2 * sz := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [IntKind.bits]
    rw [Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sz * 2 ^ 1 < 2 ^ 32)]
    omega
  unfold gzrpUThn8 gzrpUngetcTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg]
  simp only [List.drop, List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_block_cons_mk]
  -- unsigned char *src = state->out + state->x.have;
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatO (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dsimp only [CTy.decay]
  refine gzrp_vcBinary_ptr0_add_u32 hobb (by erw [e1]; omega) (by erw [e1]; omega) ?_
  erw [e1]
  dsimp only [CTy.stripConst]
  refine vcCast_ptr_ptr ?_
  gz_decls
  refine ⟨rfl, vst_ptr _ _, fun o' ho' => ?_⟩
  subst ho'
  rw [vcDeclList_nil_mk]
  dsimp only
  -- unsigned char *dest = state->out + (state->size << 1);
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatO (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatO (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay]
  rw [show Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) from rfl]; erw [gzLook_vcBinary_shl_u32]
  refine ⟨by decide, ?_⟩
  rw [show (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)).toNat = 1 from by decide]
  refine gzrp_vcBinary_ptr0_add_u32 hobb (by erw [e2]; omega) (by erw [e2]; omega) ?_
  erw [e2]
  dsimp only [CTy.stripConst]
  refine vcCast_ptr_ptr ?_
  gz_decls
  refine ⟨rfl, vst_ptr _ _, fun o' ho' => ?_⟩
  subst ho'
  rw [vcDeclList_nil_mk]
  dsimp only
  -- while (src > state->out) *--dest = *--src;
  rw [vcStmtListGen_cons_mk, vcStmtGen_whileLoop_mk]
  have hmeas0 : ∀ r' stk' mm oss, gzrpUCopyMeas { regs := ("dest", .ptr ob (Int64.ofNat (2 * sz)), gzrpUPtrU8) ::
      ("src", .ptr ob (Int64.ofNat xh), gzrpUPtrU8) :: r', stack := stk', mem := mm, os := oss } = xh := by
    intro r' stk' mm oss
    simp only [gzrpUCopyMeas]
    rw [gzrp_i64_ofNat_toInt (by omega)]; rfl
  refine ⟨?_, fun n s1 hI => ?_⟩
  · have hI0 : ∀ n0, (strict = true → n0 = xh) → gzrpUCopyInv strict
        { regs := ("dest", .ptr ob (Int64.ofNat (2 * sz)), gzrpUPtrU8) ::
            ("src", .ptr ob (Int64.ofNat xh), gzrpUPtrU8) :: gzrpURegs gw1.gzBid (.int .i32 cb),
          stack := [], mem := m1, os := os1 } n0
        { regs := ("dest", .ptr ob (Int64.ofNat (2 * sz)), gzrpUPtrU8) ::
            ("src", .ptr ob (Int64.ofNat xh), gzrpUPtrU8) :: gzrpURegs gw1.gzBid (.int .i32 cb),
          stack := [], mem := m1, os := os1 } := fun n0 hn0 =>
      ⟨_, ob, xh, 2 * sz, xh, rfl, hn0, Nat.le_refl _, by omega, by omega,
        by rw [show 2 * sz - xh + xh = 2 * sz by omega], rfl, rfl, MemMutRange.refl _ _ _ _,
        fun _ _ j h1 h2 => absurd h2 (by omega)⟩
    split
    · exact hI0 _ (fun _ => hmeas0 _ _ _ _)
    · rename_i hns; exact hI0 0 (fun hs => absurd hs hns)
  obtain ⟨r0, ob', xs, d0, i, hs0, hn, hixs, hxsd, hd63, hregs, hstk, hos, hmut, hbyt⟩ :
      gzrpUCopyInv strict (_ : SymState) n s1 := by
    split at hI
    · exact hI
    · rw [hI.1]; exact hI.2
  simp only [List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, true_and] at hs0
  obtain ⟨⟨⟨hob', hd0⟩, _⟩, ⟨⟨_, hxs⟩, _⟩, hr0⟩ := hs0
  subst hob'; subst hr0
  have hd0' : d0 = 2 * sz := (gzrp_ofNat_inj hd63 (by omega) hd0.symm)
  subst hd0'
  have hxs' : xs = xh := (gzrp_ofNat_inj (by omega) (by omega) hxs.symm)
  subst xs
  rcases s1 with ⟨r1, stk1, mm, oss⟩
  dsimp only at hregs hstk hos hmut hbyt
  subst r1; subst stk1; subst oss
  have hgM : mm.blocks gw1.gzBid = m1.blocks gw1.gzBid := hmut.2.1 _ hgo
  have hsatM := hsatO.of_blocks_eq hgM
  have hsxM := hsx.of_blocks_eq hgM
  obtain ⟨bm, hbm, hmeta, hbytesM⟩ := hmut.2.2 blk hobb
  -- the test `src > state->out`
  rw [vcExprR_binary_mk]
  unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  refine vcExprR_arrow_gzState h rfl (by decide) hsatM (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  dsimp only [CTy.decay]
  refine gzrp_vcBinary_ptr_gt0 hbm (by rw [hmeta.1]; omega) ?_
  by_cases hi0 : 0 < i
  · simp only [hi0, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    refine gzrp_copy_body (D := 2 * sz - xh + i) (i := i) hbm (by rw [hmeta.2.2.1]; exact hobp) (by omega)
      (by rw [hmeta.1]; omega) hi0 (by omega) ?_ (fun m' hm' hby' => ?_)
    · rw [hbytesM (i - 1) (Or.inl (by omega))]
      obtain ⟨u, hu⟩ := hby (i - 1) (by omega)
      exact ⟨u, by simpa using hu⟩
    have hmeas3 : ∀ (stk' : Env) (oss : OSState), gzrpUCopyMeas
        { regs := ("dest", .ptr ob (Int64.ofNat (2 * sz - xh + i - 1)), gzrpUPtrU8) ::
            ("src", .ptr ob (Int64.ofNat (i - 1)), gzrpUPtrU8) :: gzrpURegs gw1.gzBid (.int .i32 cb),
          stack := stk', mem := m', os := oss } = i - 1 := by
      intro stk' oss
      simp only [gzrpUCopyMeas]
      rw [gzrp_i64_ofNat_toInt (by omega)]; rfl
    have Inv3 : ∀ n', (strict = true → n' = i - 1) → gzrpUCopyInv strict
        { regs := ("dest", .ptr ob (Int64.ofNat (2 * sz)), gzrpUPtrU8) ::
            ("src", .ptr ob (Int64.ofNat xh), gzrpUPtrU8) :: gzrpURegs gw1.gzBid (.int .i32 cb),
          stack := [], mem := m1, os := os1 } n'
        { regs := ("dest", .ptr ob (Int64.ofNat (2 * sz - xh + i - 1)), gzrpUPtrU8) ::
            ("src", .ptr ob (Int64.ofNat (i - 1)), gzrpUPtrU8) :: gzrpURegs gw1.gzBid (.int .i32 cb),
          stack := [], mem := m', os := os1 } := fun n' hn' =>
      ⟨_, ob, xh, 2 * sz, i - 1, rfl, hn', by omega, by omega, hd63,
        by rw [show 2 * sz - xh + (i - 1) = 2 * sz - xh + i - 1 by omega], rfl, rfl,
        (hmut.widen (lo' := 2 * sz - xh + (i - 1)) (hi' := 2 * sz) (by omega) (Nat.le_refl _)).trans
          (hm'.widen (by omega) (by omega)),
        fun blk3 hb3 j h1 h2 => by
          by_cases hj : j = 2 * sz - xh + i - 1
          · subst hj; exact hby' blk3 hb3
          · obtain ⟨blk3', hb3', _, hkeep⟩ := hm'.2.2 bm hbm
            rw [hb3'] at hb3; cases hb3
            rw [hkeep j (Or.inr (by omega))]
            exact hbyt bm hbm j (by omega) h2⟩
    split
    · rename_i hs
      exact ⟨by rw [hmeas3, hn hs]; omega, Inv3 _ (fun _ => hmeas3 _ _)⟩
    · rename_i hns
      exact Inv3 0 (fun hs => absurd hs hns)
  · simp only [hi0, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    have hi00 : i = 0 := by omega
    subst hi00
    -- state->x.next = dest;
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
      (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) rfl ?_
    unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := mm, os := os1 }) hsxM
      (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
      (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m3 _ hsx3 hm23 => ?_⟩
    simp only [symState_exitBlock_mk, List.length_cons, List.length_nil, List.drop]
    have hm23' : MemMutRange mm m3 gw1.gzBid 8 16 := hm23
    have hnx3 : readField? prog.tags m3 (.ptr gw1.gzBid 0) "gzFile_s" "next" =
        some (.ptr ob (Int64.ofNat (2 * sz - xh))) :=
      gzL_structAt_readField? hsx3 rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by simp)
    obtain ⟨St3, hsz3, hhv3, hsk3⟩ := gzrp_copy_final_St h hgw St hsz hsz0 hout hhv (by omega) (by simpa using hmut)
      (by simpa using hbyt) hm23' hnx3
    exact HK m3 St3 hsz3 hhv3 hnx3 (by unfold readIntField?; rw [hsk3]; exact hsk)

end Zlib.Proof.GzreadPub
