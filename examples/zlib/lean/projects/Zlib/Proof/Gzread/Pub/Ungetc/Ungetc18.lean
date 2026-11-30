import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc17

/-! # `gzungetc`: the empty case `x.have = 1; x.next = out + (size << 1) - 1;` + the store suffix
(`Zlib.Proof.GzreadPubUngetc18`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_vcBinary_ptr_sub_1 {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (h1 : 1 ≤ o) (hle : o ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (o - 1))) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .sub (.ptr b (Int64.ofNat o)) (.ptr (.int .u8))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat o))
      (.int .u8) (-(BitVec.ofInt IntKind.i32.bits 1).toInt)) with
    | some (rv, rt) => K rv rt | none => False
  have hm1 : -(BitVec.ofInt IntKind.i32.bits 1).toInt = -1 := by decide
  rw [hm1]
  unfold Sem.evalPtrAdd
  have hxo : (Int64.ofNat o).toInt = (o : Int) :=
    gzrp_i64_ofNat_toInt (Nat.lt_of_le_of_lt hle (gzrp_blk_size_lt blk))
  have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; rfl
  have hg : (0 ≤ (o : Int) + -1 * 1 && (o : Int) + -1 * 1 ≤ ↑blk.size) = true := by simp; omega
  have hadd : Int64.ofInt ((o : Int) + -1 * 1) = Int64.ofNat (o - 1) := by
    have hc : (o : Int) + -1 * 1 = ↑(o - 1) := by omega
    rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  simpa only [zlibPointerConfig, hb, hxo, hsz1, bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd,
    show ((-1 : Int) == 0 && true) = false from rfl, Bool.false_eq_true, ↓reduceIte] using hk

theorem gzrp_vcBinary_ptr0_add_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {n : BitVec 32} {blk : Block}
    (hb : m.blocks b = some blk) (hn0 : 0 < n.toNat) (hle : n.toNat ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat n.toNat)) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b 0) (.ptr (.int .u8)) (.int .u32 n) (.int .u32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b 0)
      (.int .u8) ↑n.toNat) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  have hnz : ((↑n.toNat : Int) == 0 && true) = false := by
    simp [beq_false_of_ne (by omega : (↑n.toNat : Int) ≠ 0)]
  have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; rfl
  have h0 : (0 : Int64).toInt = 0 := by decide
  have hg : (0 ≤ (0 : Int) + ↑n.toNat * 1 && (0 : Int) + ↑n.toNat * 1 ≤ ↑blk.size) = true := by simp; omega
  have hadd : Int64.ofInt ((0 : Int) + ↑n.toNat * 1) = Int64.ofNat n.toNat := by
    have hc : (0 : Int) + ↑n.toNat * 1 = ↑n.toNat := by omega
    rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  simpa only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, h0, hsz1,
    bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd] using hk

theorem gzrp_out_field {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmodeF : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ ob blk, gw.out? = some ob ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "out" = some (.ptr ob 0) ∧
      m.blocks ob = some blk ∧ 2 * sz ≤ blk.size ∧ sz < 2 ^ 31 := by
  rcases h with ⟨_, _, _, _, hrest⟩
  rcases hrest with ⟨mode, fd, size, want, direct, again, past, level, strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hszF] at f3; cases f3
  rw [hmodeF] at f1; cases f1
  obtain ⟨_, inBid, outBid, _, _, outBlk, _, hout', _, _, _, _, _, _, _, hob, _, _, hosz, _, houf, _⟩ :=
    hread ⟨hpos, rfl⟩
  exact ⟨outBid, outBlk, hout', houf, hob, hosz, by rcases b5 with h0 | h0 <;> omega⟩

theorem gzrp_ungetc_empty {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} :
    GzrpUngetcEmptyHyp prog gEnv m0 os0 strict contracts := by
  intro m os cb gw K m1 os1 gw1 hc0 hgw hmode St hpos hbud hhv0 hsk hk
  have hg1 := St.2.2.2.1
  have hinv1 := St.2.2.1
  have hnd := hinv1.1
  have hmode1 : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247 := St.1.2.2.1
  rw [← hg1] at hpos hhv0 hsk
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  obtain ⟨hblk1, hpath1, _, _, ⟨sz, hsz⟩⟩ := gzrp_ungetc_fields hinv1
  have hsz0 : 0 < sz := Nat.pos_of_ne_zero (hpos sz hsz)
  obtain ⟨ob, blk, hout, hof, hobb, hosz, hsz31⟩ := gzrp_out_field hinv1 hsz hsz0 hmode1
  have hgo : gw1.gzBid ≠ ob := gzr_ne_out_pre hnd hout (by simp)
  have hog : ob ≠ gw1.gzBid := fun e => hgo e.symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xh0, xP0, _, _, _, _, _, _, _, _, _, _, _, f12, f13,
    _, _, _, _, _, _, _, b8, _⟩ := hinv1
  obtain ⟨hPlo, hPhi, hprv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) rfl f13
  have hPbv : (BitVec.ofInt IntKind.i64.bits xP0).toInt = xP0 := gzrp_toInt64 hPlo hPhi
  have hsat0 := gzState_to_structAt_empty h hblk1 hpath1
  have hsx1 := (by simpa using gzState_x_member hsat0 hok_x :
      StructAt prog.tags m1 gw1.gzBid 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hprv
  obtain ⟨_, hsrv⟩ := readVal_u32_of_readNatField?_schema hok_g rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have hsat1 := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hof)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsrv
  have e2 : ((BitVec.ofNat IntKind.u32.bits sz) <<< 1).toNat = 2 * sz := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [IntKind.bits]
    rw [Nat.mod_eq_of_lt (by omega : sz < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sz * 2 ^ 1 < 2 ^ 32)]
    omega
  unfold gzrpUThn6 gzrpUngetcTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg]
  simp only [List.drop]
  rw [← hg1, vcStmtGen_block_cons_mk]
  -- x.have = 1;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m1, os := os1 }) hsx1
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun mA _ hsxA hmA => ?_⟩
  try dsimp only
  have hobA : mA.blocks ob = some blk := (hmA.2.1 ob hog).trans hobb
  have hsatA := hsat1.of_memMut_field hmA (fld := "x") (by gz_schema_field_tac) (by decide) (by decide)
  -- x.next = out + (size << 1) - 1;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) rfl ?_
  rw [vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatA (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatA (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay]
  rw [show Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) from rfl]; erw [gzLook_vcBinary_shl_u32]
  refine ⟨by decide, ?_⟩
  rw [show (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)).toNat = 1 from by decide]
  refine gzrp_vcBinary_ptr0_add_u32 hobA (by erw [e2]; omega) (by erw [e2]; omega) ?_
  rw [vcExprR_lit_mk]
  erw [e2]
  refine gzrp_vcBinary_ptr_sub_1 hobA (by omega) (by omega) ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := mA, os := os1 }) hsxA
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun mB _ hsxB hmB => ?_⟩
  try dsimp only
  have hmAB : MemMutRange m1 mB gw1.gzBid 0 16 :=
    (hmA.widen (lo' := 0) (hi' := 16) (by decide) (by decide)).trans (hmB.widen (by decide) (by decide))
  refine gzrp_ungetc_suffix h hgw hmode St ?_ hsz hsz0 hout (h' := 1) (o := 2 * sz - 1)
    (Pbv := BitVec.ofInt IntKind.i64.bits xP0) (by simpa using hhv0) (Nat.le_refl _) (by erw [hPbv]; exact f13)
    (fun _ _ j hj => absurd hj (by omega)) (by omega) hmAB hsxB (by simp) (by simp <;> rfl) (by decide) (by simp) hsk
  exact hk

end Zlib.Proof.GzreadPub
