import Zlib.Proof.GzreadApiGetcW3

/-! # `gzgetc`: the tail `if (state->x.have) { … } return gz_read(…) < 1 ? -1 : buf[0];`, with the fast path
proved and the `gz_read` return as the named continuation `GzraGetcSlowHyp` (`Zlib.Proof.GzreadApiGetcW4`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzra_vcExprR_incDec_paren_mk {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv mh}
    {op : IncDecOp} {e : CExpr} {K} :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
        (.incDec op (.paren e)) K =
      vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.paren e)
        fun blk off lty s1 mv1 mh1 => vcIncDecPlaceFinish prog cfg op s1 mv1 mh1 blk off lty K := by
  conv => lhs; unfold vcExprR

theorem gzra_pos_inc_le {x : Int} {xh : Nat} (hb : x + (xh : Int) ≤ 2 ^ 63 - 1) (h1 : 1 ≤ xh) :
    x + 1 ≤ 2 ^ 63 - 1 := by omega

theorem gzra_off_le {xOff xh sz s : Nat} (h1 : xOff + xh ≤ 2 * sz) (h2 : 2 * sz ≤ s) (h3 : 1 ≤ xh) :
    xOff + 1 ≤ s := by omega

theorem gzra_neg63_le {x : Int} (h : -2 ^ 63 ≤ x) : -(2 ^ 63) ≤ x := by omega

theorem gzra_getc_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (hSH : GzraSkipHaveClause prog gEnv) {strict : Bool} {contracts : ContractEnv}
    (HS : GzraGetcSlowHyp prog gEnv m0 os0 strict contracts) :
    GzraGetcTailHyp prog gEnv m0 os0 strict contracts := by
  intro m os gw k bid hle base hba m1 gw1 hpre hgw hmode St hsub hbud hk
  have HS' := HS m os gw k bid hle base hba m1 gw1 hpre hgw hmode St hsub hbud hk
  unfold gzraGetcSlow at HS'
  unfold gzraGetcRest at HS' ⊢
  dsimp only [gzreadTU_fn_gzgetc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzraGetcCfg,
    List.drop] at HS' ⊢
  have hg1 : gw1.gzBid = gw.gzBid := St.2.2.2.1
  have hinv1 := St.2.2.1
  have hmode1 := St.1.2.2.1
  obtain ⟨xh, hxh, hlt, hsx⟩ := gzrd_haveStruct h hinv1
  rw [hg1] at hsx
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hx0 : xh = 0
  · subst hx0
    refine vcBranch_int_eq_zero rfl ?_
    exact HS'
  have hne : BitVec.ofNat 32 xh ≠ 0 := fun hz => hx0 (by
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simpa using this)
  refine vcBranch_int_ne_zero hne ?_
  -- the facts of the non-empty read buffer
  obtain ⟨sz, ob, oblk, xOff, hszF, hsz31, hout, hob, hosz, hnx, hxle, hby⟩ :=
    gzrd_xnext_facts hinv1 hmode1 hxh hx0
  have hc := hinv1
  obtain ⟨hnd, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, want, _, _, past, _, _, skip0, err, xHave0, xPos,
    f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13, _, b2, b3, b4, b5, b6, b7, b8, b9, _⟩ := hc
  rw [hxh] at f12; cases f12
  have hsk0 : skip0 = 0 := Classical.byContradiction fun hne0 => hx0 (hSH m1 gw1 hinv1 hmode1 skip0 xh f10 hxh hne0)
  subst hsk0
  simp only [↓reduceIte] at b9
  have hog : ob ≠ gw1.gzBid := fun e => Zlib.Proof.Gzread.gzr_ne_out_pre hnd hout (by simp) e.symm
  have hx1 : 1 ≤ xh := Nat.pos_of_ne_zero hx0
  have hok_x := gzFileLayoutOK_of_init h
  obtain ⟨hPlo, hPhi, hprv⟩ := readVal_i64_of_readIntField?_schema hok_x rfl
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) rfl f13
  have hPbv : (BitVec.ofInt IntKind.i64.bits xPos).toInt = xPos := gzrd_i64_toInt hPlo hPhi
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx3 := (((by simpa using gzState_x_member hsat0 hok_x :
      StructAt prog.tags m1 gw1.gzBid 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hxh).2).withField
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (readVal_of_readField?_schema hok_x rfl (by gz_schema_field_tac) hnx)).withField
    (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hprv
  rw [hg1] at hsx3 hog
  -- x.have--;
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrp_incDec_gzFile (op := .postDec) h rfl (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hsx3
    (oldV := .int .u32 (BitVec.ofNat IntKind.u32.bits xh)) (by simp) (by decide)
    (newV := .int .u32 (BitVec.ofNat 32 (xh - 1))) (rt := .int .u32)
    (fun hq => by
      dsimp only
      refine gzrp_vcBinary_u32_add_i32 ?_
      erw [gzra_u32_dec xh hx1 hlt]; exact hq)
    (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩) (fun mA' _ hsxA hmA => ?_)
  try dsimp only
  have hobA : mA'.blocks ob = some oblk := (hmA.2.1 ob hog).trans hob
  -- x.pos++;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrp_incDec_gzFile (op := .postInc) h rfl (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) hsxA
    (oldV := .int .i64 (BitVec.ofInt IntKind.i64.bits xPos)) (by simp) (by decide)
    (newV := .int .i64 (BitVec.ofInt 64 xPos + BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt))
    (rt := .int .i64)
    (fun hq => by
      dsimp only
      refine vcBinary_i64_i32_addsub (Or.inl rfl) rfl rfl ?_ (by simp only [↓reduceIte]; exact hq)
      simp only [↓reduceIte]
      have e : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
      erw [e, hPbv]; exact gzra_i64_inc_inRange (gzra_neg63_le hPlo) (gzra_pos_inc_le b9 hx1))
    (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩) (fun mB' _ hsxB hmB => ?_)
  try dsimp only
  have hobB : mB'.blocks ob = some oblk := (hmB.2.1 ob hog).trans hobA
  -- return *(x.next)++;
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_deref_mk, gzra_vcExprR_incDec_paren_mk]
  unfold vcExprL
  refine vcExprL_member_arrow_gzFile h rfl List.not_mem_nil (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) ?_
  unfold vcIncDecPlaceFinish
  refine ⟨hsxB.blk_some, fun _ hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only
  rw [hsxB.readField (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (v := .ptr ob (Int64.ofNat xOff))
    (by simp)]
  dsimp only
  have hxo1 : xOff + 1 ≤ oblk.size := gzra_off_le hxle hosz hx1
  refine gzra_vcBinary_ptr_add_1 hobB hxo1 ?_
  obtain ⟨mC, hwr, hsxC, hmC⟩ := hsxB.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by decide) (vst_ptr (ty := .ptr (.int .u8)) ob (Int64.ofNat (xOff + 1)))
  rw [hwr]
  dsimp only
  have hmC' : MemMutRange mB' mC gw.gzBid 8 16 := hmC
  have hobC : mC.blocks ob = some oblk := (hmC'.2.1 ob hog).trans hobB
  have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) :=
    gzrp_i64_ofNat_toInt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hxo1 (Nat.le_of_lt (gzrp_blk_size_lt oblk))))
  obtain ⟨u, hu⟩ := hby 0 (Nat.pos_of_ne_zero hx0)
  obtain ⟨bv, hrd⟩ := gzra_readVal_u8_of_byte (tags := prog.tags) hobC (by rw [hxo]; omega)
    (by simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq, hxo]; omega)
    (by rw [hxo]; simpa using hu)
  unfold vcReadDerefPlace
  refine ⟨rfl, ⟨oblk, hobC⟩, fun p hp => Or.inl ?_, ?_⟩
  · simp only [List.mem_singleton] at hp; subst hp; exact fun e => hog e.symm
  rw [hrd]
  refine vcReturn_int (k := .i32) rfl ?_
  rw [hk]
  dsimp only [SymState.exitFn, List.map]
  done

end Zlib.Proof.GzreadApi
