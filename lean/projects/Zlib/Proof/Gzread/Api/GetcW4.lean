import Zlib.Proof.Gzread.Api.GetcW3
import Zlib.Proof.Gzread.Api.GetcW5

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
    {strict : Bool} {contracts : ContractEnv}
    (HS : GzraGetcSlowHyp prog gEnv m0 os0 strict contracts) :
    GzraGetcTailHyp prog gEnv m0 os0 strict contracts := by
  intro m os gw k bid hle base hba m1 gw1 hpre hgw hmode St hsub hR1 hbud hk
  have HS' := HS m os gw k bid hle base hba m1 gw1 hpre hgw hmode St hsub hR1 hbud hk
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
  have hsk0 : skip0 = 0 := Classical.byContradiction fun hne0 => hx0 ((by rw [hg1]; exact hR1 : GzReadRest prog.tags m1 gw1.gzBid) skip0 xh f10 hxh hne0)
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
  have hrn : Sem.readVal prog.tags mB' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ↑(8 : Nat))) (CTy.int IntKind.u8).ptr =
      some (.ptr ob (Int64.ofNat xOff)) :=
    hsxB.readField (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (v := .ptr ob (Int64.ofNat xOff))
      (by simp)
  rw [hrn]
  dsimp only
  have hxo1 : xOff + 1 ≤ oblk.size := gzra_off_le hxle hosz hx1
  refine gzra_vcBinary_ptr_add_1 hobB hxo1 ?_
  obtain ⟨mC, hwr, hsxC, hmC⟩ := hsxB.writeField_some (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by decide) (vst_ptr (ty := .ptr (.int .u8)) ob (Int64.ofNat (xOff + 1)))
  have hwr' : Sem.writeVal mB' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ↑(8 : Nat))) (CTy.int IntKind.u8).ptr
      (.ptr ob (Int64.ofNat (xOff + 1))) = some mC := hwr
  rw [hwr']
  dsimp only
  have hobC : mC.blocks ob = some oblk := (hmC.2.1 ob hog).trans hobB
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
  dsimp only [SymState.exitFn, List.map, fnEntryPost]
  -- the semantic step
  have hmut : MemMutRange m1 mC gw.gzBid 0 24 :=
    ((hmA.widen (Nat.zero_le _) (by decide)).trans (hmB.widen (Nat.zero_le _) (by decide))).trans
      (hmC.widen (Nat.zero_le _) (by decide))
  have hpos' : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (xPos + 1) :=
    hsxC.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
      (by erw [gzra_i64_toInt_inc (by erw [hPbv]; exact gzra_pos_inc_le b9 hx1)]; erw [hPbv])
  have hhv' : readNatField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "have" = some (xh - 1) :=
    hsxC.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
      (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
  have hnx4 : readField? prog.tags mC (.ptr gw.gzBid 0) "gzFile_s" "next" =
      some (.ptr ob (Int64.ofNat (xOff + 1))) :=
    gzrd_structAt_readField hsxC rfl gzrd_field_x_next (by simp [FieldVals.set])
  rw [← hg1] at hmut hpos' hhv' hnx4
  have hnext' : ∀ ob' xOff', readField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "next" =
      some (.ptr ob' (Int64.ofNat xOff')) →
      readField? prog.tags mC (.ptr gw1.gzBid 0) "gzFile_s" "next" = some (.ptr ob' (Int64.ofNat (xOff' + 1))) := by
    intro ob' xOff' he
    rw [hnx] at he
    simp only [Option.some.injEq, Val.ptr.injEq] at he
    obtain ⟨rfl, he2⟩ := he
    rw [hnx4, gzrd_ofNat_shift he2]
  obtain ⟨F1, hinvC, hskC⟩ := gzra_getc_fastStep h St.1 hinv1 hmut f13 hxh f10 hpos' hhv' hnext' hx0
    (gzra_pos_inc_le b9 hx1)
  -- the return
  obtain ⟨hO, hE, hS⟩ := gzra_fresh_apart hle hpre.1 hgw
  have hbS := allocAt_blocks_eq m bid hle _ _ .rw .stack base (fun _ => .undef) (gzra_getc_sz prog.tags)
    (gzra_getc_al prog.tags) hba
  have hslot := gzrd_slot (init := fun _ => .undef) hle (gzra_getc_sz prog.tags) (gzra_getc_al prog.tags) hba
  have hfp := St.2.1.1.2.2.2.2.2.2.2.2.2.2.1
  have heq1 : m1.blocks bid = (gzraGetcSlot prog.tags m bid hle base hba).blocks bid :=
    hfp.1 bid (by rw [hbS]; rfl) (fun hbad => by
      rcases hbad with h1 | h1 | h1 | h1 | h1 | h1
      all_goals (first | exact hO h1 | exact hO (hsub _ h1) | exact h1 | exact hE h1 | exact hE h1.symm | exact hS h1 | exact hS h1.symm))
  rw [hbS] at heq1
  have hbg : bid ≠ gw1.gzBid := fun e => hO (by rw [e, hg1]; simp [GzWitness.ownedList])
  have hstk : ∃ b0, mC.blocks bid = some b0 ∧ b0.kind = .stack :=
    ⟨_, (hmut.2.1 bid hbg).trans heq1, rfl⟩
  have hown : ∀ b ∈ gw.ownedList, ((gzraGetcSlot prog.tags m bid hle base hba).blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb
    rw [hslot.agree b (fun hm => by simp only [List.mem_singleton] at hm; subst hm; exact hO hb), h1]; rfl
  have FT := gzrd_frozenStep_mono (Y := fun b => b = bid) (fun b hb => hb.elim False.elim False.elim)
    (gzrd_frozenStep_trans hown St.2.1 F1)
  exact gzra_getc_retStep hslot hpre.1.1 hgw hmode FT hinvC (by rw [← hg1]; exact GzReadRest.of_skip0 hskC) hstk
    St.2.2.2.2.1 St.2.2.2.2.2 _

end Zlib.Proof.GzreadApi
