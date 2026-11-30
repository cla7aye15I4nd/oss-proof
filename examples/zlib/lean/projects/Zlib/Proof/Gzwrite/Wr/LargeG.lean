import Zlib.Proof.Gzwrite.Wr.LargeF

/-! # `gz_write`, large-write loop body, part 4 (`Zlib.Proof.GzwriteWrLargeG`)

`state->x.pos += n; len -= n; if (ret == -1) { state->strm.avail_in = 0; state->strm.next_in = state->in;
return state->again ? put - len : 0; }` and the back edge: closes `GzwwLargeB6Hyp`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwwXPosFd : FieldDesc := { name := "pos", off := 16, ty := .typedef "z_off64_t" (.int .i64), sz := 8, align := 8 }
theorem gzww_field_x_pos : gzFileSchema.field? "pos" = some gzwwXPosFd := by gz_schema_field_tac

private theorem gzww_sARF {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem gzww_readable_shift {m : Mem} {b : BlockId} {o : Int64} {n k : Nat} (h : Readable m (.ptr b o) n)
    (hk : k ≤ n) : Readable m (.ptr b (Int64.ofInt (o.toInt + (k : Int)))) (n - k) := by
  obtain ⟨b1, o1, blk, he, hb, hin, hby⟩ := h
  simp only [Val.ptr.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  have hsz := block_size_lt_2_63 blk
  unfold Mem.inBounds at hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  have ht : (Int64.ofInt (o.toInt + (k : Int))).toInt = o.toInt + k := int64_ofInt_toInt (by omega) (by omega)
  refine ⟨b, _, blk, rfl, hb, ?_, fun i hi => ?_⟩
  · unfold Mem.inBounds; rw [ht]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [ht]
    have e : (o.toInt + (k : Int)).toNat + i = o.toInt.toNat + (k + i) := by omega
    rw [e]; exact hby (k + i) (by omega)

theorem gzww_vcBinary_u64_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 64}
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .u64 (a - b)) (.int .u64)) :
    vcBinary cfg tags m .sub (.int .u64 a) t1 (.int .u64 b) t2 K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hk

theorem gzww_large_b6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    (hl1 : L 1 = some (gzwwLargeAnn (GzwwLargeP prog gEnv m0 os0))) :
    GzwwLargeB6Hyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len roomV m6 os6 gw6 hstep F6 k hk l kk hkk hn nb hnb k' hk' hk'n m8 os8 gw8 r a8 bb o'
    F68 hb8 hll hsz hsk hp hav ha8 hr0 hr hbo hni hrd hdis c hc
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  obtain ⟨sz, hsz8, hpos⟩ := hsz
  obtain ⟨p, hp8, hp0, hroom⟩ := hp
  obtain ⟨boff, hbuf, hbo0, hbo1, ho'⟩ := hbo
  have hnbl : nb.toNat ≤ l.toNat := by rw [hnb]; omega
  have hcl : c.toNat ≤ l.toNat := by omega
  have hinv8 := F68.1.2.2.2.2.2.1
  have hgzb := hinv8.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := hinv8
  rw [hb8] at hpath_f hgzb
  have hok_x := gzFileLayoutOK_of_init h
  have hsat := gzState_to_structAt_empty h hgzb hpath_f
  have hsx : StructAt prog.tags m8 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 p))) :=
    (by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m8 gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hp8).2.2
  unfold gzwwLargeBodyRest6 gzwwLargeBody gzwwLargeList gzwwLarge
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  simp only [hl1, Nat.zero_add, List.contains, List.elem, Bool.false_eq_true, ↓reduceIte, List.drop]
  -- state->x.pos += n;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzwwXPosFd) h rfl List.not_mem_nil gzww_field_x_pos rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwwXPosFd) (off := 0) rfl hsx gzww_field_x_pos rfl rfl
    (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  have hpi : (BitVec.ofInt 64 p).toInt = p := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine gzww_vcBinary_i64_add_u32 rfl (by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    rw [hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega) ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m9 _ hs9 hmut9 => ?_⟩
  have e0 : (Int64.toInt 0).toNat = 0 := by decide
  rw [e0] at hmut9
  have hmut : MemMutRange m8 m9 gw8.gzBid 16 24 := by rw [hb8]; exact hmut9
  have hp9 : readIntField? prog.tags m9 (.ptr gw8.gzBid 0) "gzFile_s" "pos" = some (p + c.toNat) := by
    rw [hb8]; unfold readIntField?
    rw [gzww_sARF hs9 rfl gzww_field_x_pos (by vc_field_vals_tac)]
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits, BitVec.ofInt_toInt]
    show some (BitVec.ofInt 64 p + BitVec.ofNat 64 c.toNat).toInt = some (p + c.toNat)
    rw [BitVec.toInt_add, hpi]
    have e2 : (BitVec.ofNat 64 c.toNat).toInt = (c.toNat : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; have := c.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [e2, Int.bmod_eq_of_le (by omega) (by omega)]
  obtain ⟨F69, hG9, hS9⟩ := gzww_pos_store h (c' := false) F68 (by rw [hb8]; exact hsz8) hpos hmut
    (by rw [hb8]; exact hsk) (by rw [hb8]; exact hp8) hp9 (by omega) (by omega) (fun hcc => by cases hcc)
  rw [hb8] at hG9 hS9
  -- len -= n;
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, Val.noConfusion, gzww_vcBinary_u64_u32_sub rfl ?_⟩
  refine vcCast_u64 ⟨vst_int _, vcBindVal_u64 fun l2 hl2 => ?_⟩
  have hl2N : l2.toNat = l.toNat - c.toNat := by
    rw [hl2, BitVec.toNat_sub, BitVec.toNat_setWidth]
    have := c.isLt; have := l.isLt
    rw [Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]; omega
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  -- if (ret == -1) { … }
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
  by_cases hr1 : r = BitVec.ofInt 32 (-1)
  · subst hr1
    simp only [decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    have hok_g := gzStateLayoutOK_of_init h
    have hok_s := zStreamLayoutOK_of_init h
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have hinv9 := F69.1.2.2.2.2.2.1
    have hmode9 := F69.1.2.2.2.2.2.2.1
    have hsz9 : readNatField? prog.tags m9 (.ptr gw8.gzBid 0) "gz_state" "size" = some sz := by
      rw [hb8]; unfold readNatField? at hsz8 ⊢; rw [hG9 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz8
    obtain ⟨ib, inBlk, hinw, hin_m, _, hin9⟩ := gzww_in_field hinv9 hmode9 hsz9 hpos
    have hgzb9 := hinv9.2.1
    obtain ⟨_, _, ⟨_, _, _, hpath9⟩, _⟩ := hinv9
    rw [hb8] at hgzb9 hpath9 hin9
    have hz9 : StructAt prog.tags m9 gw.gzBid 136 zStreamSchema true FieldVals.empty := by
      have := gzState_strm_member (gzState_to_structAt_empty h hgzb9 hpath9) hok_s; rw [h136] at this; exact this
    -- state->strm.avail_in = 0;
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_member_arrow_strm_avail_in h rfl (by decide) ?_
    rw [vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 (BitVec.ofInt 32 0) from rfl]
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m9, os := os8 }) hz9
      (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl
      (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_i32_to_u32 ⟨vst_int _, fun m10 _ hz10 hmut10 => ?_⟩
    have hmutA : MemMutRange m9 m10 gw8.gzBid 144 148 := by
      have e : (Int64.toInt 136).toNat = 136 := by decide
      rw [hb8]; simp only [e] at hmut10; exact hmut10
    have hav10 : readNatField? prog.tags m10 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField?
      rw [gzww_sARF hz10 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)]; rfl
    obtain ⟨F610, hG10, _, _⟩ := gzww_strm_store h (c' := false) F69 hsz9 hpos hmutA (by decide) (by decide)
      (fun hcc => by cases hcc)
    rw [hb8] at hG10
    -- state->strm.next_in = state->in;
    dsimp only
    have hinv10 := F610.1.2.2.2.2.2.1
    have hgzb10 := hinv10.2.1
    obtain ⟨_, _, ⟨_, _, _, hpath10⟩, _⟩ := hinv10
    rw [hb8] at hgzb10 hpath10
    have hin10 : readField? prog.tags m10 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
      rw [hG10 "in" _ (by gz_schema_field_tac) (by decide)]; exact hin9
    have hsatIn := (gzState_to_structAt_empty h hgzb10 hpath10).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by
        unfold readField? at hin10
        rw [hok_g.fieldLayout?_some (by rfl) (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)] at hin10
        exact hin10)
    have hz10' : StructAt prog.tags m10 gw.gzBid 136 zStreamSchema true FieldVals.empty := by
      have := gzState_strm_member (gzState_to_structAt_empty h hgzb10 hpath10) hok_s; rw [h136] at this; exact this
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      rfl rfl (by decide) ?_
    gz_read h, hsatIn, "in"
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m10, os := os8 }) hz10'
      (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl
      (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨Or.inr ⟨ib, 0, rfl⟩, fun m11 _ hz11 hmut11 => ?_⟩
    have hmutN : MemMutRange m10 m11 gw8.gzBid 136 144 := by
      have e : (Int64.toInt 136).toNat = 136 := by decide
      rw [hb8]; simp only [e] at hmut11; exact hmut11
    have hni11 : readField? prog.tags m11 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) :=
      gzww_sARF hz11 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    have hsz10 : readNatField? prog.tags m10 (.ptr gw8.gzBid 0) "gz_state" "size" = some sz := by
      rw [hb8]; unfold readNatField? at hsz9 ⊢; rw [hG10 "size" _ (by gz_schema_field_tac) (by decide)]
      rw [hb8] at hsz9; exact hsz9
    obtain ⟨_, _, _, hS11'⟩ := gzww_strm_store h (c' := false) F610 hsz10 hpos hmutN (by decide) (by decide)
      (fun hcc => by cases hcc)
    obtain ⟨F611, hG11, _, _⟩ := gzww_strm_store h (c' := true) F610 hsz10 hpos hmutN (by decide) (by decide)
      (fun _ ib' blk hib' _ => by
        rw [hinw] at hib'; cases hib'
        refine ⟨.ptr ib 0, 0, by rw [hb8]; exact hni11, ?_, Or.inl ⟨rfl, Or.inr ⟨0, by omega, rfl⟩⟩⟩
        unfold readNatField? at hav10 ⊢
        rw [hS11' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide))]
        rw [hb8]; exact hav10)
    rw [hb8] at hG11
    have Ff := gzw_frozenStepPost_trans F6 F611
    have hsz11 : readNatField? prog.tags m11 (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
      unfold readNatField? at hsz10 ⊢; rw [hG11 "size" _ (by gz_schema_field_tac) (by decide)]
      rw [hb8] at hsz10; exact hsz10
    have hin11 : readField? prog.tags m11 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
      rw [hG11 "in" _ (by gz_schema_field_tac) (by decide)]; exact hin10
    have hav11 : readNatField? prog.tags m11 (.ptr gw8.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField? at hav10 ⊢
      rw [hS11' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide)), hb8]; exact hav10
    have hrest11 : GzWriteRest prog.tags m11 gw.gzBid :=
      gzww_rest_of_vals hsz11 hin11 hni11 (by rw [← hb8]; exact hav11) (Or.inl ⟨rfl, Or.inr ⟨0, Nat.zero_le _, rfl⟩⟩)
    -- return state->again ? put - len : 0;
    dsimp only
    have hinv11 := F611.1.2.2.2.2.2.1
    have hgzb11 := hinv11.2.1
    obtain ⟨_, _, ⟨_, _, _, hpath11⟩, _, _, _, _, _, _, again, _, _, _, _, _, _, _,
      _, _, _, _, _, fa, _⟩ := hinv11
    rw [hb8] at hgzb11 hpath11 fa
    have hsatA := (gzState_to_structAt_empty h hgzb11 hpath11).withField
      (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl fa).2.2
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk]
    gz_read h, hsatA, "again"
    by_cases ha0 : BitVec.ofInt IntKind.i32.bits again = 0
    · refine vcBranch_int_eq_zero ha0 ?_
      rw [vcExprR_lit_mk]
      refine vcReturn_int (k := .u64) rfl ?_
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk', hkk, hk, hfs]
      exact gzww_post_of_step (r := 0) hstep Ff (Nat.zero_le _) (fun _ => hrest11)
    · refine vcBranch_int_ne_zero ha0 ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      refine gzww_vcBinary_u64_sub rfl rfl ?_
      refine vcReturn_int (k := .u64) rfl ?_
      simp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk', hkk, hk, hfs]
      refine gzww_post_of_step (r := len - l2) hstep Ff ?_ (fun _ => hrest11)
      have key : ∀ (L2 Ln Lt C : Nat), L2 = Lt - C → Lt ≤ Ln → Ln < 2 ^ 64 → (2 ^ 64 - L2 + Ln) % 2 ^ 64 ≤ Ln := by
        intros; omega
      rw [BitVec.toNat_sub]; exact key _ _ _ _ hl2N hll len.isLt
  have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
    simp only [decide_eq_false_iff_not]; intro he; exact hr1 (BitVec.eq_of_toInt_eq he)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine vcBranch_int_eq_zero rfl ?_
  have hr0' : r.toInt = 0 := by
    rcases hr with h1 | h1
    · exact h1
    · exact absurd (BitVec.eq_of_toInt_eq (by rw [h1]; decide)) hr1
  have ha0 : a8 = 0 := hr0 hr0'
  subst ha0
  have hbbgz : bb ≠ gw.gzBid := fun e =>
    hdis bb (by rw [hbuf]; rfl) (Or.inl (by rw [e, ← hb8]; simp [GzWitness.ownedList]))
  have hX : (Int64.ofInt (boff.toInt + ((len.toNat - l.toNat : Nat) : Int))).toInt =
      boff.toInt + ((len.toNat - l.toNat : Nat) : Int) := int64_ofInt_toInt (by omega) (by omega)
  have hsh := gzww_readable_shift hrd hcl
  rw [ho', hX] at hsh
  have hoff2 : boff.toInt + ((len.toNat - l.toNat : Nat) : Int) + (c.toNat : Int) =
      boff.toInt + ((len.toNat - l2.toNat : Nat) : Int) := by omega
  rw [hoff2, ← hl2N] at hsh
  have hrd9 : Readable m9 (.ptr bb (Int64.ofInt (boff.toInt + ((len.toNat - l2.toNat : Nat) : Int)))) l2.toNat := by
    obtain ⟨b1, o1, blk1, he1, hb1, hin1, hby1⟩ := hsh
    simp only [Val.ptr.injEq] at he1; obtain ⟨rfl, rfl⟩ := he1
    exact ⟨_, _, blk1, rfl, by rw [hmut9.2.1 _ hbbgz]; exact hb1, hin1, hby1⟩
  refine hk'n _ ?_
  simp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.reduceSub, Nat.reduceAdd, List.drop_succ_cons,
    List.drop_zero, List.take_zero, List.map_nil, Nat.sub_self, hfs]
  refine hn l2 (.int .i32 r) m9 os8 ⟨rfl, by omega, ⟨sz, ?_, hpos⟩, ?_, ⟨p + c.toNat, by rw [← hb8]; exact hp9,
    by omega, by omega⟩, ?_, ⟨bb, boff, hbuf, hbo0, hbo1, ?_, hrd9⟩, fun gwM hgM hpM => ?_⟩ (fun hl0 => ?_)
  · unfold readNatField? at hsz8 ⊢; rw [hG9 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz8
  · unfold readIntField? at hsk ⊢; rw [hG9 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk
  · unfold readNatField? at hav ⊢; rw [hS9 "avail_in" _ (by gz_schema_field_tac)]; exact hav
  · rw [hS9 "next_in" _ (by gz_schema_field_tac), hni, ho', hX]
    have e3 : boff.toInt + ((len.toNat - l.toNat : Nat) : Int) + ((nb.toNat - 0 : Nat) : Int) =
        boff.toInt + ((len.toNat - l2.toNat : Nat) : Int) := by omega
    rw [e3]
  · have e : gwM = gw6 := gzww_gw_unique hpM.2.1 F6.1.2.2.2.2.2.1 (hgM.trans F6.1.2.2.2.1.symm) hpM.2.2.1
    subst e
    exact ⟨gw8, hb8, F69, hdis⟩
  · have key : ∀ (L2 Lt C NB : Nat), L2 = Lt - C → C = NB - 0 → NB = min Lt (2 ^ 32 - 1) → L2 ≠ 0 → L2 < Lt := by
      intros; omega
    exact key _ _ _ _ hl2N hc hnb (fun h0 => hl0 (BitVec.eq_of_toNat_eq (by simpa using h0)))

end Zlib.Proof.GzwriteWr
