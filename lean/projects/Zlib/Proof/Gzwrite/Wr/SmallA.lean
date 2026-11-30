import Zlib.Proof.Gzwrite.Wr.LargeG

/-! # `gz_write`, small-write loop body, part 1 (`Zlib.Proof.GzwriteWrSmallA`)

`unsigned have, copy;` and the block structure of the `for (;;)` body (`gzww_small_decls`); continuation on the
statements after the declarations (`gzwwSmallBodyRest`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The small-loop body statements after `unsigned have, copy;`. -/
def gzwwSmallBodyRest (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwSmallBody L with
  | .block ss => ss.drop 1
  | _ => []

abbrev gzwwSRegs (gz : BlockId) (b : Val) (l put : BitVec 64) (rm : Val) (hv cp : Val) : RegEnv :=
  ("copy", cp, .int .u32) :: ("have", hv, .int .u32) :: gzwwRegs gz b l put rm .undef

theorem gzww_small_decls {prog : Prog} {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {gz : BlockId} {bufPtr : Val} {l len : BitVec 64} {roomV : Val} {mm : Mem} {oss : OSState} {kk : ContPost}
    (HA : ∀ k' : ContPost, k'.onReturn = kk.onReturn →
      (∀ s, kk.normal (s.exitBlock 6 0) → k'.normal s) → (∀ s, kk.onBreak (s.exitBlock 6 0) → k'.onBreak s) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := gzwwSRegs gz bufPtr l len roomV .undef .undef, stack := [], mem := mm, os := oss }
        (gzwwSmallBodyRest L)) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
      { regs := gzwwRegs gz bufPtr l len roomV .undef, stack := [], mem := mm, os := oss } (gzwwSmallBody L) := by
  unfold gzwwSmallBodyRest at HA
  unfold gzwwSmallBody gzwwSmall at HA ⊢
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at HA ⊢
  simp only [hl0, List.contains, List.elem, List.any, Bool.false_eq_true, Bool.or_false, ↓reduceIte, List.drop]
    at HA ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  simp only [List.map]
  rw [vcDeclList_reg_none_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcDeclList_nil_mk]
  exact HA _ rfl (fun s h => h) (fun s h => h)

/-- The input buffer at offset `o` with `a` pending bytes, tight (`o + a ≤ size`), initialised. -/
def GzwwInBuf (tags : TypeEnv) (m : Mem) (gz ib : BlockId) (sz o a : Nat) : Prop :=
  readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a ∧
  readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) ∧
  o + a ≤ sz ∧ (a = 0 → o = 0) ∧
  ∀ blk, m.blocks ib = some blk → ∀ j < a, ∃ u : UInt8, blk.bytes (o + j) = .byte u

/-- The small-loop body statements after `if (avail_in == 0) next_in = in;`. -/
def gzwwSmallBodyRest2 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwSmallBody L with
  | .block ss => ss.drop 2
  | _ => []

private theorem gzww_sARF2 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

/-- `if (state->strm.avail_in == 0) state->strm.next_in = state->in;`. -/
theorem gzww_small_s1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {bufPtr : Val} {l len : BitVec 64} {roomV : Val} {mm : Mem} {oss : OSState} {k' : ContPost}
    {gwH : GzWitness} {sz : Nat}
    (hpreH : GzWriteStepPre prog gEnv m0 os0 mm oss gwH)
    (hszH : readNatField? prog.tags mm (.ptr gwH.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (htight : GzwwTight prog.tags mm gwH.gzBid)
    (H1 : ∀ m1 ib o a, FrozenGzWriteStepPost prog gEnv m0 os0 mm oss gwH m1 oss gwH → gwH.in? = some ib →
      GzwwInBuf prog.tags m1 gwH.gzBid ib sz o a →
      readNatField? prog.tags mm (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some a →
      (∀ b, b ≠ gwH.gzBid → m1.blocks b = mm.blocks b) →
      (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m1 (.ptr gwH.gzBid 0) "gz_state" fld = readField? prog.tags mm (.ptr gwH.gzBid 0) "gz_state" fld) →
      (∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
        readField? prog.tags m1 (.ptr gwH.gzBid 0) "gzFile_s" fld = readField? prog.tags mm (.ptr gwH.gzBid 0) "gzFile_s" fld) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := gzwwSRegs gwH.gzBid bufPtr l len roomV .undef .undef, stack := [], mem := m1, os := oss }
        (gzwwSmallBodyRest2 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := gzwwSRegs gwH.gzBid bufPtr l len roomV .undef .undef, stack := [], mem := mm, os := oss }
      (gzwwSmallBodyRest L) := by
  have hinvH := hpreH.2.1
  have hmodeH := hpreH.2.2.1
  obtain ⟨inBid, inBlk, hinw, hinb, h2sz, nI, aI, hni, hav, hcl⟩ := gzww_inClause_of_inv hinvH hmodeH hszH hpos
  obtain ⟨ib', inBlk', hinw', _, _, hin1⟩ := gzww_in_field hinvH hmodeH hszH hpos
  rw [hinw] at hinw'; cases hinw'
  have hok_g := gzStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hgzb := hinvH.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := hinvH
  have hzS := (by
    have := gzState_strm_member (gzState_to_structAt_empty h hgzb hpath_f) hok_s; rw [h136] at this; exact this :
    StructAt prog.tags mm gwH.gzBid 136 zStreamSchema true FieldVals.empty)
  have hzA := hzS.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).2
  have haI_lt := (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).1
  have haI_nat : (BitVec.ofNat 32 aI).toNat = aI := Nat.mod_eq_of_lt haI_lt
  unfold gzwwSmallBodyRest2 gzwwSmallBody gzwwSmall at H1
  unfold gzwwSmallBodyRest gzwwSmallBody gzwwSmall
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H1 ⊢
  simp only [hl0, List.drop] at H1 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_strm_avail_in h rfl (by decide) hzA (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_c haI_nat rfl (fun ha0 => ?_) (fun ha0 => ?_)
  · -- avail_in == 0: next_in = state->in
    subst ha0
    have hsatIn := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) (by
        unfold readField? at hin1
        rw [hok_g.fieldLayout?_some (by rfl) (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)] at hin1
        exact hin1)
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_member_arrow_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      rfl rfl (by decide) ?_
    gz_read h, hsatIn, "in"
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := mm, os := oss }) hzS
      (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl
      (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨Or.inr ⟨inBid, 0, rfl⟩, fun m1 _ hz1 hmut1 => ?_⟩
    have hmut : MemMutRange mm m1 gwH.gzBid 136 144 := by
      have e : (Int64.toInt 136).toNat = 136 := by decide
      simp only [e] at hmut1; exact hmut1
    have hni1 : readField? prog.tags m1 (.ptr gwH.gzBid 136) "z_stream_s" "next_in" = some (.ptr inBid 0) :=
      gzww_sARF2 hz1 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    have hrefl := gzw_frozenStep_refl hpreH
    obtain ⟨_, _, _, hS'⟩ := gzww_strm_store h (c' := false) hrefl hszH hpos hmut (by decide) (by decide)
      (fun hcc => by cases hcc)
    have hav1 : readNatField? prog.tags m1 (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField? at hav ⊢; rw [hS' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide))]; exact hav
    obtain ⟨F1, hG1, hX1, _⟩ := gzww_strm_store h (c' := true) hrefl hszH hpos hmut (by decide) (by decide)
      (fun _ ib' blk hib' _ => by
        rw [hinw] at hib'; cases hib'
        exact ⟨.ptr inBid 0, 0, hni1, hav1, Or.inl ⟨rfl, Or.inr ⟨0, by omega, rfl⟩⟩⟩)
    exact H1 m1 inBid 0 0 F1 hinw ⟨hav1, hni1, by omega, fun _ => rfl, fun _ _ j hj => absurd hj (by omega)⟩
      hav (fun b hb => hmut.2.1 b hb) hG1 hX1
  · -- avail_in ≠ 0: no change
    obtain ⟨nT, aT, hnT, haT, hcT⟩ := htight sz hszH hpos
    rw [hni] at hnT; cases hnT
    rw [hav] at haT; cases haT
    rcases hcl with ⟨h0, _⟩ | ⟨o, hno, hoa, hby⟩
    · exact absurd h0 ha0
    rcases hcT with h0 | ⟨ib2, o2, hno2, hoa2⟩
    · exact absurd h0 ha0
    rw [hno] at hno2
    simp only [Val.ptr.injEq] at hno2
    obtain ⟨rfl, ho⟩ := hno2
    have hsz2 := block_size_lt_2_63 inBlk
    have ho' : o = o2 := by
      have e1 := int64_ofNat_toInt_of_lt (x := o) (by omega)
      have e2 := int64_ofNat_toInt_of_lt (x := o2) (by omega)
      rw [ho] at e1; rw [e1] at e2; exact_mod_cast e2
    subst ho'
    exact H1 mm inBid o aI (gzw_frozenStep_refl hpreH) hinw
      ⟨hav, by rw [hni, hno], hoa2, fun h0 => absurd h0 ha0, fun blk hb j hj => by rw [hinb] at hb; cases hb; exact hby j hj⟩
      hav (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)

end Zlib.Proof.GzwriteWr
