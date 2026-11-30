import Zlib.Proof.Gzwrite.Wr.SmallC

/-! # `gz_write`, small-write loop body, part 4 (`Zlib.Proof.GzwriteWrSmallD`)

`state->strm.avail_in += copy; state->x.pos += copy;` after the `memcpy`: the `checkWriteIn` clause holds again
(`next_in = in + o`, `o + avail_in + copy ≤ size`, the bytes `[o, o + avail_in + copy)` initialised). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwwAvailFd : FieldDesc := { name := "avail_in", off := 8, ty := .typedef "uInt" (.int .u32), sz := 4, align := 4 }
theorem gzww_field_avail : zStreamSchema.field? "avail_in" = some gzwwAvailFd := by gz_schema_field_tac

theorem gzww_vcBinary_u32_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a + b)) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) + BitVec.ofInt 32 (↑b.toNat) = a + b by simp) ▸ hk

private theorem gzww_sARF4 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

def gzwwSmallBodyRest8 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwSmallBody L with
  | .block ss => ss.drop 8
  | _ => []

theorem gzww_small_s6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {bufPtr : Val} {l len : BitVec 64} {roomV : Val} {mm m2 : Mem} {oss : OSState} {k' : ContPost}
    {gwH : GzWitness} {ib : BlockId} {sz o a : Nat} {p : Int} {hv cp : BitVec 32}
    (F2 : FrozenGzWriteStepPostCore false prog gEnv m0 os0 mm oss gwH m2 oss gwH) (hinw : gwH.in? = some ib)
    (hsz2 : readNatField? prog.tags m2 (.ptr gwH.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hav2 : readNatField? prog.tags m2 (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some a)
    (hni2 : readField? prog.tags m2 (.ptr gwH.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hoac : o + a + cp.toNat ≤ sz)
    (hby2 : ∀ blk, m2.blocks ib = some blk → ∀ j < a + cp.toNat, ∃ u : UInt8, blk.bytes (o + j) = .byte u)
    (hsk2 : readIntField? prog.tags m2 (.ptr gwH.gzBid 0) "gz_state" "skip" = some 0)
    (hp2 : readIntField? prog.tags m2 (.ptr gwH.gzBid 0) "gzFile_s" "pos" = some p) (hp0 : 0 ≤ p)
    (hroom : (cp.toNat : Int) ≤ 2 ^ 63 - 1 - p)
    (H8 : ∀ m4, FrozenGzWriteStepPost prog gEnv m0 os0 mm oss gwH m4 oss gwH →
      readNatField? prog.tags m4 (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some (a + cp.toNat) →
      readField? prog.tags m4 (.ptr gwH.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      readIntField? prog.tags m4 (.ptr gwH.gzBid 0) "gzFile_s" "pos" = some (p + cp.toNat) →
      (∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 →
        readField? prog.tags m4 (.ptr gwH.gzBid 0) "gz_state" fld = readField? prog.tags m2 (.ptr gwH.gzBid 0) "gz_state" fld) →
      (∀ b, b ≠ gwH.gzBid → m4.blocks b = m2.blocks b) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := gzwwSRegs gwH.gzBid bufPtr l len roomV (.int .u32 hv) (.int .u32 cp), stack := [], mem := m4,
          os := oss } (gzwwSmallBodyRest8 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := gzwwSRegs gwH.gzBid bufPtr l len roomV (.int .u32 hv) (.int .u32 cp), stack := [], mem := m2,
        os := oss } (gzwwSmallBodyRest6 L) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hsz_lt := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hsz2
  have hac : a + cp.toNat < 2 ^ 32 := by omega
  have hok_s := zStreamLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hinv2 := F2.1.2.2.2.2.2.1
  have hgzb := hinv2.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath_f⟩, _⟩ := id hinv2
  have hsat := gzState_to_structAt_empty h hgzb hpath_f
  have hzA := (by
    have := gzState_strm_member hsat hok_s; rw [h136] at this; exact this :
    StructAt prog.tags m2 gwH.gzBid 136 zStreamSchema true FieldVals.empty).withField gzww_field_avail
    (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav2).2
  have hav_lt := (readVal_u32_of_readNatField?_schema hok_s rfl gzww_field_avail rfl hav2).1
  unfold gzwwSmallBodyRest8 gzwwSmallBody gzwwSmall at H8
  unfold gzwwSmallBodyRest6 gzwwSmallBody gzwwSmall
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H8 ⊢
  simp only [hl0, List.drop] at H8 ⊢
  -- state->strm.avail_in += copy;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_strm_avail_in h rfl (by decide) ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwwAvailFd) (off := 136) rfl hzA gzww_field_avail rfl rfl
    (by vc_field_vals_tac) (fun _ hp => by cases hp) ?_
  refine gzww_vcBinary_u32_add rfl rfl ?_
  refine gzww_vcCast_u32_u32 rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m3 _ hz3 hmut3 => ?_⟩
  have hmut : MemMutRange m2 m3 gwH.gzBid 144 148 := by
    have e : (Int64.toInt 136).toNat = 136 := by decide
    simp only [e] at hmut3; exact hmut3
  have hcp_lt := cp.isLt
  have hav3 : readNatField? prog.tags m3 (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some (a + cp.toNat) := by
    unfold readNatField?
    rw [gzww_sARF4 hz3 rfl gzww_field_avail (by vc_field_vals_tac)]
    show some (BitVec.ofNat 32 a + cp).toNat = some (a + cp.toNat)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt]
    congr 1; exact Nat.mod_eq_of_lt hac
  obtain ⟨_, _, _, hS3'⟩ := gzww_strm_store h (c' := false) F2 hsz2 hpos hmut (by decide) (by decide)
    (fun hc => by cases hc)
  have hni3 : readField? prog.tags m3 (.ptr gwH.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) := by
    rw [hS3' "next_in" _ (by gz_schema_field_tac) (Or.inl (by decide))]; exact hni2
  have hib_ne : gwH.gzBid ≠ ib := gzw_ne_in hinv2.1 hinw (by simp [GzWitness.ownedList])
  have hcl3 : ∀ ib' blk, gwH.in? = some ib' → m2.blocks ib' = some blk →
      ∃ nextIn availIn,
        readField? prog.tags m3 (.ptr gwH.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m3 (.ptr gwH.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o' ≤ 2 * sz, nextIn = .ptr ib' (Int64.ofNat o'))) ∨
         (∃ o' : Nat, nextIn = .ptr ib' (Int64.ofNat o') ∧ o' + availIn ≤ 2 * sz ∧
           ∀ j < availIn, ∃ u : UInt8, blk.bytes (o' + j) = .byte u)) := by
    intro ib' blk hib' hb
    rw [hinw] at hib'; cases hib'
    exact ⟨_, _, hni3, hav3, Or.inr ⟨o, rfl, by omega, fun j hj => hby2 blk hb j hj⟩⟩
  obtain ⟨F3, hG3, hX3, _⟩ := gzww_strm_store h (c' := true) F2 hsz2 hpos hmut (by decide) (by decide)
    (fun _ => hcl3)
  -- state->x.pos += copy;
  dsimp only
  have hinv3 := F3.1.2.2.2.2.2.1
  have hgzb3 := hinv3.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath3⟩, _⟩ := id hinv3
  have hp3 : readIntField? prog.tags m3 (.ptr gwH.gzBid 0) "gzFile_s" "pos" = some p := by
    unfold readIntField? at hp2 ⊢; rw [hX3 "pos" (Or.inr (Or.inr rfl))]; exact hp2
  have hsz3 : readNatField? prog.tags m3 (.ptr gwH.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz2 ⊢; rw [hG3 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz2
  have hsk3 : readIntField? prog.tags m3 (.ptr gwH.gzBid 0) "gz_state" "skip" = some 0 := by
    unfold readIntField? at hsk2 ⊢; rw [hG3 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsk2
  have hsx : StructAt prog.tags m3 gwH.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 p))) :=
    (by simpa using gzState_x_member (gzState_to_structAt_empty h hgzb3 hpath3) hok_x :
      StructAt prog.tags m3 gwH.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl hp3).2.2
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
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m4 _ hs4 hmut4 => ?_⟩
  have e0 : (Int64.toInt 0).toNat = 0 := by decide
  rw [e0] at hmut4
  have hp4 : readIntField? prog.tags m4 (.ptr gwH.gzBid 0) "gzFile_s" "pos" = some (p + cp.toNat) := by
    unfold readIntField?
    rw [gzww_sARF4 hs4 rfl gzww_field_x_pos (by vc_field_vals_tac)]
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits, BitVec.ofInt_toInt]
    show some (BitVec.ofInt 64 p + BitVec.ofNat 64 cp.toNat).toInt = some (p + cp.toNat)
    rw [BitVec.toInt_add, hpi]
    have e2 : (BitVec.ofNat 64 cp.toNat).toInt = (cp.toNat : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [e2, Int.bmod_eq_of_le (by omega) (by omega)]
  have hm3ib : m3.blocks ib = m2.blocks ib := hmut.2.1 ib (Ne.symm hib_ne)
  obtain ⟨F4, hG4, hS4⟩ := gzww_pos_store h (c' := true) F3 hsz3 hpos hmut4 hsk3 hp3 hp4 (by omega) (by omega)
    (fun _ ib' blk hib' hb => hcl3 ib' blk hib' (by rw [hinw] at hib'; cases hib'; rw [← hm3ib]; exact hb))
  dsimp only
  refine H8 m4 F4 ?_ ?_ hp4 (fun fld fd hf h24 hle => by rw [hG4 fld fd hf h24, hG3 fld fd hf hle])
    (fun b hb => by rw [hmut4.2.1 b hb, hmut.2.1 b hb])
  · unfold readNatField? at hav3 ⊢; rw [hS4 "avail_in" _ gzww_field_avail]; exact hav3
  · rw [hS4 "next_in" _ (by gz_schema_field_tac)]; exact hni3

end Zlib.Proof.GzwriteWr
