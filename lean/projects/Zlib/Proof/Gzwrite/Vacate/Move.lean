import Zlib.Proof.Gzwrite.Vacate.Tail

/-! # `gz_vacate`, segment 7: `memmove`, `strm->next_in = state->in`, final `return`
(`Zlib.Proof.GzwriteVacateMove`)

`gzVacate_move` discharges the `REST` obligation of `gzVacate_tail` from `F1`, which only speaks about
the final memory (after `memmove` into `in` and the `next_in` store). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_gt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u32 := by rfl) (ht2 : t2.intKind? = some .u32 := by rfl)
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .gt (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .u32 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

theorem gzVacate_move {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m1 : Mem} {os1 : OSState} {gz ib : BlockId} {sz a q : Nat} {blk : Block}
    {ext : ExtHandler} (MM : CallSpec prog zlibPointerConfig ext)
    (hctr : contracts "memmove" = some MM.toCallContract)
    (hMs : MM.sym = "memmove") (hMr : MM.retTy = .ptr .void)
    (hMp : MM.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hMv : MM.variadic = false)
    (hMpre : MM.pre = MemmovePre) (hMpost : MM.post = MemmovePost)
    (hmid : GzVacateMid prog m1 gz ib sz a q blk) (_ha0 : a ≠ 0)
    (F1 : ∀ m2 m3 blk1, m1.nextBlock ≤ m2.nextBlock → (∀ x, x ≠ ib → m2.blocks x = m1.blocks x) →
      m2.blocks ib = some blk1 →
      BlockWrittenAt blk blk1 0 ((List.range a).map fun i => blk.bytes ((Int64.ofNat q).toInt.toNat + i)) →
      MemMutRange m2 m3 gz 136 144 →
      readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
      ∀ r : BitVec 32, (r = 1 ∧ sz < a) ∨ (r = 0 ∧ ¬ sz < a) →
      k.onReturn (.int .i32 r) m3 os1) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
      { regs := gzVacateRegs gz, stack := [], mem := m1, os := os1 } (gzVacateBodyList.drop 5) := by
  obtain ⟨hsat0, hst0, hsz, hin, hni, hav, hib, hperm, hqa, h2sz, hne⟩ := hmid
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  have hsat := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  have hst := (hst0.withField (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      (readVal_of_readField?_schema hok_z rfl (by gz_schema_field_tac) hni)).withField
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
      (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav).2
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hav_nat : (BitVec.ofNat IntKind.u32.bits a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hav_lt
  have hsz_nat : (BitVec.ofNat IntKind.u32.bits sz).toNat = sz := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz_lt
  have hln64 : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hqT := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : q ≤ blk.size) (block_size_lt_2_63 blk))
  have hrd := readBytes_of_bounds (len := a) hib
    (inBounds_iff.mpr ⟨by rw [hqT]; omega, by rw [hqT, Int.toNat_natCast]; omega⟩)
  have hwr : Libc.validWritableRange m1 ib 0 a = true :=
    validWritableRange_iff.mpr ⟨blk, hib, hperm, inBounds_iff.mpr ⟨by decide, by
      show (0 : Int64).toInt.toNat + a ≤ blk.size; rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega⟩⟩
  dsimp only [gzVacateBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_vacate]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memmove ?_
  dsimp only [CTy.unqual]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨hMs, hMr.symm, by rw [hMp], hMv.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  gz_read h, hsat, "in"
  rw [vcCallArgs_cons_mk]
  refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcCallArgs_cons_mk]
  refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hMp, hMv]
  simp only [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    IntKind.signed, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    List.length_cons, List.length_nil, bind, Option.bind, guard, Pure.pure,
    List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux, hav_nat,
    BitVec.ofInt_natCast]
  try simp only [Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hMpre]
  refine ⟨(⟨ib, ib, 0, Int64.ofNat q, BitVec.ofNat 64 a, _, rfl,
    by show m1.readBytes ib _ (BitVec.ofNat 64 a).toNat = _; rw [hln64]; exact hrd,
    by show Libc.validWritableRange m1 ib 0 (BitVec.ofNat 64 a).toNat = true; rw [hln64]; exact hwr⟩ :
      MemmovePre _ _ _), ?_⟩
  intro rv2 m2 os2 hpo2
  rw [hMpost] at hpo2
  rcases hpo2 with ⟨bd1, bs1, od1, os1', nn1, hargs1, rfl, hos, hle1, hoth1, hwr1⟩
  subst os2
  injection hargs1 with h0 h12; injection h0 with h1 h2; subst h1 h2
  injection h12 with h3 h45; injection h3 with h4 h5; subst h4 h5
  injection h45 with h6; injection h6 with _ h7; subst h7
  have hln64' : (BitVec.ofNat IntKind.u64.bits a).toNat = a := hln64
  obtain ⟨blk1, hb1, hwa1⟩ := hwr1 blk ((List.range a).map fun i => blk.bytes ((Int64.ofNat q).toInt.toNat + i)) hib
    (by show m1.readBytes ib (Int64.ofNat q) (BitVec.ofNat 64 a).toNat = _; rw [hln64]; exact hrd)
  have hgz2 : m2.blocks gz = m1.blocks gz := hoth1 gz (Ne.symm hne)
  have hsat2 := hsat.of_blocks_eq hgz2
  have hst2 := hst.of_blocks_eq hgz2
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst2
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) rfl ?_
  gz_read h, hsat2, "in"
  refine StructAt.vc_write_match_at hst2 (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m3 _ hst3 hmut3 => ?_⟩
  have hni3 : readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0) :=
    structAt_readField?_eq_w hst3 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  have hsat3 := hsat2.of_memMut_field hmut3 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_binary_mk]
  refine sh_vcExprR_arrow hst3 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  gz_read h, hsat3, "size"
  refine vcBinary_u32_gt rfl rfl ?_
  refine vcReturn_int rfl ?_
  dsimp only [gzwKBlk, SymState.exitFn, freeStack_nil]
  refine F1 m2 m3 blk1 hle1 hoth1 hb1 hwa1 hmut3 hni3 _ ?_
  erw [hav_nat, hsz_nat]
  by_cases hlt : sz < a
  · left; refine ⟨?_, hlt⟩
    have hc : Sem.cmpOrd .gt (a : Int) (sz : Int) = true := by simp [Sem.cmpOrd]; omega
    simp only [hc, ↓reduceIte]; rfl
  · right; refine ⟨?_, hlt⟩
    have hc : Sem.cmpOrd .gt (a : Int) (sz : Int) = false := by simp [Sem.cmpOrd]; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

end Zlib.Proof
