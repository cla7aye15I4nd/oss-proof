import Zlib.Proof.Gzlib.SeekTail

/-! # `gzseek64` `COPY`-Mode Branch Proof (`Zlib.Proof.GzlibSeekCopy`)
Proves `gzseek64_copy_body_vc` in an isolated module to keep elaboration RSS low. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

macro "gz_ext_args2" : tactic => `(tactic| (
  try dsimp only [CallSpec.of_ext, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    List.length, List.take, List.drop, List.zip, List.zipWith, List.map, List.reverse, List.reverseAux, List.append,
    Zlib.Proof.GzlibCore.usualArith_i8_i32, Zlib.Proof.GzlibCore.usualArith_i32_i8, Zlib.Proof.GzlibCore.usualArith_u8_i32, Zlib.Proof.GzlibCore.usualArith_i32_u8,
    Zlib.Proof.GzlibCore.usualArith_i32_i32, Zlib.Proof.GzlibCore.usualArith_u32_u32, Zlib.Proof.GzlibCore.usualArith_i32_u32, Zlib.Proof.GzlibCore.usualArith_u32_i32,
    Zlib.Proof.GzlibCore.usualArith_i64_i32, Zlib.Proof.GzlibCore.usualArith_i32_i64, Zlib.Proof.GzlibCore.usualArith_i64_u32, Zlib.Proof.GzlibCore.usualArith_u32_i64,
    Zlib.Proof.GzlibCore.usualArith_i64_i64, Zlib.Proof.GzlibCore.usualArith_i64_u64, Zlib.Proof.GzlibCore.usualArith_u64_i64,
    Zlib.Proof.GzlibCore.usualArith_u64_i32, Zlib.Proof.GzlibCore.usualArith_i32_u64, Zlib.Proof.GzlibCore.usualArith_u64_u32, Zlib.Proof.GzlibCore.usualArith_u32_u64, Zlib.Proof.GzlibCore.usualArith_u64_u64,
    Sem.ofIntCast, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  try dsimp only [promoteVariadicArg_i32, promoteVariadicArg_ptr,
    ite_signed_i32, ite_signed_i64, ite_signed_u32, ite_signed_u64,
    Zlib.Proof.GzlibCore.valIntNum_i8, Zlib.Proof.GzlibCore.valIntNum_u8, Zlib.Proof.GzlibCore.valIntNum_i16, Zlib.Proof.GzlibCore.valIntNum_u16,
    Zlib.Proof.GzlibCore.valIntNum_i32, Zlib.Proof.GzlibCore.valIntNum_u32, Zlib.Proof.GzlibCore.valIntNum_i64, Zlib.Proof.GzlibCore.valIntNum_u64, ↓reduceIte]
  repeat (first
    | rw [List.reverse_cons]
    | rw [List.reverse_nil]
    | rw [List.nil_append]
    | rw [List.cons_append]
    | rw [BitVec.ofInt_toInt]
    | rw [BitVec.ofInt_natCast]
    | rw [BitVec.ofNat_toNat]
    | rw [BitVec.setWidth_eq])
  try rfl))

set_option hygiene false in
local macro "seek_omega" : tactic => `(tactic| (
  try clear hk1; try clear specs; try clear hlu_er; try clear hlu_ls
  try clear hsat; try clear hsx; try clear hinv0; try clear hfresh; try clear hlib; try clear hgz_blk; try clear hmsg_m
  try clear hok_g; try clear hok_x; try clear hok_z; try clear h
  try dsimp only [IntKind.bits] at *
  omega))

theorem gzseek64_copy_body_vc {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {gw : GzWitness} {off0 pos0 pos1 : BitVec 64} {wh0 : BitVec 32} {k1 : ContPost}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv0 : GzStateInv prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hmr_eq : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hpos1_lo : 0 ≤ pos1.toInt) (hpos1_hi : pos1.toInt ≤ 2 ^ 63 - 1)
    (hg3 : ∀ xPos : Int, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos → xPos < 0 → pos1.toInt ≤ (2 ^ 63 - 1 : Int) + xPos)
    (hk1 : k1.onReturn = (fnEntryPost gzlibTU_fn_gzseek64 (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) m os [.ptr gw.gzBid 0, .int .i64 off0, .int .i32 wh0]).onReturn) :
    vcStmtGen true prog zlibPointerConfig (gzseek64Specs h userExt).toContracts prog.globalEnv
      (.typedef "z_off64_t" (.int .i64)) k1
      { regs := RegEnv.set [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos0, .typedef "z_off64_t" (.int .i64)),
          ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .undef, .int .u32), ("whence", .int .i32 wh0, .int .i32),
          ("offset", .int .i64 off0, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))] "pos" (.int .i64 pos1) (.typedef "z_off64_t" (.int .i64)),
        stack := [], mem := m, os := os } gzseek64CopyBody := by
  dsimp only [gzseek64CopyBody, gzseek64Tail6, gzlibTU_fn_gzseek64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.reverse, List.reverseAux, List.drop]
  let specs := gzseek64Specs h userExt
  have hlu_er : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := by
    have h1 : specs "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
      dsimp only [specs, gzseek64Specs]; rw [SpecEnv.insert_ne _ _ (by rw [(gzrewindSpec h userExt).sym_eq]; decide)]; exact (gz_errorCoreSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hlu_ls : specs.toContracts "LSEEK" = (gzlibLibcSpecEnv h userExt).toContracts "LSEEK" := by
    have h1 : specs "LSEEK" = gzlibLibcSpecEnv h userExt "LSEEK" := by
      dsimp only [specs, gzseek64Specs]; rw [SpecEnv.insert_ne _ _ (by rw [(gzrewindSpec h userExt).sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [(gz_errorCoreSpec h userExt).sym_eq]; decide)]
    simp [SpecEnv.toContracts, h1]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hgz_inv := hinv0
  rcases hgz_inv with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, -, -⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, fd, size, want, _, _, past, _, _, skip, err, xHave, xPos, f1, f2, f3, f4, -, -, f7, -, -, f10, f11, f12, f13,
    -, b2, b3, b4, b5, -, -, b8, b9, -, -, -, -, -, -⟩
  rw [hmr_eq] at f1; cases f1
  change xPos + (xHave : Int) ≤ 2 ^ 63 - 1 at b9
  have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h; have hok_z := zStreamLayoutOK_of_init h
  have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
      (((((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 7247))).set "fd" (.int .i32 (BitVec.ofInt 32 fd))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set "past" (.int .i32 (BitVec.ofInt 32 past))).set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
    (((((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hmr_eq).2.2).withField
      (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f2).2.2).withField
      (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2).withField
      (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f7).2.2).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10).2.2
  have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHave))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    ((by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl f12).2).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  have hxp_b := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  have hxh_lt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl f12
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2; exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
  have hgz_not_msg : ¬ (gw.msg? = some gw.gzBid) := fun hm => (hmb_ne gw.gzBid hm).1 rfl
  unfold vcStmtGen; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard
  dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_LSEEK ?_; try dsimp only [CTy.unqual]; rw [hlu_ls]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; unfold vcCallArgs; gz_read h, hsat, "fd"; unfold vcCallArgs
  unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  have hdiff1_b : -2 ^ 63 ≤ pos1.toInt - xPos ∧ pos1.toInt - xPos ≤ 2 ^ 63 - 1 := by by_cases hx : xPos < 0; (have := hg3 xPos f13 hx; seek_omega); seek_omega
  refine vcBinary_i64_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
  unfold vcExprR; refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  apply vcCast_u32_to_i64 rfl
  have hd1_i : (pos1 - BitVec.ofInt 64 xPos).toInt = pos1.toInt - xPos := by
    rw [BitVec.toInt_sub, hpi]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  have hxh_i : (BitVec.ofInt 64 (BitVec.ofNat 32 xHave).toNat).toInt = (xHave : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxh_lt, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
  refine vcBinary_i64_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hd1_i, hxh_i]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  refine ⟨⟨hlib.validErrno, BitVec.ofInt 32 fd, (pos1 - BitVec.ofInt 64 xPos) - BitVec.ofInt 64 (BitVec.ofNat 32 xHave).toNat, BitVec.ofInt 32 1, by gz_ext_args2⟩, ?_⟩
  rintro _ m1 os1 ⟨heo1, lret, _, rfl⟩
  have hos1 := heo1.1; subst os1; have heff1 := OSLocalEffect.of_errnoOnly_valid hlib.validErrno heo1
  dsimp only [RegEnv.lookup, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨by decide, rfl, rfl, ?_⟩
  apply vcCast_i64 rfl; refine ⟨vst_int _, vcBindVal_i64 fun lv hlv => ?_⟩
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i64_i32_cmp (Or.inl rfl) rfl rfl ?_)⟩
  have hlr : lv.toInt = lret.toInt := by rw [hlv]; change (BitVec.ofInt 64 lret.toBitVec.toInt).toInt = lret.toBitVec.toInt; simp
  rw [hlr, show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; simp only [Sem.cmpOrd]
  by_cases hlm1 : lret.toInt = -1
  · simp only [hlm1, beq_self_eq_true]; apply vcBranch_int_ne_zero (by decide)
    unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32_to_i64 rfl ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hk1, hfs]; exact ⟨⟨_, rfl⟩, rfl, Or.inl heff1⟩
  · simp only [beq_false_of_ne hlm1, Bool.false_eq_true]; apply vcBranch_int_eq_zero rfl
    let mrPre := [(gw.gzBid, 0, 4), (gw.gzBid, 88, 96), (gw.gzBid, 112, 120)]
    let mrCp := [(gw.gzBid, 0, 4), (gw.gzBid, 16, 24), (gw.gzBid, 88, 96), (gw.gzBid, 112, 136), (gw.gzBid, 144, 148)]
    have heff1r : OSLocalEffect m m1 os os mrPre (fun _ => False) (fun _ => False) (fun _ => False) :=
      heff1.mono (fun _ _ hc => False.elim (inMutRanges_nil _ _ hc)) (fun _ hc => False.elim (touchesBlock_nil _ hc)) (fun _ hc => hc) (fun _ hc => hc)
    have hsat1 := hsat.of_blocks_eq (heo1.2.2.1 gw.gzBid hgz_ne_err); have hsx1 := hsx.of_blocks_eq (heo1.2.2.1 gw.gzBid hgz_ne_err)
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]; refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m1, os := os }) hsx1 (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    apply vcCast_i32_to_u32; refine ⟨vst_int _, fun m2 _ hsx2 hmut2 => ?_⟩
    have heff2 := OSLocalEffect.step_range_mem heff1r hmut2 (Option.isSome_iff_exists.mpr hsx1.blk_some) (.head _) (by change 0 ≤ 0 + 0; omega) (by change 0 + 0 + 4 ≤ 4; omega)
    have hsat2 := hsat1.of_memMut_field hmut2 (by gz_schema_field_tac : gzStateSchema.field? "x" = some _) (by change 0 + 0 ≤ 0 + 0; omega) (by change 0 + 0 + 4 ≤ 0 + 0 + 24; omega)
    dsimp only; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; gz_write_discard h, hsat2, "eof"; apply vcCast_i32; refine ⟨vst_int _, fun m3 _ hsat3 hmut3 => ?_⟩
    have heff3 := OSLocalEffect.step_range_mem heff2 hmut3 (Option.isSome_iff_exists.mpr hsat2.blk_some) (.tail _ (.head _)) (by change 88 ≤ 0 + 88; omega) (by change 0 + 88 + 4 ≤ 96; omega)
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; gz_write_discard h, hsat3, "past"; apply vcCast_i32; refine ⟨vst_int _, fun m4 _ hsat4 hmut4 => ?_⟩
    have heff4 := OSLocalEffect.step_range_mem heff3 hmut4 (Option.isSome_iff_exists.mpr hsat3.blk_some) (.tail _ (.head _)) (by change 88 ≤ 0 + 92; omega) (by change 0 + 92 + 4 ≤ 96; omega)
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; gz_write_discard h, hsat4, "skip"; apply vcCast_i32_to_i64; refine ⟨vst_int _, fun m5 _ hsat5 hmut5 => ?_⟩
    have heff5 := OSLocalEffect.step_range_mem heff4 hmut5 (Option.isSome_iff_exists.mpr hsat4.blk_some) (.tail _ (.tail _ (.head _))) (by change 112 ≤ 0 + 112; omega) (by change 0 + 112 + 8 ≤ 120; omega)
    have hnt5 : ∀ x, x ≠ gw.gzBid → ¬ TouchesBlock mrPre x := fun x hne ⟨r, hr, hrx⟩ => by simp only [mrPre, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> exact hne hrx.symm
    have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5 os := OSLocalEffect.to_libGlobalsOk hlib heff5 (fun b hm0b _ => ⟨fun ht => by
      have hbg : b = gw.gzBid := Classical.byContradiction fun hne => hnt5 b hne ht; subst hbg; have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0, id, id, fun _ => rfl⟩) (fun _ => rfl)
    have hgz_blk5 : HeapRwBlock m5 gw.gzBid 248 8 := let ⟨blk5, hb5, hm5, _⟩ := heff5.2.2.2.2.2.1 gw.gzBid hgz_blk.choose hgz_blk.choose_spec.1 hgz_ne_err (Or.inl ⟨(gw.gzBid, 0, 4), .head _, rfl⟩) id (fun _ => rfl)
      ⟨blk5, hb5, hm5.2.2.2.1.trans hgz_blk.choose_spec.2.1, hm5.2.2.1.trans hgz_blk.choose_spec.2.2.1, hm5.1.symm ▸ hgz_blk.choose_spec.2.2.2.1, hm5.2.1.symm ▸ hgz_blk.choose_spec.2.2.2.2⟩
    have hpb_eq5 := heff5.2.2.2.2.1 gw.pathBid (Option.isSome_iff_exists.mpr ⟨pblk, hpb_m⟩) (hnt5 _ hpath_ne_gz) id id (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.pathBid (by simp [GzWitness.ownedList])).2) (fun _ => rfl)
    have hpr5 := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : ∀ r ∈ mrPre, r.2.2 ≤ fd.off ∨ fd.off + fd.sz ≤ r.2.1) => readField?_gz_of_osLocalEffect h heff5 hgz_blk.choose_spec.1 hgz_ne_err id (fun _ => rfl) hf (fun r hr _ => hd r hr)
    have herr5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "err" = some err := by
      unfold readIntField?; rw [hpr5 "err" _ (by gz_schema_field_tac) (fun r hr => by simp only [mrPre, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (dsimp only; decide))]; exact f11
    have hmsg5_eq : readField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "msg" = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" :=
      hpr5 "msg" _ (by gz_schema_field_tac) (fun r hr => by simp only [mrPre, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (dsimp only; decide))
    rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_; try dsimp only [CTy.unqual]; rw [hlu_er]
    refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm, by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
    change match Sem.coerceCallArgs m5 (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
        [(.ptr gw.gzBid 0, .ptr gzStateAnonTy), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] with
      | some coerced => _ | none => False
    rw [coerceCallArgs_gz_error_ok_null h userExt gw.gzBid, (gz_errorCoreSpec h userExt).pre_eq, (gz_errorCoreSpec h userExt).post_eq]
    refine ⟨⟨hlib5, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk5,
      fun b hb => hfresh b (by simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢; rcases hb with rfl | rfl | hm; exact Or.inl (Or.inl (Or.inl (Or.inl rfl))); exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))); exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
      by rw [hpr5 "path" _ (by gz_schema_field_tac) (fun r hr => by simp only [mrPre, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (dsimp only; decide))]; exact hpath_f,
      ⟨pblk, hpb_eq5.trans hpb_m, hpk_m, hpp_m, plen, by rwa [strlenAt_of_blocks_eq hpb_eq5]⟩, ⟨err, herr5, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl, fun _ hc => by cases hc⟩, ?_⟩
    · cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg_m; rw [hmsg5_eq]; exact Or.inl hmsg_m
      | some mb => rw [hmg] at hmsg_m; obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
                   have hmb_eq5 := heff5.2.2.2.2.1 mb (Option.isSome_iff_exists.mpr ⟨mblk, hmb⟩) (hnt5 mb (hmb_ne mb hmg).1) id id (by rw [hlib.2.2.errnoBlkEq]; exact (hfresh mb (by simp [GzWitness.ownedList, hmg])).2) (fun _ => rfl)
                   exact ⟨b2.1 (by simp [hmg]), hmsg5_eq.trans hmf, mblk, hmb_eq5.trans hmb, hmk, hmp, ml, by rwa [strlenAt_of_blocks_eq hmb_eq5]⟩
    · rintro _ m6 os6 ⟨rfl, hos6, _, _, _, gbe, _, mbe?, mbe'?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _, herr_e⟩
      subst os6; injection hargs_e with h1 hr1; subst h1; injection hst_e with hgb; subst hgb; injection hr1 with h2 hr2; cases h2; injection hr2 with h3 _; subst h3
      obtain ⟨hmbe'_none, _⟩ := hnull_e rfl; subst hmbe'_none
      have hmbe_eq : mbe? = gw.msg? := by
        cases hme : mbe? with
        | none => cases hmg : gw.msg? with | none => rfl | some mb0 => exfalso; rw [hmg] at hmsg_m; exact (hmn_e hme).elim (fun hn => by rw [hmsg5_eq, hmsg_m.choose_spec.2.2] at hn; cases hn) (fun hm4 => by rw [herr5] at hm4; cases hm4; exact b2.1 (by simp [hmg]) rfl)
        | some mb => obtain ⟨hmf5, _, _⟩ := hfr_e mb hme; cases hmg : gw.msg? with
                     | none => exfalso; rw [hmg] at hmsg_m; rw [hmsg5_eq, hmsg_m] at hmf5; cases hmf5
                     | some mb0 => rw [hmg] at hmsg_m; rw [hmsg5_eq, hmsg_m.choose_spec.2.2] at hmf5; cases hmf5; rfl
      subst hmbe_eq
      have heff6 : OSLocalEffect m m6 os os mrCp (fun _ => False) (fun _ => False) (fun b => gw.msg? = some b) :=
        OSLocalEffect.trans_subrange_free heff5 (heff_e.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun _ hc => by cases hc))
          (fun r hr => by simp only [mrPre, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl
                          · exact ⟨(gw.gzBid, 0, 4), .head _, rfl, by dsimp only; decide, by dsimp only; decide⟩
                          · exact ⟨(gw.gzBid, 88, 96), .tail _ (.tail _ (.head _)), rfl, by dsimp only; decide, by dsimp only; decide⟩
                          · exact ⟨(gw.gzBid, 112, 136), .tail _ (.tail _ (.tail _ (.head _))), rfl, by dsimp only; decide, by dsimp only; decide⟩)
          (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨(gw.gzBid, 112, 136), .tail _ (.tail _ (.tail _ (.head _))), rfl, by dsimp only; decide, by dsimp only; decide⟩)
          (fun x hx => by have hxm : gw.msg? = some x := hx; rw [hxm] at hmsg_m
                          exact ⟨Option.isSome_iff_exists.mpr ⟨_, hmsg_m.choose_spec.1.choose_spec.1⟩, hnt5 x (hmb_ne x hxm).1, by rw [hlib.2.2.errnoBlkEq]; exact (hfresh x (by simp [GzWitness.ownedList, hxm])).2⟩)
      have hgz_blk6 : HeapRwBlock m6 gw.gzBid 248 8 := let ⟨blk6, hb6, hm6, _⟩ := heff6.2.2.2.2.2.1 gw.gzBid hgz_blk.choose hgz_blk.choose_spec.1 hgz_ne_err (Or.inl ⟨(gw.gzBid, 0, 4), .head _, rfl⟩) hgz_not_msg (fun _ => rfl)
        ⟨blk6, hb6, hm6.2.2.2.1.trans hgz_blk.choose_spec.2.1, hm6.2.2.1.trans hgz_blk.choose_spec.2.2.1, hm6.1.symm ▸ hgz_blk.choose_spec.2.2.2.1, hm6.2.1.symm ▸ hgz_blk.choose_spec.2.2.2.2⟩
      have hpath6 : readField? prog.tags m6 (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) := by
        rw [readField?_gz_of_osLocalEffect h heff6 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "path" = some _) (fun r hr _ => by simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact hpath_f
      have hsat6 := gzState_to_structAt_empty h hgz_blk6 hpath6
      have hsz6 : StructAt prog.tags m6 gw.gzBid 136 zStreamSchema true FieldVals.empty := by simpa using gzState_strm_member hsat6 hok_z
      dsimp only
      rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_strm_avail_in h rfl (by decide) ?_
      rw [vcExprR_lit_mk]; refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m6, os := os }) hsz6 (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
      apply vcCast_i32_to_u32; refine ⟨vst_int _, fun m7 _ hsz7 hmut7 => ?_⟩
      have heff7 := OSLocalEffect.step_range_mem heff6 hmut7 (Option.isSome_iff_exists.mpr hsz6.blk_some) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by change 144 ≤ 136 + 8; omega) (by change 136 + 8 + 4 ≤ 148; omega)
      have hsat7 := hsat6.of_memMut_field hmut7 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _) (by change 0 + 136 ≤ 136 + 8; omega) (by change 136 + 8 + 4 ≤ 0 + 136 + 112; omega)
      have hsx7 : StructAt prog.tags m7 gw.gzBid 0 gzFileSchema true FieldVals.empty := by simpa using gzState_x_member hsat7 hok_x
      dsimp only; rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide) (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) ?_
      unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m7, os := os }) hsx7 (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
      apply vcCast_i64 rfl; refine ⟨vst_int _, fun m8 _ hsx8 hmut8 => ?_⟩
      have heff8 := OSLocalEffect.step_range_mem heff7 hmut8 (Option.isSome_iff_exists.mpr hsx7.blk_some) (.tail _ (.head _)) (by change 16 ≤ 0 + 16; omega) (by change 0 + 16 + 8 ≤ 24; omega)
      dsimp only; rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; dsimp only [RegEnv.set, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      refine ⟨rfl, by decide, Val.noConfusion, vcReturn_i64 rfl ?_⟩; dsimp only [SymState.exitFn, List.map]; rw [hk1, hfs]
      obtain ⟨e6, he6, _, _, hne6, hmsg6⟩ := herr_e; have he6_0 : e6 = 0 := hne6 rfl; subst he6_0
      obtain ⟨blk6, hb6, _⟩ := hgz_blk6; obtain ⟨blk7, hb7, _⟩ := hmut7.2.2 blk6 hb6
      have hgz_m6_m8 := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd1 : 148 ≤ fd.off ∨ fd.off + fd.sz ≤ 144) (hd2 : 24 ≤ fd.off ∨ fd.off + fd.sz ≤ 16) =>
        (readField?_gz_of_memMutRange h hmut8 hb7 hgz_ne_err hf (by change 0 + 16 + 8 ≤ _ ∨ _ ≤ 0 + 16; omega)).trans
          (readField?_gz_of_memMutRange h hmut7 hb6 hgz_ne_err hf (by change 136 + 8 + 4 ≤ _ ∨ _ ≤ 136 + 8; omega))
      have hgz_m5_m6 := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd) (hd : 136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) =>
        readField?_gz_of_osLocalEffect h heff_e hgz_blk5.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
      have hhave8 : readNatField? prog.tags m8 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 := by
        have hh2 : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 :=
          hsx2.readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl
        obtain ⟨blk2, hb2⟩ := hsx2.blk_some; obtain ⟨blk3, hb3, _⟩ := hmut3.2.2 blk2 hb2; obtain ⟨blk4, hb4, _⟩ := hmut4.2.2 blk3 hb3
        unfold readNatField? readField? at hh2 ⊢; rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq] at hh2 ⊢
        simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add] at hh2 ⊢
        have h0e : Int64.ofInt ((0 : Nat) : Int) = (0 : Int64) := rfl; rw [h0e] at hh2 ⊢
        rw [readVal_eq_of_memMutRange hmut8 hb7 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 16; omega)),
            readVal_eq_of_memMutRange hmut7 hb6 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 136 + 8; omega)),
            readVal_eq_of_osLocalEffect_ranges heff_e hgz_blk5.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by rw [sizeofTy_int]; dsimp only; decide)),
            readVal_eq_of_memMutRange hmut5 hb4 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 112; omega)),
            readVal_eq_of_memMutRange hmut4 hb3 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 92; omega)),
            readVal_eq_of_memMutRange hmut3 hb2 hgz_ne_err (by decide) (Or.inr (by rw [sizeofTy_int]; change 0 + 4 ≤ 0 + 88; omega))]; exact hh2
      have hav8 : readNatField? prog.tags m8 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 :=
        (hsz7.of_memMut_disjoint hmut8 (Or.inl (by change 0 + 16 + 8 ≤ 136; omega))).readNatField?_u32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl
      have hgz_inv8 : GzStateInv prog.tags gEnv m8 { gw with msg? := none } := by
        have hdisj : ∀ r ∈ mrCp, (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧ (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by intro r hr; simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
        refine gzStateInv_of_gz_mut (clearMsg := true) (wantN := want) (past' := 0) (skip' := 0) (err' := 0) (xHaveN := 0) (xPos' := pos1.toInt)
          h hlib hinv0 hfresh (heff8.congr_freed fun _ => by simp) rfl (fun r hr => by simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl) hdisj
          (by unfold readNatField?; rw [readField?_gz_of_osLocalEffect h heff8 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) (by gz_schema_field_tac : gzStateSchema.field? "want" = some _) (fun r hr _ => by simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))]; exact f4)
          (by unfold readIntField?; rw [hgz_m6_m8 "past" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "past" _ (by gz_schema_field_tac) (by decide)]; exact hsat5.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide))
          (by unfold readIntField?; rw [hgz_m6_m8 "skip" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hsat5.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide))
          (by unfold readIntField?; rw [hgz_m6_m8 "err" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact he6)
          hhave8 (hsx8.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) rfl)
          (fun _ => ⟨0, by unfold readIntField?; rw [hgz_m6_m8 "eof" _ (by gz_schema_field_tac) (by decide) (by decide), hgz_m5_m6 "eof" _ (by gz_schema_field_tac) (by decide)]; exact hsat5.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide), Or.inl rfl⟩)
          (by rw [hgz_m6_m8 "msg" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hmsg6)
          b3 b4 (fun sz0 hs0 => by rw [f3] at hs0; cases hs0; exact b5) ⟨Int.le_refl 0, by seek_omega, by seek_omega, by seek_omega, fun hc => by rw [hmr_eq] at hc; cases hc⟩
          (fun _ => ⟨rfl, hav8⟩) (fun _ _ _ _ => ⟨Or.inr hav8, Nat.zero_le _, Or.inl rfl⟩) (fun _ _ _ hc => by rw [hmr_eq] at hc; cases hc)
      refine ⟨⟨pos1, rfl⟩, rfl, Or.inr ⟨gw.gzBid, true, fun b => gw.msg? = some b, rfl, OSLocalEffect.ranges_to_block1 (fun r hr => by simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl) heff8, fun gw2 hbid2 hinv2 => ?_⟩⟩
      cases gzWitness_eq_of_inv hbid2.symm hinv0 hinv2
      exact ⟨hgz_inv8, fun _ hmb => gw_msg_owned_not_clear hnd hmb,
        gzStrmMsgSafe_of_osLocalEffect h heff8 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg rfl
          (fun r hr _ => by simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)),
        fun _ => ⟨gzWriteRest_of_osLocalEffect_read h heff8 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg rfl
          (fun r hr _ => by simp only [mrCp, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) hmr_eq,
          GzReadRest.of_have0 hhave8⟩⟩

end Zlib.Proof
