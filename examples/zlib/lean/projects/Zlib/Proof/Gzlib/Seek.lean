import Zlib.Proof.Gzlib.SeekRew

/-! # `gzseek64` Entry Proof & `FrozenCallSpec` (`Zlib.Proof.GzlibSeek`)
Combines `GzlibSeekRew` to prove `gzseek64_vcFn` and `gzseek64Spec`. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

set_option hygiene false in
local macro "seek_omega" : tactic => `(tactic| (
  try clear specs; try clear hret_m1_ro; try clear J_pos0
  try clear hsat; try clear hsx
  try clear hinv0; try clear hgz_blk; try clear hfresh; try clear hlib; try clear hfile
  try clear hok_g; try clear hok_x; try clear h
  try dsimp only [IntKind.bits] at *
  omega))

private theorem gzseek64_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (gzseek64Specs h userExt) gzlibTU_fn_gzseek64 (annotateCStmt {} gzlibTU_fn_gzseek64.body)
      (GzFilePre prog gEnv m0 os0 (fun rest => ∃ (off : BitVec 64) (wh : BitVec 32), rest = [.int .i64 off, .int .i32 wh]))
      (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) := by
  let specs := gzseek64Specs h userExt
  rw [vcFn_nonVoid (ty := .typedef "z_off64_t" (.int .i64)) rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, file, _, rfl, ⟨off0, wh0, rfl⟩, hfile⟩
  change vcStmt prog zlibPointerConfig specs (prog.fnStatics "gzseek64" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzseek64, List.nil_append]; dsimp only [gzlibTU_fn_gzseek64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hret_m1_ro : ∀ {r1 : RegEnv} {k1 : ContPost} (m1 : Mem) (os1 : OSState),
      OSLocalEffect m m1 os os1 [] (fun _ => False) (fun _ => False) (fun _ => False) → os1.strerrorBlk = os.strerrorBlk →
      (hk1 : k1.onReturn = (fnEntryPost gzlibTU_fn_gzseek64 (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) m os [file, .int .i64 off0, .int .i32 wh0]).onReturn := by rfl) →
      vcStmtGen true prog zlibPointerConfig specs.toContracts prog.globalEnv (.typedef "z_off64_t" (.int .i64))
        k1 { regs := r1, stack := [], mem := m1, os := os1 } (.returnStmt (some (.unary .neg (.lit 1)))) := fun m1 os1 he1 hs1 hk1 => by
    unfold vcStmtGen; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32_to_i64 rfl ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hk1, hfs]; exact ⟨⟨_, rfl⟩, hs1, Or.inl he1⟩
  have hfn_ne : file ≠ .undef := hfile.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, r, _⟩ => r ▸ Val.noConfusion)
  gz_file_entry hfn_ne
  rcases hfile with rfl | ⟨gw, rfl, hgz_inv, hfresh⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (hret_m1_ro m os (OSLocalEffect.refl m os) rfl))
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    have hinv0 := hgz_inv
    rcases hgz_inv with ⟨-, hgz_blk, ⟨_, -, -, hpath_f⟩, -,
      mode, _, _, _, _, _, past, _, _, skip, err, xHave, xPos, f1, -, -, -, -, -, f7, -, -, f10, f11, f12, f13,
      b1, -, -, -, -, b6, b7, b8, b9, -, -, -, -, -, -⟩
    change xPos + (xHave : Int) ≤ 2 ^ 63 - 1 at b9
    have hok_g := gzStateLayoutOK_of_init h; have hok_x := gzFileLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        ((((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set "past" (.int .i32 (BitVec.ofInt 32 past))).set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
      ((((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
        (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2).withField
        (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f7).2.2).withField
        (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10).2.2
    have hsx : StructAt prog.tags m gw.gzBid 0 gzFileSchema true ((FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHave))).set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
      ((by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
        (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl f12).2).withField
        (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
    have hei : (BitVec.ofInt 32 err).toInt = err := by obtain ⟨h1, h2, _⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
    have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
    obtain ⟨hsk_lo, hsk_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
    have hski : (BitVec.ofInt 64 skip).toInt = skip := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
    have hxh_lt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl f12
    -- 1. `if (state->mode != GZ_READ && state->mode != GZ_WRITE) return -1;`
    gz_cons
    refine vcStmt_if_bad_mode h rfl hsat (by vc_field_vals_tac) b1 ?_
    -- 2. `if (state->err != Z_OK && state->err != Z_BUF_ERROR) return -1;`
    gz_cons
    refine vcStmt_if_logAnd_none (P := decide (err ≠ 0)) (Q := decide (err ≠ -5))
      (by unfold vcExprR; gz_read h, hsat, "err"; unfold vcExprR; refine vcBinary_i32_ne ?_; refine ⟨?_, rfl⟩; dsimp only [IntKind.bits]; rw [hei]; simp)
      (fun _ => by unfold vcExprR; gz_read h, hsat, "err"; refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_ne ?_); refine ⟨?_, rfl⟩; dsimp only [IntKind.bits]; rw [hei]; simp)
      (fun _ _ => hret_m1_ro m os (OSLocalEffect.refl m os) rfl) (fun _ => ?_)
    -- 3. `if (whence != SEEK_SET && whence != SEEK_CUR) return -1;`
    gz_cons
    refine vcStmt_if_logAnd_none (P := decide (wh0.toInt ≠ 0)) (Q := decide (wh0.toInt ≠ 1))
      (by unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR; refine vcBinary_i32_ne ?_; refine ⟨?_, rfl⟩; dsimp only [IntKind.bits]; simp)
      (fun _ => by unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR; refine vcBinary_i32_ne ?_; refine ⟨?_, rfl⟩; dsimp only [IntKind.bits]; simp)
      (fun _ _ => hret_m1_ro m os (OSLocalEffect.refl m os) rfl) (fun _ => ?_)
    -- 4. `pos = whence == SEEK_SET ? 0 : state->x.pos + (state->past ? 0 : state->skip);`
    let J_pos0 : SymState → Prop := fun sP => ∃ pos0 : BitVec 64, -2 ^ 32 < pos0.toInt ∧ pos0.toInt ≤ 2 ^ 63 - 1 ∧
      sP = { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("pos", .int .i64 pos0, .typedef "z_off64_t" (.int .i64)),
                      ("ret", .undef, .typedef "z_off64_t" (.int .i64)), ("n", .undef, .int .u32), ("whence", .int .i32 wh0, .int .i32),
                      ("offset", .int .i64 off0, .typedef "z_off64_t" (.int .i64)), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
    refine vcStmtListGen_split1 J_pos0 (by intro _; rfl) (by intro _; rfl) ?_ ?_
    · unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
      refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR; refine vcBinary_i32_eq ?_; simp only [show (BitVec.ofInt 32 0).toInt = 0 by decide]
      by_cases hwh0 : wh0.toInt = 0
      · simp only [hwh0, decide_true, ↓reduceIte]; apply vcBranch_int_ne_zero (by decide); unfold vcExprR
        dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]; refine ⟨by decide, rfl, rfl, ?_⟩
        apply vcCast_i32_to_i64; refine ⟨vst_int _, vcBindVal_i64 fun v hv => by refine ⟨v, ?_, ?_, rfl⟩ <;> (rw [hv]; decide)⟩
      · simp only [hwh0, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
        unfold vcExprR; refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _) (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        unfold vcExprR; unfold vcExprR; gz_read h, hsat, "past"; unfold vcBranch; dsimp only [vcTruthy]
        refine ⟨fun _ => by
            unfold vcExprR
            refine vcBinary_i64_i32_addsub (Or.inl rfl) rfl rfl (by dsimp only [IntKind.bits]; rw [hpi, show (BitVec.ofInt 32 0).toInt = 0 by decide]; unfold IntKind.inRange IntKind.minVal IntKind.maxVal; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
            simp only [↓reduceIte]; dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
            refine ⟨by decide, rfl, rfl, vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun v hv => by
              dsimp only [IntKind.bits] at hv
              have hv_i : v.toInt = xPos := by
                rw [hv, BitVec.toInt_add, hpi, show (BitVec.ofInt 32 0).toInt = 0 by decide, show (BitVec.ofInt 64 0).toInt = 0 by decide, Int.add_zero]
                exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
              exact ⟨v, by seek_omega, by seek_omega, rfl⟩⟩⟩,
          fun _ => by
            gz_read h, hsat, "skip"
            refine vcBinary_i64_addsub (Or.inl rfl) rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hpi, hski]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; seek_omega) ?_
            simp only [↓reduceIte]; dsimp only [RegEnv.lookup, RegEnv.set, String.reduceBEq, Sem.assignOpToBin?, ite_bool_true, ite_bool_false, ↓reduceIte]
            refine ⟨by decide, rfl, rfl, vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun v hv => by
              have hsum : v.toInt = xPos + skip := by
                rw [hv, BitVec.toInt_add, hpi, hski]; exact Int.bmod_eq_of_le (by seek_omega) (by seek_omega)
              exact ⟨v, by seek_omega, by seek_omega, rfl⟩⟩⟩⟩
    · rintro _ ⟨pos0, hpos0_lo, hpos0_hi, rfl⟩
      exact gzseek64_tail10_vc h userExt hlib hinv0 hfresh hpos0_lo hpos0_hi rfl

private theorem gzseek64_params_scalar : ∀ q ∈ gzlibTU_fn_gzseek64.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzlibTU_fn_gzseek64, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl

noncomputable def gzseek64Spec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gzseek64
      (GzFilePre prog gEnv m0 os0 (fun rest => ∃ (off : BitVec 64) (wh : BitVec 32), rest = [.int .i64 off, .int .i32 wh]))
      (GzFileMutPost prog gEnv (fun v => ∃ r : BitVec 64, v = .int .i64 r)) :=
  gzFileMutSpec (gzseek64Specs h userExt) gzlibTU_fn_gzseek64 h.prog_fns_gzseek64 gzseek64_params_scalar (Or.inl rfl) (gzseek64_vcFn h userExt)

end Zlib.Proof
