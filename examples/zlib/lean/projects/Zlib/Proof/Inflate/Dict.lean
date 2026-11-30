import Zlib.Proof.Inflate.UpdateWindow

/-!
# Safety & Bounded-Termination Proofs for `inflateSetDictionary` and `inflateMark`
(`Zlib.Proof.InflateDict`)
-/

namespace Zlib.Proof.InflateDict

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof
  Zlib.Proof.InflateReset Zlib.Proof.InflateInit Zlib.Proof.InflateAux

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private abbrev BV32 := BitVec IntKind.i32.bits

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩))

local macro "sh_write1 " sh:ident : tactic => `(tactic|
  refine vcExprDiscard_assign_arrow_var_structAt rfl (by decide) (by decide) rfl rfl ($sh).sAt
    (by zlib_schema_field_tac) (by decide) ?_)

set_option hygiene false in
local macro "symheap_write_bu1' " sh:ident " , " hbu:ident " , " fld:term " , " fd:term : tactic => `(tactic| (
  refine SymHeap1.vc_assign_eq_by_mem_bu $sh $hbu
    (StructSchema.field?_mem (by zlib_schema_field_tac : inflateStateSchema.field? $fld = some $fd)).1
    rfl (by first | rfl | simp only [bv_toInt_zero, Int.zero_add]) (by decide)
    (fun _ hp => by cases hp)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, valIntNum, IntKind.signed, Sem.ofIntCast]; try first | rfl | decide)
    (by simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | assumption) ?_
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]
  intro m_cur $sh $hbu))

/-! ## 3. `inflateSetDictionary` (`ContractSafe`) -/

def InflateSetDictPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr dictPtr dlen, args = [strmPtr, dictPtr, .int .u32 dlen] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList ∧
       (dictPtr = .null ∨
        (Readable m dictPtr dlen.toNat ∧
         DisjointFrom dictPtr (fun b => b ∈ iw.ownedList ∨ b = sb))))

def InflateSetDictPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr dictPtr dlen r, args = [strmPtr, dictPtr, .int .u32 dlen] ∧ ret = .int .i32 r ∧
    (ROExt m m' ∨
     ∃ sb soff iw iw' alloced, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
       iw'.stBid = iw.stBid ∧
       (iw'.win? = iw.win? ∨
         (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
           (m.blocks wb).isNone = true ∧ wb ≠ sb ∧ (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk)) ∧
       (∀ b, alloced b →
         iw.win? = none ∧ iw'.win? = some b ∧ (m.blocks b).isNone = true ∧
         (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk) ∧
       LocalEffect m m' os os [] (fun b => b ∈ iw.ownedList) alloced (fun _ => False))

private def inflateSetDictAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateSetDictionary.body

private theorem inflateSetDictAnn_erase :
    inflateSetDictAnn.erase = inflateTU_fn_inflateSetDictionary.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateSetDictionary.body

private noncomputable def inflateSetDictSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
        (inflateStateCheckSpec h userExt).spec)
      (adler32_vcTermSpec h.base))
    (updatewindow_frozenSpec h userExt).spec

theorem inflateSetDict_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateSetDictSpecs h userExt)
      inflateTU_fn_inflateSetDictionary inflateSetDictAnn
      (InflateSetDictPre prog gEnv m0 os0) (InflateSetDictPost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckSpec h userExt
  let fadl : CallSpec prog zlibPointerConfig (zlibExt userExt) := adler32_vcTermSpec h.base
  let fupw := updatewindow_frozenSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hsym_adl : fadl.sym = "adler32" := rfl
  have hsym_upw : fupw.spec.sym = "updatewindow" := fupw.sym_eq
  have hctr_upw : (inflateSetDictSpecs h userExt).toContracts "updatewindow" = some fupw.spec.toCallContract := by
    dsimp only [inflateSetDictSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_upw, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_adl : (inflateSetDictSpecs h userExt).toContracts "adler32" = some fadl.toCallContract := by
    dsimp only [inflateSetDictSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_upw]; decide),
      ← hsym_adl, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateSetDictSpecs h userExt).toContracts "inflateStateCheck" = some fchk.spec.toCallContract := by
    dsimp only [inflateSetDictSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_upw]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_adl]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, dictPtr, dlen, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateSetDictionary, inflateSetDictAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- Declarations: `struct inflate_state FAR *state; unsigned long dictid; int ret;`
  vc_decl_state
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]; refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]; refine ⟨by decide, by decide, rfl, ?_⟩
  -- `if (inflateStateCheck(strm) || dictionary == Z_NULL) return Z_STREAM_ERROR;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  rcases hst_or with rfl | ⟨sb, soff, iw, rfl, hiw, hsb_not_own, hfresh, hdict_or⟩
  · refine vcExprR_logOr_true ?_
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps
    have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩; exact hr; simp [InflateStateInv, readField?] at hbad
    subst hrv1
    refine ⟨(1 : BV32) ≠ 0, rfl, by decide, fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    exact ⟨⟨by decide, by decide⟩, rfl, hlib', .null, dictPtr, dlen, _, rfl, rfl, Or.inl (MemUnchanged.roExt hmu)⟩
  · -- Live stream!
    have hco_chk : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [vcExprR_logOr_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
    dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
    refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
    vc_steps; rw [hco_chk]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩; cases hbad; exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rcases hdict_or with rfl | ⟨hread_d, hdisj_d⟩
    · vc_steps
      refine ⟨fun _ => ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩, fun hc => False.elim (hc (by decide))⟩
      vc_steps
      exact ⟨⟨by decide, by decide⟩, rfl, hlib', .ptr sb soff, .null, dlen, _, rfl, rfl, Or.inl (MemUnchanged.roExt hmu)⟩
    · rcases hread_d with ⟨db, doff, dblk, rfl, hdb, hdin, hdconcr⟩
      vc_steps
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩⟩
      have hok_s := zStreamLayoutOK_of_init h
      have hok_i := inflateStateLayoutOK_of_init h
      have hcomp_i := inflateStateSchemaComplete_of_init h
      -- `state = (struct inflate_state FAR *)strm->state;`
      vc_step; try rw [vcExprR_cast_mk]
      refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide)
        ((readField?_congr_block prog.tags (hmu.2 sb)).trans hiw.2.2.1) ?_
      dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
        vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?, vcBindVal]
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
      rintro _ rfl
      -- Read `wrap`, `mode`, `check`, `wbits`
      rcases hiw.2.2.2.2.2.2.2.1 with ⟨mode0, hm0_f, hm0_lo, hm0_hi⟩
      rcases hiw.2.2.2.2.2.2.2.2.2.1 with ⟨wrap0, hwr0_f, hwr0_lo, hwr0_hi, hwr0_ne4⟩
      rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨check0, hck0_f⟩
      rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
        ⟨_, wbits0, _, _, _, wrap_i, _, mode_i, _, hwbits0_f, _, _, _, hwrap_i, _, hmode_i,
         _, _, _, hwrap_imp, hmode_imp, _⟩
      have hwr_eq : wrap_i = wrap0 := Option.some.inj (hwrap_i.symm.trans hwr0_f); subst wrap_i
      have hmd_eq : mode_i = mode0 := Option.some.inj (hmode_i.symm.trans hm0_f); subst mode_i
      obtain ⟨hmd_lt32, hmd_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hm0_f
      obtain ⟨hck_lt64, hck_rf⟩ := readField?_u64_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hck0_f
      obtain ⟨_, _, hwr_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwr0_f
      have hfl_wr : fieldLayout? prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
        hok_i.fieldLayoutSome ⟨"wrap", 16, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "wrap") (by zlib_schema_field_tac)).1
      have hwr_rf : readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "wrap" =
          some (.int .i32 (BitVec.ofInt IntKind.i32.bits wrap0)) := by
        unfold readField?; rw [hfl_wr]; simpa [bind, Option.bind] using hwr_rv
      -- `if (state->wrap != 0 && state->mode != DICT) return Z_STREAM_ERROR;`
      by_cases hbad_st : wrap0 ≠ 0 ∧ mode0 ≠ 16190
      · rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        refine vcExprR_logAnd_true ?_ ?_
        · rw [vcExprR_binary_mk]
          refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
            (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwr_rf) ?_
          vc_steps
          have hwr_toInt : (BitVec.ofInt IntKind.i32.bits wrap0).toInt = wrap0 := by
            dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
          rw [hwr_toInt, decide_eq_true (by simp [bne_iff_ne]; omega)]
          exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
        · rw [vcExprR_binary_mk]
          refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
            (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hmd_rf) ?_
          refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_DICT ?_
          vc_steps
          rw [show (BitVec.ofNat IntKind.u32.bits mode0).toNat = mode0 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmd_lt32,
              show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16190).toInt).toNat = 16190 from by decide,
              decide_eq_true (by simp [bne_iff_ne]; omega)]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          vc_steps
          exact ⟨⟨by decide, by decide⟩, rfl, hlib', .ptr sb soff, .ptr db doff, dlen, _, rfl, rfl, Or.inl (MemUnchanged.roExt hmu)⟩
      · -- `wrap0 = 0 ∨ mode0 = DICT` -> `8 ≤ wbits0`!
        have hwbits_ge8 : 8 ≤ wbits0 := by
          by_cases h0 : wrap0 = 0
          · exact hwrap_imp h0
          · have hm_dict : mode0 = 16190 := Classical.byContradiction fun hne => hbad_st ⟨h0, hne⟩
            exact hmode_imp (by omega)
        -- Step past `if (state->wrap != 0 && state->mode != DICT) return Z_STREAM_ERROR;`
        let regs_sd : Val → List (String × Val × CTy) := fun didVal =>
          [("ret", .undef, .int .i32),
           ("dictid", didVal, .int .u64),
           ("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
           ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
           ("dictionary", .ptr db doff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
           ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
        refine vcStmtListGen_if_join
          (fun s' => s' = { regs := regs_sd .undef, stack := [], mem := m_chk, os := os }) ?_ ?_
        · by_cases hwr_z : wrap0 = 0
          · refine vcExprR_logAnd_false ?_
            rw [vcExprR_binary_mk]
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwr_rf) ?_
            rw [hwr_z]; vc_steps
            exact ⟨(0 : BV32) ≠ 0, rfl, fun hc => hc rfl, ⟨fun hc => False.elim (hc rfl), fun _ => rfl⟩⟩
          · have hm_dict : mode0 = 16190 := Classical.byContradiction fun hne => hbad_st ⟨hwr_z, hne⟩
            refine vcExprR_logAnd_true ?_ ?_
            · rw [vcExprR_binary_mk]
              refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwr_rf) ?_
              vc_steps
              have hwr_toInt : (BitVec.ofInt IntKind.i32.bits wrap0).toInt = wrap0 := by
                dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
              rw [hwr_toInt, decide_eq_true (by simp [bne_iff_ne]; omega)]
              exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
            · rw [vcExprR_binary_mk]
              refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hmd_rf) ?_
              refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_DICT ?_
              vc_steps
              rw [hm_dict, show (BitVec.ofNat IntKind.u32.bits 16190).toNat = 16190 from by decide,
                  show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16190).toInt).toNat = 16190 from by decide,
                  decide_eq_false (by decide)]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨fun hc => False.elim (hc rfl), fun _ => rfl⟩⟩
        · rintro s' rfl
          -- Join after `if (state->mode == DICT) { dictid = adler32(...); dictid = adler32(...); if (dictid != state->check) return Z_DATA_ERROR; }`
          refine vcStmtListGen_if_join
            (fun s' => ∃ didVal, s'.regs = regs_sd didVal ∧ s'.stack = [] ∧ s'.os = os ∧ ROExt m s'.mem) ?_ ?_
          · dsimp only [regs_sd]
            rw [vcExprR_binary_mk]
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hmd_rf) ?_
            refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_DICT ?_
            vc_steps
            rw [show (BitVec.ofNat IntKind.u32.bits mode0).toNat = mode0 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hmd_lt32,
                show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16190).toInt).toNat = 16190 from by decide]
            by_cases hmd_eq : mode0 = 16190
            · rw [decide_eq_true (by simp [beq_iff_eq]; omega)]
              refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
              dsimp only [kJoinOf]
              -- `dictid = adler32(0L, Z_NULL, 0);`
              have hec_adl : Sem.enumConst? prog.tags "adler32" = none := by
                rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
              rw [h.base.gEnv_lookup_none "adler32" (by decide), hec_adl, h.prog_fnProtos_adler32]
              dsimp only [CTy.unqual]
              change match (inflateSetDictSpecs h userExt).toContracts "adler32" with | none => False | some spec => _
              rw [hctr_adl]; dsimp only [CallSpec.toCallContract]
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              have hco_a1 : Sem.coerceCallArgs m_chk fadl.paramTys fadl.variadic
                  [(.int .i64 0, .int .i64), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] =
                  some [.int .u64 0, .null, .int .u32 0] := by
                have hp_a : fadl.paramTys = [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), .typedef "uInt" (.int .u32)] := rfl
                have hv_a : fadl.variadic = false := rfl
                rw [hp_a, hv_a]; simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast]
              rw [hco_a1]; dsimp only
              refine ⟨⟨0, .null, 0, rfl, Or.inl rfl, fun h => by simp at h, fun _ => Or.inl rfl⟩, ?_⟩
              intro rv_a1 m_a1 os_a1 ⟨hos_a1, hro_a1, bv1, hrv_a1⟩
              let bv1' : BitVec IntKind.u64.bits := bv1
              have hrv_a1' : rv_a1 = .int .u64 bv1' := hrv_a1
              subst os_a1; subst hrv_a1'
              dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
                Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
                vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?]
              refine ⟨⟨_, rfl⟩, ?_⟩; vc_bind
              have hbv1_id : BitVec.ofInt IntKind.u64.bits (valIntNum IntKind.u64 bv1') = bv1' := by
                apply BitVec.eq_of_toNat_eq
                simp only [valIntNum, IntKind.signed, IntKind.bits]
                exact Nat.mod_eq_of_lt bv1'.isLt
              rw [hbv1_id]
              -- `dictid = adler32(dictid, dictionary, dictLength);`
              rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
              simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
                decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, vcDiscardAssignVarCont_some]
              rw [vcExprR_call_mk]
              refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_adler32 ?_
              dsimp only [CTy.unqual]
              try change match (inflateSetDictSpecs h userExt).toContracts "adler32" with | none => False | some spec => _
              rw [hctr_adl]; dsimp only [CallSpec.toCallContract]
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              vc_steps
              have hdlen_id : BitVec.ofInt IntKind.u32.bits (dlen.toNat : Int) = dlen := by
                apply BitVec.eq_of_toNat_eq
                simp only [IntKind.bits]; exact Nat.mod_eq_of_lt dlen.isLt
              have hco_a2 : Sem.coerceCallArgs m_a1 (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys
                  (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic
                  [(.int .u64 bv1', .int .u64),
                   (.ptr db doff, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
                   (.int .u32 dlen, .int .u32)] =
                  some [.int .u64 bv1', .ptr db doff, .int .u32 dlen] := by
                have hp_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).paramTys = [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), .typedef "uInt" (.int .u32)] := rfl
                have hv_a : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).variadic = false := rfl
                rw [hp_a, hv_a]
                simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, hdlen_id]
              rw [hco_a2]; dsimp only
              have hro01 : ROExt m m_a1 := (MemUnchanged.roExt hmu).trans hro_a1
              have hread_a1 : Readable m_a1 (.ptr db doff) dlen.toNat :=
                ⟨db, doff, dblk, rfl, (hro01.2.1 db (lt_nextBlock_of_some hdb)).trans hdb, hdin, hdconcr⟩
              refine ⟨⟨bv1, .ptr db doff, dlen, rfl, Or.inr ⟨db, doff, rfl⟩,
                fun h1 => by rwa [← h1], fun _ => Or.inr (Or.inr hread_a1)⟩, ?_⟩
              intro rv_a2 m_a2 os_a2 ⟨hos_a2, hro_a2, bv2, hrv_a2⟩
              let bv2' : BitVec IntKind.u64.bits := bv2
              have hrv_a2' : rv_a2 = .int .u64 bv2' := hrv_a2
              subst os_a2; subst hrv_a2'
              have hro02 : ROExt m m_a2 := hro01.trans hro_a2
              dsimp only [vcPureCast?, vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
                Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
                vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, Sem.assignOpToBin?]
              simp only [string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
              refine ⟨⟨_, rfl⟩, ?_⟩; vc_bind
              have hbv2_id : BitVec.ofInt IntKind.u64.bits (bv2'.toNat : Int) = bv2' := by
                dsimp only [IntKind.bits]
                rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              rw [hbv2_id]
              -- `if (dictid != state->check) return Z_DATA_ERROR;`
              rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk,
                  show RegEnv.lookup _ "dictid" = some (.int .u64 bv2', .int .u64) from rfl, vcVarCont_some]
              refine ⟨rfl, nofun, nofun, ?_⟩
              obtain ⟨_, hstb0, _⟩ := hiw.1
              refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
                (by zlib_schema_field_tac) (by decide)
                ((readField?_congr_block prog.tags (hro02.2.1 iw.stBid (lt_nextBlock_of_some hstb0))).trans hck_rf) ?_
              vc_steps
              refine ⟨fun _ => ?_, fun _ => ?_⟩
              · vc_steps
                exact ⟨⟨by decide, by decide⟩, rfl, LibGlobalsOk.of_roExt hlib hro02,
                  .ptr sb soff, .ptr db doff, dlen, _, rfl, rfl, Or.inl hro02⟩
              · refine ⟨.int .u64 bv2, ?_⟩
                dsimp only [bv2', regs_sd, SymState.exitBlock]
                simp [hro02]
            · rw [decide_eq_false (by simp [beq_iff_eq]; omega)]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨.undef, by simp [MemUnchanged.roExt hmu]⟩⟩
          · -- Continuation: `ret = updatewindow(strm, dictionary + dictLength, dictLength); ...`
            rintro ⟨regs1, stk1, m1, os1⟩ ⟨didVal, hregs1, hstk1, hos1, hro1⟩
            dsimp only at hregs1 hstk1 hos1 hro1
            rw [hregs1, hstk1, hos1]; dsimp only [regs_sd]
            have hm1_db : m1.blocks db = some dblk := (hro1.2.1 db (lt_nextBlock_of_some hdb)).trans hdb
            have h0_doff : 0 ≤ doff.toInt := (inBounds_iff.mp hdin).1
            have hsz_doff : doff.toInt.toNat + dlen.toNat ≤ dblk.size := (inBounds_iff.mp hdin).2
            have hlim_d := dblk.sizeLt; rw [ptrDiffLimit_val] at hlim_d
            -- `ret = updatewindow(strm, dictionary + dictLength, dictLength);`
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [RegEnv.lookup_cons, string_beq_eq_decide,
              decide_true, ↓reduceIte, vcDiscardAssignVarCont_some]
            rw [vcExprR_call_mk]
            refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_updatewindow ?_
            dsimp only [CTy.unqual]
            try change match (inflateSetDictSpecs h userExt).toContracts "updatewindow" with | none => False | some spec => _
            rw [hctr_upw]; dsimp only [CallSpec.toCallContract]
            refine ⟨fupw.sym_eq.symm, fupw.retTy_eq.symm, by rw [fupw.paramTys_eq], fupw.variadic_eq.symm, ?_⟩
            rw [fupw.retTy_eq, fupw.paramTys_eq, fupw.variadic_eq, fupw.pre_eq, fupw.post_eq]
            generalize (inflateSetDictSpecs h userExt).toContracts = ctrs_sd
            unfold vcCallArgs
            rw [vcExprR_var_mk, show RegEnv.lookup _ "strm" = some (.ptr sb soff, _) from rfl, vcVarCont_some]
            refine ⟨rfl, nofun, nofun, ?_⟩
            unfold vcCallArgs
            rw [vcExprR_binary_mk]; vc_step; vc_steps
            simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
              Bool.true_or, Bool.false_eq_true, ↓reduceIte, Option.map]
            have hdict_add : Sem.evalPtrAdd zlibPointerConfig prog.tags m1 (.ptr db doff)
                (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) (dlen.toNat : Int) =
                some (.ptr db (Int64.ofInt (doff.toInt + dlen.toNat))) := by
              by_cases hkz : ((dlen.toNat : Int) == 0 && zlibPointerConfig.allowAddZeroAny)
              · have hz : dlen.toNat = 0 := by simp at hkz; exact hkz.1
                simp [hz, Sem.evalPtrAdd, zlibPointerConfig]
              · have hkz_f : ((dlen.toNat : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
                have hsz1 : sizeofTy prog.tags (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 1 := by
                  rw [← sizeofTy_unqual]; simp [CTy.unqual, IntKind.bytes, IntKind.bits]
                unfold Sem.evalPtrAdd
                simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hm1_db, hsz1, bind, Option.bind, guard, Pure.pure]
                have hg : 0 ≤ doff.toInt + (dlen.toNat : Int) ∧
                    doff.toInt + (dlen.toNat : Int) ≤ (dblk.size : Int) := by omega
                simp [hg]
            rw [hdict_add]; dsimp only
            let eoff : Int64 := Int64.ofInt (doff.toInt + dlen.toNat)
            have heoff_toInt : eoff.toInt = doff.toInt + dlen.toNat := int64_ofInt_toInt (by omega) (by omega)
            have hdlen_id : BitVec.ofInt IntKind.u32.bits (dlen.toNat : Int) = dlen := by
              apply BitVec.eq_of_toNat_eq
              simp only [IntKind.bits]; exact Nat.mod_eq_of_lt dlen.isLt
            have hco_upw : Sem.coerceCallArgs m1 (List.map (fun x => x.ty) inflateTU_fn_updatewindow.params) inflateTU_fn_updatewindow.variadic
                [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s"))),
                 (.ptr db (Int64.ofInt (doff.toInt + ↑dlen.toNat)), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))),
                 (.int .u32 dlen, .int .u32)] =
                some [.ptr sb soff, .ptr db eoff, .int .u32 dlen] := by
              simp [eoff, inflateTU_fn_updatewindow, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, Sem.ofIntCast, hdlen_id]
            rw [hco_upw]; dsimp only
            have hsb_some0 : (m.blocks sb).isSome = true := by
              have hst_f := hiw.2.2.1
              cases hsb_b : m.blocks sb with
              | some _ => rfl
              | none =>
                exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
                cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
                | none => simp [hfl] at hst_f
                | some fl =>
                  simp only [hfl, bind, Option.bind] at hst_f
                  cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
                  exact hsb_not_own (hst_f.1 ▸ by simp [InflateWitness.ownedList])
            have hiw1 : InflateStateInv prog.tags gEnv m1 (.ptr sb soff) iw := InflateStateInv.roExt rfl hsb_some0 hro1 hiw
            obtain ⟨_, hstb0, _⟩ := hiw.1
            have hsub_back : Int64.ofInt (eoff.toInt - dlen.toNat) = doff := by
              rw [heoff_toInt]; simp [Int64.ofInt_toInt]
            refine ⟨⟨LibGlobalsOk.of_roExt hlib hro1, .ptr sb soff, sb, soff, .ptr db eoff, dlen, iw,
              rfl, rfl, hiw1,
              ⟨wbits0, (readNatField?_congr_block prog.tags (hro1.2.1 iw.stBid (lt_nextBlock_of_some hstb0))).trans hwbits0_f, hwbits_ge8⟩,
              hsb_not_own, hfresh, db, eoff, rfl, by omega,
              by rw [hsub_back]; exact ⟨db, doff, dblk, rfl, hm1_db, hdin, hdconcr⟩,
              Or.inr (fun hm => hdisj_d db rfl (Or.inl hm)),
              Or.inr (fun heq => hdisj_d db rfl (Or.inr heq))⟩, ?_⟩
            intro rv_u m2 os2 hpo_u
            try rw [fupw.post_eq] at hpo_u
            rcases hpo_u with ⟨⟨hos2, hlib2, _, _, _, _, _, iw_u, ru, hargs_u, hsp_u, hiw_u, rfl, _, hres_u⟩,
              sb2, so2, iw_u2, mb_u, alloc_u, hhd_u, hiw_u2, heff_u, hmb_u, hall_u⟩
            subst os2
            injection hargs_u with ha1 _; subst ha1; injection hsp_u with h1 h2; subst h1 h2
            simp only [List.head?, Option.some.injEq] at hhd_u; injection hhd_u with h3 h4; subst h3 h4
            have hiw_u_eq := (hiw_u.toPreReset.unique hiw1.toPreReset).symm; subst hiw_u_eq
            have hiw_u2_eq := (hiw_u2.toPreReset.unique hiw1.toPreReset).symm; subst hiw_u2_eq
            have heff12 : LocalEffect m m2 os os [] (fun b => b ∈ iw.ownedList) alloc_u (fun _ => False) :=
              LocalEffect.step_roExt_left hro1
                (le_to_mb (fun _ ht => uw_touch_owned ht) (fun b hb => win_owned (hmb_u b hb)) (fun _ h => h) heff_u)
            have hall_none0 : ∀ b, alloc_u b → (m.blocks b).isNone = true := by
              intro b ha
              have h1 := (hall_u b ha).1
              rw [Option.isNone_iff_eq_none] at h1 ⊢
              cases hm0 : m.blocks b with
              | none => rfl
              | some blk0 => rw [(hro1.2.1 b (lt_nextBlock_of_some hm0)).trans hm0] at h1; cases h1
            vc_steps; refine ⟨⟨_, rfl⟩, ?_⟩; try vc_bind
            rcases hres_u with ⟨hr0, iw', hsteq, hwr, hiw2', _, _⟩ | ⟨hr1, hiw2', _, _⟩
            · -- `ret == 0`: `state->havedict = 1; return Z_OK;`
              have hrz : ru = 0 := BitVec.eq_of_toInt_eq (by simpa using hr0); subst hrz
              refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
              have sh2 := SymHeap1.init (os := os) (hsteq ▸ hiw2'.to_structAt_empty h)
              have hbu2 : BytesOutside m2 m2 iw.stBid 0 inflateStateSchema [] :=
                fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
              sh_write1 sh2; vc_step
              symheap_write_bu1' sh2 , hbu2 , "havedict" , ⟨"havedict", 24, .int .i32, 4, 4⟩
              vc_steps
              have heff_fin := heff12.trans_symHeap1_st sh2.eff hall_none0
              have hsb_some2 : (m2.blocks sb).isSome = true := by
                have hst_f := hiw2'.2.2.1
                cases hsb_b : m2.blocks sb with
                | some _ => rfl
                | none =>
                  exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
                  cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
                  | none => simp [hfl] at hst_f
                  | some fl =>
                    simp only [hfl, bind, Option.bind] at hst_f
                    cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
                    exact hsb_not_own (by simp [InflateWitness.ownedList, ← hsteq, hst_f.1])
              have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
              have hsb_eq23 : m_cur.blocks sb = m2.blocks sb :=
                sh2.eff.2.2.1 sb hsb_some2 (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb_st hrb.symm) id id
              have hroG23 : ∀ b blk, m2.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m_cur.blocks b = m2.blocks b := by
                intro b blk hbm hgl _
                have hne : b ≠ iw.stBid := fun heq => by
                  obtain ⟨_, hstb2, hstk2, _⟩ := hiw2'.1; rw [hsteq] at hstb2
                  subst heq; rw [hstb2] at hbm; cases hbm; rw [hgl] at hstk2; cases hstk2
                exact sh2.eff.2.2.1 b (by simp [hbm]) (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne hrb.symm) id id
              have hoth23 : ∀ fld, fld ≠ "havedict" →
                  readField? prog.tags m_cur (.ptr iw'.stBid 0) "inflate_state" fld =
                    readField? prog.tags m2 (.ptr iw'.stBid 0) "inflate_state" fld :=
                fun fld hne => hsteq ▸ sh2.readField?_unchanged hcomp_i rfl (by simpa using hne)
              have hun23 : ∀ fld, fld ≠ "havedict" →
                  readNatField? prog.tags m_cur (.ptr iw'.stBid 0) "inflate_state" fld =
                    readNatField? prog.tags m2 (.ptr iw'.stBid 0) "inflate_state" fld := by
                intro fld hn; unfold readNatField?; rw [hoth23 fld hn]
              have hui23 : ∀ fld, fld ≠ "havedict" →
                  readIntField? prog.tags m_cur (.ptr iw'.stBid 0) "inflate_state" fld =
                    readIntField? prog.tags m2 (.ptr iw'.stBid 0) "inflate_state" fld := by
                intro fld hn; unfold readIntField?; rw [hoth23 fld hn]
              have hbytes23 : ∀ stblk stblk', m2.blocks iw'.stBid = some stblk → m_cur.blocks iw'.stBid = some stblk' →
                  BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i := by
                intro stblk stblk' h1 h2; rw [hsteq] at h1 h2
                obtain ⟨sb', hsb', hmeta, _⟩ := sh2.eff.2.2.2.1 iw.stBid stblk h1 (Or.inl ⟨_, .head _, rfl⟩) id
                rw [h2] at hsb'; cases hsb'
                refine ⟨hmeta, fun i hlo hhi => hbu2 h1 h2 i ?_⟩
                rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
                simp only [List.mem_singleton] at hf_w
                have hfeq := hok_i.field?_of_mem hf_m; rw [hf_w] at hfeq
                have hfd : inflateStateSchema.field? "havedict" = some ⟨"havedict", 24, .int .i32, 4, 4⟩ := by zlib_schema_field_tac
                rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
              obtain ⟨stblk2, hstb2, _⟩ := hiw2'.1
              obtain ⟨stblk3, hstb3, _, _⟩ := sh2.eff.2.2.2.1 iw.stBid stblk2 (hsteq ▸ hstb2) (Or.inl ⟨_, .head _, rfl⟩) id
              rcases hiw2'.2.2.2.2.2.2.2.1 with ⟨md2, hmd2_f, hmd2_lo, hmd2_hi⟩
              rcases hiw2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
                ⟨hd2, bt2, _, _, _, _, _, _, _, _, _, _, _, _, hhd2, hbt2, hbt2_le, _⟩
              have hiw3' : InflateStateInv prog.tags gEnv m_cur (.ptr sb soff) iw' :=
                InflateStateInv.preserve_low_state_only hiw2' rfl hiw2'.2.1 hsb_eq23 hroG23 hbytes23 ⟨stblk3, hsteq ▸ hstb3⟩
                  ⟨md2, (hun23 "mode" (by decide)).trans hmd2_f, hmd2_lo, hmd2_hi.1, fun _ => hun23 "mode" (by decide)⟩
                  (fun fld hm => hoth23 fld (by intro heq; subst heq; simp at hm))
                  (by simpa [hoth23 "head" (by decide)] using hiw2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                  ⟨1, hsteq ▸ sh2.sAt.readIntField?_i32 (bv := 1) (hz := rfl)⟩
                  ⟨hd2, bt2, (hun23 "hold" (by decide)).trans hhd2, (hun23 "bits" (by decide)).trans hbt2, hbt2_le⟩
                  (by
                    rcases hiw2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
                      ⟨rb, wb, ws, wh, wn, wr, rw_, md, f1, f2, f3, f4, f5, f6, f7, f8, b1, b2, b3, b4, b5, hwm⟩
                    refine ⟨rb, wb, ws, wh, wn, wr, rw_, md,
                      (hun23 "reqbits" (by decide)).trans f1, (hun23 "wbits" (by decide)).trans f2,
                      (hun23 "wsize" (by decide)).trans f3, (hun23 "whave" (by decide)).trans f4,
                      (hun23 "wnext" (by decide)).trans f5, (hui23 "wrap" (by decide)).trans f6,
                      (hui23 "reqwrap" (by decide)).trans f7, (hun23 "mode" (by decide)).trans f8,
                      b1, b2, b3, b4, b5, ?_⟩
                    cases hw : iw'.win? with
                    | none => rw [hw] at hwm; exact ⟨(hoth23 "window" (by decide)).trans hwm.1, hwm.2⟩
                    | some wbid =>
                      rw [hw] at hwm; rcases hwm with ⟨c1, c2, hwf, wblk, hmwb, rest⟩
                      have hne_wb_st : wbid ≠ iw.stBid := hsteq ▸ hiw2'.2.1 wbid hw
                      have hwb_eq := sh2.eff.2.2.1 wbid (by simp [hmwb])
                        (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_wb_st hrb.symm) id id
                      exact ⟨c1, c2, (hoth23 "window" (by decide)).trans hwf, wblk, hwb_eq.trans hmwb, rest⟩)
              refine ⟨rfl, sh2.libGlobalsOk hlib2, .ptr sb soff, .ptr db doff, dlen, 0, rfl, rfl,
                Or.inr ⟨sb, soff, iw, iw', alloc_u, rfl, hiw, hiw3', hsteq, ?_, ?_, heff_fin⟩⟩
              · exact hwr.imp id fun ⟨hwn, wb, hws, hmn1, h1, h2, h3, _⟩ =>
                  ⟨hwn, wb, hws, (by
                    rw [Option.isNone_iff_eq_none] at hmn1 ⊢
                    cases hm0 : m.blocks wb with
                    | none => rfl
                    | some blk0 => rw [(hro1.2.1 wb (lt_nextBlock_of_some hm0)).trans hm0] at hmn1; cases hmn1),
                    h1, h2, h3⟩
              · intro b ha
                obtain ⟨_, hm0n, hne_err, _, _, iw_a, hiw_a, hws_a⟩ := hall_u b ha
                have heq_iwa := hiw_a.toPreReset.unique hiw2'.toPreReset; subst iw_a
                have hwn0 : iw.win? = none := by
                  rcases hwr with hweq | ⟨hwn, _⟩
                  · exfalso; rw [hweq] at hws_a
                    obtain ⟨_, hbm, _⟩ := hiw.owned_heap b (by simp [InflateWitness.ownedList, hws_a])
                    have hn0 := hall_none0 b ha; rw [hbm] at hn0; cases hn0
                  · exact hwn
                exact ⟨hwn0, hws_a, hall_none0 b ha, hm0n, hne_err⟩
            · -- `ret == 1` (OOM): `state->mode = MEM; return Z_MEM_ERROR;`
              have hrnz : ru ≠ 0 := fun hz => by rw [hz] at hr1; simp at hr1
              refine ⟨fun _ => ?_, fun hc => False.elim (hc hrnz)⟩
              have sh2 := SymHeap1.init (os := os) (hiw2'.to_structAt_empty h)
              have hbu2 : BytesOutside m2 m2 iw.stBid 0 inflateStateSchema [] :=
                fun h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl
              sh_write1 sh2
              refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_MEM ?_
              symheap_write_bu1' sh2 , hbu2 , "mode" , ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩
              vc_steps
              have heff_fin := heff12.trans_symHeap1_st sh2.eff hall_none0
              have hsb_some2 : (m2.blocks sb).isSome = true := by
                have hst_f := hiw2'.2.2.1
                cases hsb_b : m2.blocks sb with
                | some _ => rfl
                | none =>
                  exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
                  cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
                  | none => simp [hfl] at hst_f
                  | some fl =>
                    simp only [hfl, bind, Option.bind] at hst_f
                    cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
                    exact hsb_not_own (hst_f.1 ▸ by simp [InflateWitness.ownedList])
              have hne_sb_st : sb ≠ iw.stBid := fun heq => hsb_not_own (heq ▸ by simp [InflateWitness.ownedList])
              have hsb_eq23 : m_cur.blocks sb = m2.blocks sb :=
                sh2.eff.2.2.1 sb hsb_some2 (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb_st hrb.symm) id id
              have hroG23 : ∀ b blk, m2.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m_cur.blocks b = m2.blocks b := by
                intro b blk hbm hgl _
                have hne : b ≠ iw.stBid := fun heq => by
                  obtain ⟨_, hstb2, hstk2, _⟩ := hiw2'.1
                  subst heq; rw [hstb2] at hbm; cases hbm; rw [hgl] at hstk2; cases hstk2
                exact sh2.eff.2.2.1 b (by simp [hbm]) (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne hrb.symm) id id
              have hoth23 : ∀ fld, fld ≠ "mode" →
                  readField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
                    readField? prog.tags m2 (.ptr iw.stBid 0) "inflate_state" fld :=
                fun fld hne => sh2.readField?_unchanged hcomp_i rfl (by simpa using hne)
              have hun23 : ∀ fld, fld ≠ "mode" →
                  readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
                    readNatField? prog.tags m2 (.ptr iw.stBid 0) "inflate_state" fld := by
                intro fld hn; unfold readNatField?; rw [hoth23 fld hn]
              have hui23 : ∀ fld, fld ≠ "mode" →
                  readIntField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" fld =
                    readIntField? prog.tags m2 (.ptr iw.stBid 0) "inflate_state" fld := by
                intro fld hn; unfold readIntField?; rw [hoth23 fld hn]
              have hbytes23 : ∀ stblk stblk', m2.blocks iw.stBid = some stblk → m_cur.blocks iw.stBid = some stblk' →
                  BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i := by
                intro stblk stblk' h1 h2
                obtain ⟨sb', hsb', hmeta, _⟩ := sh2.eff.2.2.2.1 iw.stBid stblk h1 (Or.inl ⟨_, .head _, rfl⟩) id
                rw [h2] at hsb'; cases hsb'
                refine ⟨hmeta, fun i hlo hhi => hbu2 h1 h2 i ?_⟩
                rintro ⟨f, hf_w, hf_m, hflo, hfhi⟩
                simp only [List.mem_singleton] at hf_w
                have hfeq := hok_i.field?_of_mem hf_m; rw [hf_w] at hfeq
                have hfd : inflateStateSchema.field? "mode" = some ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩ := by zlib_schema_field_tac
                rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; simp at hflo hfhi; omega
              obtain ⟨stblk2, hstb2, _⟩ := hiw2'.1
              obtain ⟨stblk3, hstb3, _, _⟩ := sh2.eff.2.2.2.1 iw.stBid stblk2 hstb2 (Or.inl ⟨_, .head _, rfl⟩) id
              rcases hiw2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
                ⟨hd2, bt2, _, _, _, _, _, _, _, _, _, _, _, _, hhd2, hbt2, hbt2_le, _⟩
              have hmode_mem : readNatField? prog.tags m_cur (.ptr iw.stBid 0) "inflate_state" "mode" = some 16210 :=
                sh2.sAt.readNatField?_u32
                  (bv := BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16210).toInt) (hn := by decide)
              have hiw3' : InflateStateInv prog.tags gEnv m_cur (.ptr sb soff) iw :=
                InflateStateInv.preserve_low_state_only hiw2' rfl hiw2'.2.1 hsb_eq23 hroG23 hbytes23 ⟨stblk3, hstb3⟩
                  ⟨16210, hmode_mem, by decide, by decide, fun hbad => by omega⟩
                  (fun fld hm => hoth23 fld (by intro heq; subst heq; simp at hm))
                  (by simpa [hoth23 "head" (by decide)] using hiw2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                  (by simpa [hui23 "havedict" (by decide)] using hiw2'.2.2.2.2.2.2.2.2.2.2.2.1)
                  ⟨hd2, bt2, (hun23 "hold" (by decide)).trans hhd2, (hun23 "bits" (by decide)).trans hbt2, hbt2_le⟩
                  (by
                    rcases hiw2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
                      ⟨rb, wb, ws, wh, wn, wr, rw_, _, f1, f2, f3, f4, f5, f6, f7, _, b1, b2, b3, b4, _, hwm⟩
                    refine ⟨rb, wb, ws, wh, wn, wr, rw_, 16210,
                      (hun23 "reqbits" (by decide)).trans f1, (hun23 "wbits" (by decide)).trans f2,
                      (hun23 "wsize" (by decide)).trans f3, (hun23 "whave" (by decide)).trans f4,
                      (hun23 "wnext" (by decide)).trans f5, (hui23 "wrap" (by decide)).trans f6,
                      (hui23 "reqwrap" (by decide)).trans f7, hmode_mem,
                      b1, b2, b3, b4, fun h => by omega, ?_⟩
                    cases hw : iw.win? with
                    | none => rw [hw] at hwm; exact ⟨(hoth23 "window" (by decide)).trans hwm.1, hwm.2⟩
                    | some wbid =>
                      rw [hw] at hwm; rcases hwm with ⟨c1, c2, hwf, wblk, hmwb, rest⟩
                      have hwb_eq := sh2.eff.2.2.1 wbid (by simp [hmwb])
                        (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact (hiw2'.2.1 wbid hw) hrb.symm) id id
                      exact ⟨c1, c2, (hoth23 "window" (by decide)).trans hwf, wblk, hwb_eq.trans hmwb, rest⟩)
              have hall_false : ∀ b, ¬ alloc_u b := fun b ha => by
                obtain ⟨_, _, _, _, hnot_own, iw_a, hiw_a, hws_a⟩ := hall_u b ha
                have := hiw_a.toPreReset.unique hiw2'.toPreReset; subst this
                exact hnot_own (by simp [InflateWitness.ownedList, hws_a])
              exact ⟨⟨by decide, by decide⟩, rfl, sh2.libGlobalsOk hlib2, .ptr sb soff, .ptr db doff, dlen,
                BitVec.ofInt IntKind.i32.bits (-4), rfl, rfl,
                Or.inr ⟨sb, soff, iw, iw, alloc_u, rfl, hiw, hiw3', rfl, Or.inl rfl,
                  fun b ha => False.elim (hall_false b ha), heff_fin⟩⟩

noncomputable def inflateSetDictSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateSetDictionary
      (InflateSetDictPre prog gEnv m0 os0) (InflateSetDictPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateSetDictSpecs h userExt)
    inflateTU_fn_inflateSetDictionary inflateSetDictAnn
    (InflateSetDictPre prog gEnv m0 os0) (InflateSetDictPost prog gEnv m0 os0)
    h.prog_fns_inflateSetDictionary inflateSetDictAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateSetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, dp0, dl0, rfl, hpre_or⟩ ⟨hos, _, sp1, dp1, dl1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 hos; injection ha3 with _ hdl; subst hdl
      rcases hpost_or with hro | ⟨sb, so, iw, _, alloced, rfl, hiw_m, _, _, _, _, heff⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt hro, fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, hiw0, hn_sb, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          cases hsb_b : m_clean.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst0
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hst0
            | some fl =>
              simp only [hfl, bind, Option.bind] at hst0
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst0
              exact hn_sb (hst0.1 ▸ by simp [InflateWitness.ownedList])
        have := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset; subst this
        refine ⟨[], (fun b => b ∈ iw.ownedList), alloced, (fun _ => False), heff, fun x hx => ⟨touchesBlock_nil x, fun hm => ?_⟩⟩
        exact hslot.not_mem_of_some (hiw0.owned_heap x hm).choose_spec.1 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, dp, dl, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, dp, dl, r, hargs, hret, hdisj.imp
        (fun hro => ⟨Nat.le_trans hro.1 hle, fun b hb => (hblks b).trans (hro.2.1 b hb),
          fun b blk hge hs => hro.2.2 b blk hge ((hblks b).symm.trans hs)⟩)
        (fun ⟨sb, so, iw, iw', alloced, h1, hiw, hiw', hsteq, hwr, hall, heff⟩ => by
          subst h1
          exact ⟨sb, so, iw, iw', alloced, rfl, hiw, InflateStateInv.congr_all_blocks hblks hiw', hsteq, hwr, hall, heff.post_ext hle hblks⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, dp, dl, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, dp, dl, rfl, hor.imp id fun ⟨sb, so, iw, h1, hiw, hn_sb, hfr, hdo⟩ => by
        subst h1
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw.2.2.1
          cases hsb_b : m_clean.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst0
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hst0
            | some fl =>
              simp only [hfl, bind, Option.bind] at hst0
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst0
              exact hn_sb (hst0.1 ▸ by simp [InflateWitness.ownedList])
        exact ⟨sb, so, iw, rfl, hslot.inflateStateInv hsb_some hiw, hn_sb, hfr,
          hdo.imp id fun ⟨hrd, hdisj⟩ => ⟨hslot.readable hrd, hdisj⟩⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot hstk
        ⟨hlib_c, sp0, dp0, dl0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, dp1, dl1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2; injection ha3 with _ hdl; subst hdl
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, dp0, dl0, r, rfl, hret, ?_⟩
      rcases hpost_or with hro | ⟨sb, so, iw, iw', alloced, rfl, hiw_m, hiw'_a, hsteq, hwr, hall, heff⟩
      · refine Or.inl ⟨Nat.le_trans hslot.next_le hro.1, fun x hx => ?_, fun x blk hge hs => ?_⟩
        · by_cases hxm : x ∈ bs
          · rw [dropBlks_blocks_mem m_after bs hxm, hslot.abs_clean x hxm]
          · rw [dropBlks_blocks_not_mem m_after bs hxm,
                hro.2.1 x (Nat.lt_of_lt_of_le hx hslot.next_le), hslot.agree x hxm]
        · by_cases hxm : x ∈ bs
          · rw [dropBlks_blocks_mem m_after bs hxm] at hs; cases hs
          · rw [dropBlks_blocks_not_mem m_after bs hxm] at hs
            by_cases hlt : x < m.nextBlock
            · exfalso
              rw [hro.2.1 x hlt, hslot.agree x hxm, m_clean.fresh x hge] at hs; cases hs
            · exact hro.2.2 x blk (Nat.le_of_not_lt hlt) hs
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, hpt, hiw0, hn_sb, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          cases hsb_b : m_clean.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst0
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hst0
            | some fl =>
              simp only [hfl, bind, Option.bind] at hst0
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst0
              exact hn_sb (hst0.1 ▸ by simp [InflateWitness.ownedList])
        have hnot_sb : sb ∉ bs := fun hm => by rw [hslot.abs_clean sb hm] at hsb_some; cases hsb_some
        have := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset; subst this
        have hmc_none : ∀ b, (m.blocks b).isNone = true → (m_clean.blocks b).isNone = true := fun b hmn => by
          by_cases hmem : b ∈ bs
          · rw [hslot.abs_clean b hmem]; rfl
          · rwa [← hslot.agree b hmem]
        exact Or.inr ⟨sb, so, iw, iw', alloced, rfl, hiw0, hslot.drop_inflateStateInv hstk hnot_sb hiw'_a,
          hsteq, hwr.imp id fun ⟨hwn, wb, hws, hmn, h1, h2, h3⟩ => ⟨hwn, wb, hws, hmc_none wb hmn, h1, h2, h3⟩,
          fun b hb => let ⟨h1, h2, h3, h4, h5⟩ := hall b hb; ⟨h1, h2, hmc_none b h3, h4, h5⟩,
          heff.post_drop hslot (fun _ _ h => False.elim h)⟩)
    (inflateSetDict_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateSetDictionary_contract`! -/
theorem inflateSetDictionary_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateSetDictionary_contract := by
  refine (inflateSetDictSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateSetDictionary rfl
    (fun p hp => by simp [inflateTU_fn_inflateSetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, dict, dlen, rfl, _, _, ⟨dBv, rfl⟩⟩ := argsWellTyped_3 hawt
      rcases hcp with ⟨hsa, hdict_or⟩
      refine ⟨hInv.toLibGlobalsOk, strm, dict, dBv, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, _, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw =>
          refine Or.inr ⟨sb, 0, iw, rfl, hsw_inv, fun hm => hnot_sb (hsw_own sb hm), hfr, ?_⟩
          rcases hdict_or with hbad | rfl | ⟨hrd, hdisj_o, hpd⟩
          · cases hbad
          · exact Or.inl rfl
          · right; refine ⟨hrd, fun b hpb_d hm => ?_⟩
            rcases hm with hown_b | rfl
            · exact hdisj_o b hpb_d (hsw_own b hown_b)
            · exact hpd b hpb_d rfl)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, dict, dlen, rfl, _, _, ⟨dBv, rfl⟩⟩ := argsWellTyped_3 hawt
  rcases hpo with ⟨rfl, _, strm1, dict1, d1, r, hargs1, rfl, hpost_or⟩
  injection hargs1 with ha1 _; subst ha1
  rcases hpost_or with hro | ⟨sb, so, iw, iw', alloced, rfl, hiw, hiw', hsteq, hwr, hall, heff⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt hro),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv.roExt hro⟩
  · rcases hcp with ⟨hsa, _⟩
    rcases hsa with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, _, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | deflate _ | inflateBack _ => cases hk
    | inflate iw0 =>
      have := hiw.toPreReset.unique hsw_inv.toPreReset; subst this
      obtain ⟨owned', _, hown_alloc, hownf, hInv'⟩ :=
        ZlibInv.update_inflate_stream_alloc hInv hhas hsb_not_own hiw hiw' hsteq hwr hall heff
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun b => b ∈ iw.ownedList), alloced, (fun _ => False), owned', v,
        LocalEffect.to_osLocalEffect heff,
        (fun b _ htm => by
          rcases htm with h | hmb | h
          · exact False.elim (touchesBlock_nil b h)
          · exact Or.inl (hsw_own b hmb)
          · exact False.elim h),
        hown_alloc, hownf, rfl, hInv'⟩


/-! ## 3. `inflateMark` (`FrozenCallSpec` and `ContractSafe`) -/

def InflateMarkPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧ (strmPtr = .null ∨ ∃ iw, InflateStateInv prog.tags gEnv m strmPtr iw)

private def inflateMarkAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateMark.body

private theorem inflateMarkAnn_erase :
    inflateMarkAnn.erase = inflateTU_fn_inflateMark.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateMark.body

private noncomputable def inflateMarkSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (inflateStateCheckSpec h userExt).spec

theorem inflateMark_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateMarkSpecs h userExt)
      inflateTU_fn_inflateMark inflateMarkAnn
      (InflateMarkPre prog gEnv m0 os0)
      (fun m os _ rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
        ∃ r : BitVec IntKind.i64.bits, rv = .int .i64 r) := by
  let fchk := inflateStateCheckSpec h userExt
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hctr_chk : (inflateMarkSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateMarkSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateMark, inflateMarkAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  -- `if (inflateStateCheck(strm)) return -(1L << 16);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst_or with rfl | ⟨iw, hiw⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStateInv, readField?] at hbad
    subst hrv1
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    vc_steps
    exact ⟨by decide, by decide, hmu, hlib', _, rfl⟩
  · obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
      have hst_f := hiw.2.2.1
      cases strmPtr with
      | ptr b o => exact ⟨b, o, rfl⟩
      | _ => simp [readField?] at hst_f
    have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad), ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    have hiw_c : InflateStateInv prog.tags gEnv m_chk (.ptr sb soff) iw :=
      InflateStateInv.congr_all_blocks hmu.2 hiw
    -- `state = (struct inflate_state FAR *)strm->state;`
    vc_step; try rw [vcExprR_cast_mk]
    refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide) hiw_c.2.2.1 ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
      Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    -- Extract `back`, `mode`, `length`, `was`
    rcases hiw_c.2.2.2.2.2.2.2.1 with ⟨mode0, hmode_f, hmode_lo, hmode_hi⟩
    rcases hiw_c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
      ⟨_, _, len0, _, _, _, _, _, _, _, _, _, back0, was0,
       _, _, _, hlen_f, _, _, _, _, _, _, _, _, _, _, hback_f, hbk_lo, hbk_hi, hwas_f⟩
    obtain ⟨_, hmode_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hmode_f
    obtain ⟨_, hlen_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hlen_f
    obtain ⟨_, hwas_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwas_f
    obtain ⟨_, _, hback_rv⟩ := readVal_i32_of_readIntField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hback_f
    have hfl_bk : fieldLayout? prog.tags (.structTy "inflate_state") "back" = some (8316, .int .i32) :=
      hok_i.fieldLayoutSome ⟨"back", 8316, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "back") (by zlib_schema_field_tac)).1
    have hback_rf : readField? prog.tags m_chk (.ptr iw.stBid 0) "inflate_state" "back" =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits back0)) := by
      unfold readField?; rw [hfl_bk]; simpa [bind, Option.bind] using hback_rv
    -- `return (long)(((unsigned long)((long)state->back)) << 16) + (state->mode == COPY ? state->length : (state->mode == MATCH ? state->was - state->length : 0));`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_binary_mk]
    vc_step; vc_step
    refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide) hback_rf ?_
    vc_steps
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    -- Evaluate `(state->mode == COPY ? ... : ...)`
    let lhsMark : BitVec IntKind.i64.bits :=
      BitVec.ofInt IntKind.i64.bits
        ((BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits back0).toInt).toInt) <<<
          (BitVec.ofInt IntKind.i32.bits 16).toInt.toNat).toNat
    have hback_shl_bd : -65536 ≤ lhsMark.toInt ∧ lhsMark.toInt ≤ 16777216 := by
      dsimp only [lhsMark]
      rw [show (BitVec.ofInt IntKind.i32.bits 16).toInt.toNat = 16 from by decide]
      have hbk_eq : (BitVec.ofInt IntKind.i32.bits back0).toInt = back0 := by
        rw [BitVec.toInt_ofInt]; dsimp only [IntKind.bits]; exact Int.bmod_eq_of_le (by omega) (by omega)
      have hbk64_eq : (BitVec.ofInt IntKind.i64.bits back0).toInt = back0 := by
        rw [BitVec.toInt_ofInt]; dsimp only [IntKind.bits]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hbk_eq, hbk64_eq]
      by_cases hneg : back0 = -1
      · subst hneg; decide
      · have hnn : 0 ≤ back0 := by omega
        have hbk_nat : back0 = (back0.toNat : Int) := by omega
        have h1 : (BitVec.ofInt IntKind.u64.bits back0).toNat = back0.toNat := by
          conv => lhs; rw [hbk_nat]
          rw [BitVec.ofInt_natCast IntKind.u64.bits back0.toNat, BitVec.toNat_ofNat]
          rw [show IntKind.u64.bits = 64 from rfl]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : ((BitVec.ofInt IntKind.u64.bits back0) <<< 16).toNat = back0.toNat * 65536 := by
          simp only [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
          rw [show IntKind.u64.bits = 64 from rfl]; exact Nat.mod_eq_of_lt (by omega)
        rw [h2, BitVec.ofInt_natCast IntKind.i64.bits (back0.toNat * 65536), BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        rw [show IntKind.i64.bits = 64 from rfl]
        simp only [Nat.mod_eq_of_lt (by omega : back0.toNat * 65536 < 2 ^ 64),
          show 2 * (back0.toNat * 65536) < 2 ^ 64 by omega, ↓reduceIte]
        omega
    have hfinish : ∀ (rhs : BitVec IntKind.u32.bits),
        decide (IntKind.i64.minVal ≤ lhsMark.toInt + (BitVec.ofInt IntKind.i64.bits (rhs.toNat : Int)).toInt) = true ∧
        decide (lhsMark.toInt + (BitVec.ofInt IntKind.i64.bits (rhs.toNat : Int)).toInt ≤ IntKind.i64.maxVal) = true := by
      intro rhs
      have hlt32 : rhs.toNat < 2 ^ 32 := by simpa [IntKind.bits] using rhs.isLt
      have hrhs_eq : (BitVec.ofInt IntKind.i64.bits (rhs.toNat : Int)).toInt = (rhs.toNat : Int) := by
        rw [BitVec.toInt_ofInt, show IntKind.i64.bits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
      refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
      · rw [hrhs_eq, show IntKind.i64.minVal = -9223372036854775808 from by decide]; omega
      · rw [hrhs_eq, show IntKind.i64.maxVal = 9223372036854775807 from by decide]; omega
    have hfinish0 :
        decide (IntKind.i64.minVal ≤ lhsMark.toInt + 0) = true ∧
        decide (lhsMark.toInt + 0 ≤ IntKind.i64.maxVal) = true := by
      refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
      · rw [show IntKind.i64.minVal = -9223372036854775808 from by decide]; omega
      · rw [show IntKind.i64.maxVal = 9223372036854775807 from by decide]; omega
    refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide) hmode_rf ?_
    refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_COPY ?_
    vc_steps
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hlen_rf ?_
      vc_steps
      exact ⟨hfinish _, hmu, hlib', _, rfl⟩
    · vc_step; try rw [vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
        (by zlib_schema_field_tac) (by decide) hmode_rf ?_
      refine vcExprR_var_enum h.base rfl rfl (by decide) enumConst_MATCH ?_
      vc_steps
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · try rw [vcExprR_binary_mk]
        refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
          (by zlib_schema_field_tac) (by decide) hwas_rf ?_
        refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
          (by zlib_schema_field_tac) (by decide) hlen_rf ?_
        vc_steps
        exact ⟨hfinish _, hmu, hlib', _, rfl⟩
      · vc_steps
        exact ⟨hfinish0, hmu, hlib', _, rfl⟩

private theorem inflateMarkPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0)
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : InflateMarkPre prog gEnv m0 os0 m_clean os args) :
    InflateMarkPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, rfl, hor⟩
  refine ⟨hslot.libGlobalsOk hlib, strmPtr, rfl, hor.imp id fun ⟨iw, hiw⟩ => ?_⟩
  obtain ⟨sb, soff, rfl⟩ : ∃ sb soff, strmPtr = .ptr sb soff := by
    cases strmPtr with | ptr b o => exact ⟨b, o, rfl⟩ | _ => simp [InflateStateInv, readField?] at hiw
  have hsb_some : (m_clean.blocks sb).isSome = true := by
    have hst_f := hiw.2.2.1
    cases hsb_b : m_clean.blocks sb with
    | some _ => rfl
    | none =>
      exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
      cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
      | none => simp [hfl] at hst_f
      | some fl =>
        simp only [hfl, bind, Option.bind] at hst_f
        cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst_f
        obtain ⟨_, hstb, _⟩ := hiw.1; rw [hst_f.1] at hsb_b; rw [hsb_b] at hstb; cases hstb
  exact ⟨iw, hslot.inflateStateInv hsb_some hiw⟩

noncomputable def inflateMarkSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateMark
      (InflateMarkPre prog gEnv m0 os0)
      (fun m os _ rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ ∃ r : BitVec IntKind.i64.bits, rv = .int .i64 r) :=
  FrozenCallSpec.adapt
    (FrozenCallSpec.of_vcFn_ro_lib (inflateMarkSpecs h userExt)
      inflateTU_fn_inflateMark inflateMarkAnn
      (InflateMarkPre prog gEnv m0 os0) (fun _ _ rv => ∃ r : BitVec IntKind.i64.bits, rv = .int .i64 r)
      h.prog_fns_inflateMark inflateMarkAnn_erase
      (fun p hp => by simp [inflateTU_fn_inflateMark] at hp; subst hp; rfl)
      (Or.inl rfl)
      (inflateMarkPre_mono h)
      (fun hp => hp.1)
      (fun _ _ hr => hr)
      (inflateMark_vcFn h userExt))
    (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨hmu, hos, _, hr⟩ => ⟨hmu, hos, hr⟩)
    (inflateMarkPre_mono h)
    (fun _ _ ⟨hmu, _, _⟩ => ⟨hmu.1, fun b _ blk hb _ => (hmu.2 b).trans hb,
      fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun hslot _ _ ⟨hmu, hos, hr⟩ => ⟨hslot.drop_memBlocksUnchanged hmu, hos, hr⟩)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateMark_contract`! -/
theorem inflateMark_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateMark_contract := by
  refine (inflateMarkSpec h userExt).to_contractSafe_ro
    h.prog_fns_inflateMark rfl ⟨rfl, rfl⟩ h.prog_fnProtos_inflateMark rfl
    (fun p hp => by simp [inflateTU_fn_inflateMark] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (by
      rintro owned v m os _ _ cv m' ⟨_, strm, rfl, _⟩ ⟨r, rfl⟩ hcv
      have : cv = .int .i64 r := Option.some.inj (hcv.symm.trans (C99.Proof.castVal_int_self m' .i64 r))
      subst this
      simp [Zlib.Inflate.inflateMark_contract])
    (by rintro m' _ ret ⟨r, rfl⟩; exact ⟨.int .i64 r, C99.Proof.castVal_int_self m' .i64 r⟩)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, _, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw => exact Or.inr ⟨iw, hsw_inv⟩)


end Zlib.Proof.InflateDict
