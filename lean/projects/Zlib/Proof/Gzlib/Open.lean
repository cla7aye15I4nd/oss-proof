import Zlib.Proof.Gzlib.OpenTail

/-! # `gz_open`, `gzopen`, & `gzopen64` (`Zlib.Proof.GzlibOpen`) -/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzlib Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

private theorem vcBinary_i8_cmp' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp} (hop : op = .ge ∨ op = .le) {u : BitVec 8} {n : Int}
    (hnlo : -2 ^ 31 ≤ n) (hnhi : n < 2 ^ 31) {K : Val → CTy → Prop} (hk : K (.int .i32 (if Sem.cmpOrd op u.toInt n then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .i8 u) (.int .i8) (.int .i32 (BitVec.ofInt 32 n)) (.int .i32) K :=
  vcBinary_i8_cmp (cfg := cfg) (tags := tags) (m := m) hop hnlo hnhi hk

private theorem vcBinary_i8_sub_48' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {u : BitVec 8} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (BitVec.ofInt 32 u.toInt - BitVec.ofInt 32 48)) (.int .i32)) :
    vcBinary cfg tags m .sub (.int .i8 u) (.int .i8) (.int .i32 (BitVec.ofInt 32 48)) (.int .i32) K :=
  vcBinary_i8_sub_48 (cfg := cfg) (tags := tags) (m := m) hk

private theorem vcSwitchArm_nop_stmt_break {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    {s1 : AnnStmt} {rest : List AnnStmt}
    (h1 : vcStmtGen true prog cfg contracts baseEnv retTy
      { normal := fun s' => s'.regs.length = r.length ∧ s'.stack = [] ∧ k.normal s'
        onBreak := fun _ => False, onContinue := fun _ => False
        onReturn := k.onReturn, onGoto := fun _ _ => False }
      { regs := r, stack := [], mem := m, os := os } s1) :
    vcStmtGen true prog cfg contracts baseEnv retTy { k with onBreak := k.normal }
      { regs := r, stack := [], mem := m, os := os } (.block (.nop :: s1 :: .breakStmt :: rest)) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk, contPost_normal_mk, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono ?_ h1
  refine ⟨fun sA ⟨hlen, hstk, hkA⟩ => ?_, fun _ h => False.elim h, fun _ h => False.elim h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩
  cases sA with | mk rA stkA mA osA =>
  dsimp only at hlen hstk; subst stkA
  have hex : SymState.exitBlock { regs := rA, stack := [], mem := mA, os := osA } r.length ([] : Env).length = { regs := rA, stack := [], mem := mA, os := osA } := by
    rw [← hlen, exitBlock_same_len]
  dsimp only
  cases rest with
  | nil => rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]; dsimp only; rw [hex]; exact hkA
  | cons _ _ => rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]; dsimp only; rw [hex]; exact hkA

private theorem vcSwitchArm_nop_break {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    {rest : List AnnStmt}
    (hk : k.normal { regs := r, stack := [], mem := m, os := os }) :
    vcStmtGen true prog cfg contracts baseEnv retTy { k with onBreak := k.normal }
      { regs := r, stack := [], mem := m, os := os } (.block (.nop :: .breakStmt :: rest)) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk, contPost_normal_mk]
  cases rest with
  | nil => rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]; dsimp only; rw [exitBlock_same_len]; exact hk
  | cons _ _ => rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]; dsimp only; rw [exitBlock_same_len]; exact hk

private theorem vcSwitchArm_nop_two_ret {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    {s1 : AnnStmt} {val? : Option CExpr} {rest : List AnnStmt}
    (h12 : vcStmtListGen true prog cfg contracts baseEnv retTy
      { normal := fun _ => False, onBreak := fun _ => False, onContinue := fun _ => False
        onReturn := k.onReturn, onGoto := fun _ _ => False }
      { regs := r, stack := [], mem := m, os := os } [s1, .returnStmt val?]) :
    vcStmtGen true prog cfg contracts baseEnv retTy { k with onBreak := k.normal }
      { regs := r, stack := [], mem := m, os := os } (.block (.nop :: s1 :: .returnStmt val? :: rest)) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk, contPost_normal_mk, vcStmtListGen_cons_mk]
  rw [vcStmtListGen_cons_mk] at h12
  refine vcStmtGen_mono ?_ h12
  refine ⟨fun sA h2 => ?_, fun _ h => False.elim h, fun _ h => False.elim h, fun _ _ _ h => h,
    fun _ _ h => by dsimp only [AnnStmt.findGotoAnnList, AnnStmt.findGotoAnn] at h; exact False.elim h.2⟩
  cases sA; dsimp only at h2 ⊢; rw [vcStmtListGen_singleton_mk] at h2
  cases rest with
  | nil =>
    rw [vcStmtListGen_singleton_mk]; refine vcStmtGen_mono ?_ h2
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩
  | cons _ _ =>
    rw [vcStmtListGen_cons_mk]; refine vcStmtGen_mono ?_ h2
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩

private theorem exitBlock_meas_eq {r1 r2 : RegEnv} {m1 : Mem} {os1 : OSState} {b : BlockId} {off : Int64} {ty : CTy} {k : Nat}
    {P : Nat → SymState → Prop}
    (hlen : r1.length = r2.length)
    (hlu : r1.lookup "mode" = some (.ptr b off, ty))
    (hsl : m1.strlenAt b off = some k)
    (hp : P k { regs := r1, stack := [], mem := m1, os := os1 }) :
    P (gzOpenMeas (SymState.exitBlock { regs := r1, stack := [], mem := m1, os := os1 } r2.length ([] : Env).length))
      (SymState.exitBlock { regs := r1, stack := [], mem := m1, os := os1 } r2.length ([] : Env).length) := by
  have hex : SymState.exitBlock { regs := r1, stack := [], mem := m1, os := os1 } r2.length ([] : Env).length =
      { regs := r1, stack := [], mem := m1, os := os1 } := by
    rw [← hlen, exitBlock_same_len]
  rw [hex]
  have hm : gzOpenMeas { regs := r1, stack := [], mem := m1, os := os1 } = k := by
    unfold gzOpenMeas; dsimp only; rw [hlu]; dsimp only; rw [hsl]; rfl
  rw [hm]; exact hp

private theorem vcSwitchArm_default_nops {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    (hk : k.normal { regs := r, stack := [], mem := m, os := os }) :
    vcStmtGen true prog cfg contracts baseEnv retTy { k with onBreak := k.normal }
      { regs := r, stack := [], mem := m, os := os } (.block [.nop, .nop]) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk, contPost_normal_mk, vcStmtListGen_singleton_mk, vcStmtGen_nop_mk]
  dsimp only; rw [exitBlock_same_len]; exact hk

private theorem gz_open_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (gzOpenSpecs h userExt) gzlibTU_fn_gz_open
      (annotateCStmt (gzOpenAnnCfg prog gEnv m0 os0) gzlibTU_fn_gz_open.body) (GzOpenPre prog gEnv m0 os0) (FrozenGzOpenPost prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .typedef "gzFile" (.ptr (.structTy "gzFile_s"))) rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, pathPtr, fdVal, modePtr, rfl, hpath_opt, hmode_opt, hpath_disj, hmode_disj⟩
  change vcStmt prog zlibPointerConfig (gzOpenSpecs h userExt) (prog.fnStatics "gz_open" ++ prog.globalEnv) (.typedef "gzFile" (.ptr (.structTy "gzFile_s")))
    (fnEntryPost gzlibTU_fn_gz_open (FrozenGzOpenPost prog gEnv m0 os0) m os [pathPtr, .int .i32 fdVal, modePtr])
    (fnEntryState gzlibTU_fn_gz_open m os [pathPtr, .int .i32 fdVal, modePtr]) (annotateCStmt (gzOpenAnnCfg prog gEnv m0 os0) gzlibTU_fn_gz_open.body)
  rw [h.prog_fnStatics_gz_open, List.nil_append]
  dsimp only [gzOpenAnnCfg, gzlibTU_fn_gz_open, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, HAppend.hAppend, Append.append, List.append, fnEntryState, fnEntryPost]
  simp only [List.contains, List.elem, List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length, Bool.false_eq_true, BEq.beq, ↓reduceIte]
  have hfs_id : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hret_null : ∀ m' os', OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) → os'.strerrorBlk = os.strerrorBlk → os'.readBudget = os.readBudget →
      FrozenGzOpenPost prog gEnv m0 os0 m os [pathPtr, .int .i32 fdVal, modePtr] .null (m'.freeStack []) os' := fun m' os' he hs hb => by rw [hfs_id]; exact gz_open_null_post hlib he hs hb
  have hlib_eff : ∀ {m' : Mem} {a : BlockId → Prop}, OSLocalEffect m m' os os [] (fun _ => False) a (fun _ => False) → LibGlobalsOk prog gEnv m0 os0 m' os :=
    fun he => OSLocalEffect.to_libGlobalsOk hlib he (fun b _ _ => ⟨touchesBlock_nil b, id, id, fun _ => rfl⟩) (fun _ => rfl)
  have hp_ne : pathPtr ≠ .undef := hpath_opt.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, _, _, r, _⟩ => r ▸ Val.noConfusion)
  have hm_ne : modePtr ≠ .undef := hmode_opt.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, _, _, r, _⟩ => r ▸ Val.noConfusion)
  -- 1. `if (path == NULL || mode == NULL) return NULL;`
  gz_only_decls
  change ValScalarTyped (.int .i32) (.int .i32 0) ∧ vcBindVal (.int .i32 0) _
  refine ⟨vst_int _, vcBindVal_int_intro ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  dsimp only [CTy.stripConst, List.lookup]
  apply vcCast_i32
  refine ⟨by rw [sizeofTy_int, ptrDiffLimit_val]; decide, by rw [alignofTy_int]; decide, rfl, vst_int _, vcBindVal_int_intro ?_⟩
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_logOr_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hp_ne, ?_⟩; rw [vcExprR_lit_mk]
  rcases hpath_opt with rfl | ⟨pathB, pathOff, plen, rfl, hplen⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_))
    unfold vcStmtGen; unfold vcExprR; exact vcReturn_zero_ptr rfl (hret_null m os (OSLocalEffect.refl m os) rfl rfl)
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨hm_ne, ?_⟩; rw [vcExprR_lit_mk]
    rcases hmode_opt with rfl | ⟨modeB, modeOff, mlen, rfl, hmlen⟩
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_))
      unfold vcStmtGen; unfold vcExprR; exact vcReturn_zero_ptr rfl (hret_null m os (OSLocalEffect.refl m os) rfl rfl)
    · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_))
      obtain ⟨modeBlk0, hmodeB_some, _⟩ := strlenAt_spec hmlen
      have hpath_ne_err : pathB ≠ os.errnoBlk := fun heq => hpath_disj pathB rfl (Or.inl heq)
      have hmode_ne_err : modeB ≠ os.errnoBlk := fun heq => hmode_disj modeB rfl (Or.inl heq)
      -- 2. `state = (gz_statep)malloc(sizeof(gz_state));`
      gz_steps h; refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_malloc ?_; try dsimp only [CTy.unqual]; rw [gzOpenSpecs_lookup_libc h userExt (by decide)]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩; gz_steps h; have hsz_gz := sizeofTy_gzStateAnon h
      refine ⟨⟨BitVec.ofNat 64 (sizeofTy prog.tags gzStateAnonTy), by gz_ext_args2⟩, ?_⟩
      rintro rv_m1 m1 os1 ⟨hos1, hle1, hres1⟩; subst os1
      rcases hres1 with ⟨rfl, hblks1⟩ | ⟨n_m1, gzBid, gzBlk0, hargs_m1, rfl, _, hge1, hlt1, hgz_none_m, hgz_m1, hgz_sz, hgz_al, hgz_perm, hgz_kind, hgz_ba, hother1⟩
      · apply vcCast_ptr_null; refine ⟨vst_null, ?_⟩
        rw [vcBindVal_null, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
        simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨Val.noConfusion, ?_⟩; rw [vcExprR_lit_mk]
        refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
        unfold vcStmtGen; unfold vcExprR; exact vcReturn_zero_ptr rfl (hret_null m1 os (OSLocalEffect.of_roExt (MemUnchanged.roExt ⟨hle1, hblks1⟩)) rfl rfl)
      · have hn1_eq : n_m1 = BitVec.ofNat 64 (sizeofTy prog.tags gzStateAnonTy) := by
          dsimp only [CallSpec.of_ext, List.length, List.drop, List.map, List.reverse, List.reverseAux, Sem.ofIntCast, IntKind.bits, ite_signed_u64] at hargs_m1
          rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hargs_m1
          exact (val_int_u64_inj (List.cons.inj hargs_m1).1).symm
        subst hn1_eq; rw [hsz_gz] at hgz_sz; have hgz_sz248 : 248 ≤ gzBlk0.size := by rw [hgz_sz]; decide
        have hgz_al8 : 8 ≤ gzBlk0.align := by omega
        have hgz_ne_mode : gzBid ≠ modeB := fun heq => by subst heq; rw [hgz_none_m] at hmodeB_some; cases hmodeB_some
        have hgz_fresh_m0 := LibGlobalsOk.fresh_not_m0 hlib hgz_none_m; have hgz_ne_err : gzBid ≠ os.errnoBlk := hlib.2.2.errnoBlkEq ▸ hgz_fresh_m0.2
        have heff1 := OSLocalEffect.of_malloc_ok (os := os) hle1 hge1 hlt1 hgz_none_m hgz_m1 hgz_perm hgz_kind hother1
        have hsat1 : StructAt prog.tags m1 gzBid 0 gzStateSchema true FieldVals.empty :=
          HeapRwBlock.to_structAt_of_aligned (gzStateLayoutOK_of_init h) ⟨gzBlk0, hgz_m1, hgz_kind, hgz_perm, hgz_sz248, hgz_al8⟩
            (fun _ hb => by rw [hgz_m1] at hb; cases hb; unfold Mem.isAligned; dsimp only [gzStateSchema]; simp only [Int64.toInt_zero, Int.toNat_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨by decide, by omega⟩)
        apply vcCast_ptr_ptr; refine ⟨vst_ptr _ _, fun gzOff hgzOff => ?_⟩; subst hgzOff
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
        simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨Val.noConfusion, ?_⟩; rw [vcExprR_lit_mk]
        refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
        -- 8 field initializations on `gzBid`
        gz_steps h; gz_write_discard h, hsat1, "size"; apply vcCast_i32_to_u32; refine ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩; obtain ⟨b2, hb2, hm2, _⟩ := hmut2.2.2 gzBlk0 hgz_m1; have heff2 := OSLocalEffect.step_fresh_block_mut heff1 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut2 (Option.isSome_iff_exists.mpr ⟨_, hgz_m1⟩))
        gz_steps h; gz_write_discard h, hsat2, "want"; apply vcCast_i32_to_u32; refine ⟨vst_int _, fun m3 _ hsat3 hmut3 => ?_⟩; obtain ⟨b3, hb3, hm3, _⟩ := hmut3.2.2 b2 hb2; have heff3 := OSLocalEffect.step_fresh_block_mut heff2 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut3 (Option.isSome_iff_exists.mpr ⟨_, hb2⟩))
        gz_steps h; gz_write_discard h, hsat3, "err"; apply vcCast_i32; refine ⟨vst_int _, fun m4 _ hsat4 hmut4 => ?_⟩; obtain ⟨b4, hb4, hm4, _⟩ := hmut4.2.2 b3 hb3; have heff4 := OSLocalEffect.step_fresh_block_mut heff3 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut4 (Option.isSome_iff_exists.mpr ⟨_, hb3⟩))
        gz_steps h; gz_write_discard h, hsat4, "msg"; apply vcCast_zero_ptr rfl; refine ⟨vst_null, fun m5 _ hsat5 hmut5 => ?_⟩; obtain ⟨b5, hb5, hm5, _⟩ := hmut5.2.2 b4 hb4; have heff5 := OSLocalEffect.step_fresh_block_mut heff4 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut5 (Option.isSome_iff_exists.mpr ⟨_, hb4⟩))
        gz_steps h; gz_write_discard h, hsat5, "mode"; apply vcCast_i32; refine ⟨vst_int _, fun m6 _ hsat6 hmut6 => ?_⟩; obtain ⟨b6, hb6, hm6, _⟩ := hmut6.2.2 b5 hb5; have heff6 := OSLocalEffect.step_fresh_block_mut heff5 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut6 (Option.isSome_iff_exists.mpr ⟨_, hb5⟩))
        gz_steps h; refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "level" = some _) (by decide) ?_
        refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_; gz_write_direct hsat6, "level"; apply vcCast_i32; refine ⟨vst_int _, fun m7 _ hsat7 hmut7 => ?_⟩
        obtain ⟨b7, hb7, hm7, _⟩ := hmut7.2.2 b6 hb6; have heff7 := OSLocalEffect.step_fresh_block_mut heff6 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut7 (Option.isSome_iff_exists.mpr ⟨_, hb6⟩))
        gz_steps h; gz_write_discard h, hsat7, "strategy"; apply vcCast_i32; refine ⟨vst_int _, fun m8 _ hsat8 hmut8 => ?_⟩; obtain ⟨b8, hb8, hm8, _⟩ := hmut8.2.2 b7 hb7; have heff8 := OSLocalEffect.step_fresh_block_mut heff7 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut8 (Option.isSome_iff_exists.mpr ⟨_, hb7⟩))
        gz_steps h; gz_write_discard h, hsat8, "direct"; apply vcCast_i32; refine ⟨vst_int _, fun m9 _ hsat9 hmut9 => ?_⟩; obtain ⟨gzBlk9, h9b, hm9, _⟩ := hmut9.2.2 b8 hb8; have heff9 := OSLocalEffect.step_fresh_block_mut heff8 hgz_none_m (OSLocalEffect.of_memMutRange_block hmut9 (Option.isSome_iff_exists.mpr ⟨_, hb8⟩))
        have hmode9 : m9.strlenAt modeB modeOff = some mlen := by
          rw [strlenAt_of_blocks_eq (OSLocalEffect.blocks_eq_of_isSome heff9 (Option.isSome_iff_exists.mpr ⟨_, hmodeB_some⟩) (fun ⟨_, hc, _⟩ => by cases hc) id id hmode_ne_err (fun _ => rfl))]; exact hmlen
        have hm09 : BlockMetaEq gzBlk0 gzBlk9 := hm2.trans (hm3.trans (hm4.trans (hm5.trans (hm6.trans (hm7.trans (hm8.trans hm9))))))
        have h9k : gzBlk9.kind = .heap := hm09.2.2.2.1.trans hgz_kind
        have h9p : gzBlk9.perm = .rw := hm09.2.2.1.trans hgz_perm
        have h9s : 248 ≤ gzBlk9.size := hm09.1 ▸ hgz_sz248
        have h9a : 8 ≤ gzBlk9.align := hm09.2.1 ▸ hgz_al8
        -- 3. `while (*mode) { ... mode++; }`
        rw [vcStmtListGen_cons_mk]; apply vcStmtGen_whileLoop_intro
        · refine ⟨rfl, rfl, gzBid, pathB, modeB, pathOff, modeOff, fdVal, 0, 0, 0, BitVec.ofInt 32 (-1), 0, 0, mlen, gzBlk9,
            rfl, rfl, rfl, ⟨modeOff, rfl⟩, rfl, h9b, h9k, h9p, h9s, h9a, hmode9, ?_, Or.inl (by decide), ⟨by decide, by decide⟩, hsat9,
            (OSLocalEffect.refl m9 os).mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => False.elim hc) (fun _ hc => hc), hlib_eff heff9⟩
          dsimp only [gzOpenMeas, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [hmode9]; rfl
        · intro n s1 hinv1
          rcases hinv1 with ⟨hstk1, hos1, gzBid', pathB', modeB', pathOff', curOff, fd', ofl, excl, modeV, lvl, strat, dir, curLen, gzBlk1,
            hs0_st, hs0_pa, hs0_fd, ⟨mo0, hs0_mo⟩, hregs1, hgb1, hgk1, hgp1, hgs1, hga1, hcurLen, hlen_eq, hmodeV, hdir, hsatL, heffL, _⟩
          cases s1 with | mk rL stkL mL osL =>
          dsimp only at hstk1 hos1 hregs1 hgb1 hcurLen hsatL heffL; subst stkL; subst osL; subst rL
          have hs0_fd_orig := hs0_fd
          dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte] at hs0_st hs0_pa hs0_fd hs0_mo
          cases hs0_st; cases hs0_pa; cases hs0_mo
          have hfd_eq : Val.int .i32 fdVal = Val.int .i32 fd' := by injection hs0_fd with h1; exact (Prod.mk.inj h1).1
          have hk_fd' : (fun rv m' os' => FrozenGzOpenPost prog gEnv m0 os0 m os [.ptr pathB pathOff, .int .i32 fdVal, .ptr modeB modeOff] rv m' os') =
              (fnEntryPost gzlibTU_fn_gz_open (FrozenGzOpenPost prog gEnv m0 os0) m os [.ptr pathB pathOff, .int .i32 fd', .ptr modeB modeOff]).onReturn := by
            dsimp only [fnEntryPost]; rw [hfd_eq]
          have heff_m_L := OSLocalEffect.step_fresh_block_mut heff9 hgz_none_m heffL
          obtain ⟨mblk, u, hmbL, hco0, hco_lt, hrv_u, hlen0_iff, hnext_str⟩ := strlenAt_step (tags := prog.tags) hcurLen
          have hread_mode : ∀ {K}, K (.int .i8 (BitVec.ofNat 8 u.toNat)) (.int .i8) { regs := gzOpenRegs excl ofl .undef gzBid modeB pathB curOff pathOff fd', stack := [], mem := mL, os := os } [] [] →
              vcExprR prog zlibPointerConfig (gzOpenSpecs h userExt).toContracts prog.globalEnv { regs := gzOpenRegs excl ofl .undef gzBid modeB pathB curOff pathOff fd', stack := [], mem := mL, os := os } [] [] (.deref (.var "mode")) K := by
            intro K hk; unfold vcExprR; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
            refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; dsimp only [CTy.decay, CTy.unqual]; unfold vcReadDerefPlace
            refine ⟨rfl, ⟨mblk, hmbL⟩, (fun _ hp => by cases hp), ?_⟩; rw [hrv_u]; exact hk
          refine hread_mode ?_; unfold vcBranch; dsimp only [vcTruthy]; refine ⟨fun hne0 => ?_, fun _ => ?_⟩
          · have hu_ne0 : u ≠ 0 := fun hz => by subst hz; exact hne0 rfl
            have hcurLen_pos : 0 < curLen := by rcases Nat.eq_zero_or_pos curLen with h0 | hp; exact False.elim (hu_ne0 (hlen0_iff.mp h0)); exact hp
            have hnext_mL := hnext_str hu_ne0
            let J_inc : SymState → Prop := fun sA => sA.stack = [] ∧ sA.os = os ∧
              ∃ (ofl' excl' modeV' lvl' strat' dir' : BitVec 32) (gzBlkA : Block),
                sA.regs = gzOpenRegs excl' ofl' .undef gzBid modeB pathB curOff pathOff fd' ∧
                sA.mem.blocks gzBid = some gzBlkA ∧ gzBlkA.kind = .heap ∧ gzBlkA.perm = .rw ∧ 248 ≤ gzBlkA.size ∧ 8 ≤ gzBlkA.align ∧
                (modeV'.toInt = 0 ∨ modeV'.toInt = 7247 ∨ modeV'.toInt = 31153 ∨ modeV'.toInt = 1) ∧ (-1 ≤ dir'.toInt ∧ dir'.toInt ≤ 1) ∧
                StructAt prog.tags sA.mem gzBid 0 gzStateSchema true (gzOpenVals modeV' lvl' strat' dir') ∧
                OSLocalEffect m9 sA.mem os os [] (fun b => b = gzBid) (fun _ => False) (fun _ => False) ∧ sA.mem.blocks modeB = mL.blocks modeB
            have hJ_self : J_inc { regs := _, stack := [], mem := mL, os := os } :=
              ⟨rfl, rfl, ofl, excl, modeV, lvl, strat, dir, gzBlk1, rfl, hgb1, hgk1, hgp1, hgs1, hga1, hmodeV, hdir, hsatL, heffL, rfl⟩
            have hstep_mut : ∀ {lo hi} {mA : Mem}, MemMutRange mL mA gzBid lo hi →
                (∃ gzBlkA, mA.blocks gzBid = some gzBlkA ∧ gzBlkA.kind = .heap ∧ gzBlkA.perm = .rw ∧ 248 ≤ gzBlkA.size ∧ 8 ≤ gzBlkA.align) ∧
                OSLocalEffect m9 mA os os [] (fun b => b = gzBid) (fun _ => False) (fun _ => False) ∧ mA.blocks modeB = mL.blocks modeB := fun hmutA => by
              obtain ⟨gzBlkA, hgbA, hmA, _⟩ := hmutA.2.2 gzBlk1 hgb1
              exact ⟨⟨gzBlkA, hgbA, hmA.2.2.2.1.trans hgk1, hmA.2.2.1.trans hgp1, hmA.1 ▸ hgs1, hmA.2.1 ▸ hga1⟩,
                ((heffL.trans (OSLocalEffect.of_memMutRange_block hmutA (Option.isSome_iff_exists.mpr ⟨_, hgb1⟩))).congr_freed fun _ => by simp).mono
                  (fun _ _ ⟨_, hmem, _⟩ => by cases hmem) (fun _ ⟨_, hmem, _⟩ => by cases hmem)
                  (fun b hb => hb.elim id fun h => h.elim id fun ⟨_, hc⟩ => False.elim hc) (fun _ hc => hc.elim And.left id),
                hmutA.2.1 modeB hgz_ne_mode.symm⟩
            unfold vcStmtGen; refine vcStmtListGen_split1 J_inc (by intro _; rfl) (by intro _; rfl) ?_ ?_
            · have h48_eq : Sem.ofIntCast .i32 48 = .int .i32 (BitVec.ofInt 32 48) := rfl; have h57_eq : Sem.ofIntCast .i32 57 = .int .i32 (BitVec.ofInt 32 57) := rfl
              refine vcStmt_if_logAnd_pure (P := decide (48 ≤ (BitVec.ofNat 8 u.toNat).toInt)) (Q := decide ((BitVec.ofNat 8 u.toNat).toInt ≤ 57))
                (by unfold vcExprR; refine hread_mode ?_; unfold vcExprR; rw [h48_eq]; exact vcBinary_i8_cmp' (Or.inl rfl) (by decide) (by decide) ⟨rfl, rfl⟩)
                (fun _ => by unfold vcExprR; refine hread_mode ?_; unfold vcExprR; rw [h57_eq]; exact vcBinary_i8_cmp' (Or.inr rfl) (by decide) (by decide) ⟨rfl, rfl⟩)
                (fun _ _ => by
                  unfold vcStmtGen; refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "level" = some _) (by decide) ?_
                  unfold vcExprR; refine hread_mode ?_; unfold vcExprR; rw [h48_eq]; refine vcBinary_i8_sub_48' ?_
                  gz_write_direct hsatL, "level"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA
                  exact ⟨rfl, rfl, ofl, excl, modeV, _, strat, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, hdir, gz_open_vals_set.2.1 _ hsatA, heA, hmeA⟩)
                (fun _ => by
                  apply vcStmtGen_switch_some; refine hread_mode ⟨.i8, (BitVec.ofNat 8 u.toNat).toInt, rfl, ?_⟩
                  generalize (BitVec.ofNat 8 u.toNat).toInt = ci
                  by_cases h114 : ci = 114
                  · rw [h114]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "mode"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, _, lvl, strat, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, Or.inr (Or.inl (by decide)), hdir, gz_open_vals_set.1 _ hsatA, heA, hmeA⟩
                  by_cases h119 : ci = 119
                  · rw [h119]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "mode"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, _, lvl, strat, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, Or.inr (Or.inr (Or.inl (by decide))), hdir, gz_open_vals_set.1 _ hsatA, heA, hmeA⟩
                  by_cases h97 : ci = 97
                  · rw [h97]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "mode"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, _, lvl, strat, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, Or.inr (Or.inr (Or.inr (by decide))), hdir, gz_open_vals_set.1 _ hsatA, heA, hmeA⟩
                  by_cases h43 : ci = 43
                  · rw [h43]; exact ⟨_, rfl, vcSwitchArm_nop_two_ret (gz_open_free_gz_ret_null h userExt hlib hgz_none_m _ mL gzBlk1 _ rfl hk_fd' hgb1 hgk1 heff_m_L)⟩
                  by_cases h98 : ci = 98
                  · rw [h98]; exact ⟨_, rfl, vcSwitchArm_nop_break hJ_self⟩
                  by_cases h101 : ci = 101
                  · rw [h101]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩
                    unfold vcStmtGen; unfold vcExprDiscard; dsimp only [gzOpenRegs, RegEnv.lookup, Sem.assignOpToBin?, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; unfold vcExprR
                    refine ⟨by decide, rfl, rfl, Val.noConfusion, vcBinary_i32_bit (Or.inl rfl) (vcCast_i32 ⟨vst_int _, vcBindVal_i32 fun ofl' hof => ?_⟩)⟩
                    subst hof; dsimp only [RegEnv.set, List.length, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
                    exact ⟨rfl, rfl, rfl, rfl, _, excl, modeV, lvl, strat, dir, gzBlk1, rfl, hgb1, hgk1, hgp1, hgs1, hga1, hmodeV, hdir, hsatL, heffL, rfl⟩
                  by_cases h120 : ci = 120
                  · rw [h120]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩
                    unfold vcStmtGen; unfold vcExprDiscard; dsimp only [gzOpenRegs, RegEnv.lookup, Sem.assignOpToBin?, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; unfold vcExprR
                    refine ⟨by decide, rfl, rfl, vcCast_i32 ⟨vst_int _, vcBindVal_i32 fun excl' hex => ?_⟩⟩
                    subst hex; dsimp only [RegEnv.set, List.length, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
                    exact ⟨rfl, rfl, rfl, rfl, ofl, _, modeV, lvl, strat, dir, gzBlk1, rfl, hgb1, hgk1, hgp1, hgs1, hga1, hmodeV, hdir, hsatL, heffL, rfl⟩
                  by_cases h102 : ci = 102
                  · rw [h102]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "strategy"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, modeV, lvl, _, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, hdir, gz_open_vals_set.2.2.1 _ hsatA, heA, hmeA⟩
                  by_cases h104 : ci = 104
                  · rw [h104]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "strategy"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, modeV, lvl, _, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, hdir, gz_open_vals_set.2.2.1 _ hsatA, heA, hmeA⟩
                  by_cases h82 : ci = 82
                  · rw [h82]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "strategy"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, modeV, lvl, _, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, hdir, gz_open_vals_set.2.2.1 _ hsatA, heA, hmeA⟩
                  by_cases h70 : ci = 70
                  · rw [h70]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "strategy"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, modeV, lvl, _, dir, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, hdir, gz_open_vals_set.2.2.1 _ hsatA, heA, hmeA⟩
                  by_cases h71 : ci = 71
                  · rw [h71]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen
                    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) (by decide) ?_
                    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_; gz_write_direct hsatL, "direct"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩
                    obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA
                    exact ⟨rfl, rfl, rfl, rfl, ofl, excl, modeV, lvl, strat, _, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, ⟨by decide, by decide⟩, gz_open_vals_set.2.2.2 _ hsatA, heA, hmeA⟩
                  by_cases h78 : ci = 78
                  · rw [h78]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩
                    unfold vcStmtGen; unfold vcExprDiscard; dsimp only [gzOpenRegs, RegEnv.lookup, Sem.assignOpToBin?, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; unfold vcExprR
                    refine ⟨by decide, rfl, rfl, Val.noConfusion, vcBinary_i32_bit (Or.inl rfl) (vcCast_i32 ⟨vst_int _, vcBindVal_i32 fun ofl' hof => ?_⟩)⟩
                    subst hof; dsimp only [RegEnv.set, List.length, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
                    exact ⟨rfl, rfl, rfl, rfl, _, excl, modeV, lvl, strat, dir, gzBlk1, rfl, hgb1, hgk1, hgp1, hgs1, hga1, hmodeV, hdir, hsatL, heffL, rfl⟩
                  by_cases h84 : ci = 84
                  · rw [h84]; refine ⟨_, rfl, vcSwitchArm_nop_stmt_break ?_⟩; unfold vcStmtGen; gz_write_discard h, hsatL, "direct"; apply vcCast_i32; refine ⟨vst_int _, fun mA _ hsatA hmutA => ?_⟩; dsimp only [IntKind.bits] at hsatA; obtain ⟨⟨gzBlkA, h1, h2, h3, h4, h5⟩, heA, hmeA⟩ := hstep_mut hmutA; exact ⟨rfl, rfl, rfl, rfl, ofl, excl, modeV, lvl, strat, _, gzBlkA, rfl, h1, h2, h3, h4, h5, hmodeV, ⟨by decide, by decide⟩, gz_open_vals_set.2.2.2 _ hsatA, heA, hmeA⟩
                  · have hne : (114 == ci) = false ∧ (119 == ci) = false ∧ (97 == ci) = false ∧ (43 == ci) = false ∧ (98 == ci) = false ∧ (101 == ci) = false ∧ (120 == ci) = false ∧
                        (102 == ci) = false ∧ (104 == ci) = false ∧ (82 == ci) = false ∧ (70 == ci) = false ∧ (71 == ci) = false ∧ (78 == ci) = false ∧ (84 == ci) = false :=
                      ⟨beq_eq_false_iff_ne.mpr (Ne.symm h114), beq_eq_false_iff_ne.mpr (Ne.symm h119), beq_eq_false_iff_ne.mpr (Ne.symm h97),
                       beq_eq_false_iff_ne.mpr (Ne.symm h43), beq_eq_false_iff_ne.mpr (Ne.symm h98), beq_eq_false_iff_ne.mpr (Ne.symm h101),
                       beq_eq_false_iff_ne.mpr (Ne.symm h120), beq_eq_false_iff_ne.mpr (Ne.symm h102), beq_eq_false_iff_ne.mpr (Ne.symm h104),
                       beq_eq_false_iff_ne.mpr (Ne.symm h82), beq_eq_false_iff_ne.mpr (Ne.symm h70), beq_eq_false_iff_ne.mpr (Ne.symm h71),
                       beq_eq_false_iff_ne.mpr (Ne.symm h78), beq_eq_false_iff_ne.mpr (Ne.symm h84)⟩
                    refine ⟨.block [.nop, .nop], ?_, vcSwitchArm_default_nops hJ_self⟩
                    dsimp only [AnnStmt.findSwitchAnnTarget, AnnStmt.findSwitchAnn, AnnStmt.findSwitchAnnList, Option.orElse, Option.map, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
                    rw [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
                      hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1,
                      hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2]
                    rfl)
            · -- `mode++;`
              rintro ⟨rA, stkA, mA, osA⟩ ⟨hstkA, hosA, ofl', excl', modeV', lvl', strat', dir', gzBlkA, hregsA, hgbA, hgkA, hgpA, hgsA, hgaA, hmvA, hdirA, hsatA, heffA, hmb_eq⟩
              dsimp only at hstkA hosA hregsA hgbA hsatA heffA hmb_eq; subst stkA; subst osA; subst rA
              have hnext_mA : mA.strlenAt modeB (Int64.ofInt (curOff.toInt + 1)) = some (curLen - 1) := by rwa [strlenAt_of_blocks_eq hmb_eq]
              rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; dsimp only [gzOpenRegs, RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
              refine ⟨by decide, Val.noConfusion, rfl, vcBinary_ptr_add1 (hmb_eq.trans hmbL) hco0 (by omega) (vcCast_ptr_ptr ⟨vst_ptr _ _, fun newOff hno => ?_⟩)⟩; subst hno
              refine exitBlock_meas_eq (P := fun k s3 => k < n ∧ gzOpenLoopInv prog gEnv m0 os0 _ k s3) rfl rfl hnext_mA ?_
              exact ⟨by omega, rfl, rfl, gzBid, pathB, modeB, pathOff, Int64.ofInt (curOff.toInt + 1), fd', ofl', excl', modeV', lvl', strat', dir', curLen - 1, gzBlkA,
                rfl, rfl, hs0_fd_orig, ⟨modeOff, rfl⟩, rfl, hgbA, hgkA, hgpA, hgsA, hgaA, hnext_mA, rfl, hmvA, hdirA, hsatA, heffA, hlib_eff (OSLocalEffect.step_fresh_block_mut heff9 hgz_none_m heffA)⟩
          · -- Loop exit (`u = 0`)
            -- 4. `if (state->mode == GZ_NONE) { free(state); return NULL; }`
            rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk]; gz_read h, hsatL, "mode"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
            by_cases hmn0 : modeV = 0
            · subst hmn0; apply vcBranch_int_ne_zero (by decide); unfold vcStmtGen; exact gz_open_free_gz_ret_null h userExt hlib hgz_none_m _ mL gzBlk1 _ rfl hk_fd' hgb1 hgk1 heff_m_L
            · simp only [show BitVec.ofInt 32 0 = 0 by decide, BitVec.toInt_inj, hmn0, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
              have hmode_nz : modeV.toInt = 7247 ∨ modeV.toInt = 31153 ∨ modeV.toInt = 1 :=
                hmodeV.elim (fun h0 => False.elim (hmn0 (by apply BitVec.eq_of_toInt_eq; simpa using h0))) id
              -- 5. `if (state->mode == GZ_READ) { ... } else if (state->direct == -1) { ... }`
              refine vcStmtListGen_split1 (gzOpenDirInv prog m os gzBid modeB pathB curOff pathOff fd' excl ofl modeV lvl strat) (by intro _; rfl) (by intro _; rfl) ?_ ?_
              · rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]; gz_read h, hsatL, "mode"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
                by_cases hmr : modeV = BitVec.ofInt 32 7247
                · subst hmr; apply vcBranch_int_ne_zero (by decide); have hmr_int : (BitVec.ofInt 32 7247).toInt = 7247 := by decide
                  unfold vcStmtGen; rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk]; gz_read h, hsatL, "direct"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
                  by_cases hd1 : dir = BitVec.ofInt 32 1
                  · subst hd1; apply vcBranch_int_ne_zero (by decide); unfold vcStmtGen; exact gz_open_free_gz_ret_null h userExt hlib hgz_none_m _ mL gzBlk1 _ rfl hk_fd' hgb1 hgk1 heff_m_L
                  · simp only [BitVec.toInt_inj, hd1, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl; rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
                    gz_read h, hsatL, "direct"; rw [vcExprR_lit_mk]; refine vcBinary_i32_eq ?_
                    by_cases hd0 : dir = 0
                    · subst hd0; apply vcBranch_int_ne_zero (by decide); gz_steps h; gz_write_discard h, hsatL, "direct"; apply vcCast_i32; refine ⟨vst_int _, fun mD _ hsatD hmutD => ?_⟩
                      dsimp only [IntKind.bits] at hsatD; obtain ⟨gzBlkD, hgbD, hmD, _⟩ := hmutD.2.2 gzBlk1 hgb1
                      (try dsimp only); rw [exitBlock_same_len]
                      exact ⟨rfl, rfl, _, gzBlkD, rfl, hgbD, hmD.2.2.2.1.trans hgk1, hmD.2.2.1.trans hgp1, hmD.1 ▸ hgs1, hmD.2.1 ▸ hga1,
                        fun _ => ⟨by decide, by decide⟩, fun hn => False.elim (hn hmr_int), gz_open_vals_set.2.2.2 _ hsatD, OSLocalEffect.step_fresh_block_mut heff_m_L hgz_none_m (OSLocalEffect.of_memMutRange_block hmutD (Option.isSome_iff_exists.mpr ⟨_, hgb1⟩))⟩
                    · simp only [show BitVec.ofInt 32 0 = 0 by decide, BitVec.toInt_inj, hd0, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
                      (try dsimp only); rw [exitBlock_same_len]
                      exact ⟨rfl, rfl, dir, gzBlk1, rfl, hgb1, hgk1, hgp1, hgs1, hga1, fun _ => hdir, fun hn => False.elim (hn hmr_int), hsatL, heff_m_L⟩
                · simp only [BitVec.toInt_inj, hmr, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
                  have hmr_ne : modeV.toInt ≠ 7247 := fun heq => hmr (by apply BitVec.eq_of_toInt_eq; simpa using heq)
                  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]; gz_read h, hsatL, "direct"; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_eq ?_)
                  by_cases hdm1 : dir = BitVec.ofInt 32 (-1)
                  · rw [hdm1]; apply vcBranch_int_ne_zero (by decide); unfold vcStmtGen; exact gz_open_free_gz_ret_null h userExt hlib hgz_none_m _ mL gzBlk1 _ rfl hk_fd' hgb1 hgk1 heff_m_L
                  · simp only [BitVec.toInt_inj, hdm1, decide_false, Bool.false_eq_true, ↓reduceIte]; apply vcBranch_int_eq_zero rfl
                    have hne_m1 : dir.toInt ≠ -1 := fun heq => hdm1 (by apply BitVec.eq_of_toInt_eq; simpa using heq)
                    exact ⟨rfl, rfl, dir, gzBlk1, rfl, hgb1, hgk1, hgp1, hgs1, hga1, fun heq => False.elim (hmr_ne heq), fun _ => by omega, hsatL, heff_m_L⟩
              · exact gz_open_tail11_vc h userExt hlib hgz_none_m hplen hgz_ne_err hpath_ne_err hmode_nz hk_fd'

private theorem gz_open_params_scalar : ∀ p ∈ gzlibTU_fn_gz_open.params, isScalarPlaceTy p.ty = true :=
  fun p hp => by simp only [gzlibTU_fn_gz_open, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl

private theorem frozenGzOpenPost_eff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_ : StackSlotExt bs m_clean m) (_ : GzOpenPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzOpenPost prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, OSLocalEffect m m' os os' mr mb a f ∧ os'.strerrorBlk = os.strerrorBlk ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rcases hpo with ⟨⟨_, _, hstr, _⟩, alloced, heff, _⟩
  exact ⟨[], fun _ => False, alloced, fun _ => False, heff, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩

private theorem frozenGzOpenPost_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem} {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzOpenPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzOpenPost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hlib', hos_e, hos_s, hstk', hos_r, hdisj⟩, alloced, heff, hnull_a, hptr_a⟩
  exact ⟨⟨hlib'.congr_blocks hblks, hos_e, hos_s, hstk'.congr_blocks_right hle hblks, hos_r,
    hdisj.imp (fun ⟨hr, hfp, hnhl⟩ => ⟨hr, hfp.congr_blocks_right hblks, NoHeapLeak.congr_blocks_right hblks hnhl⟩)
      (fun ⟨gw, hr, hi, ho, hm, hs, hfm, hfm0, hinv, hfp, hnhl⟩ => ⟨gw, hr, hi, ho, hm, hs, hfm, hfm0,
        GzStateInv.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hinv, hfp.congr_blocks_right hblks, NoHeapLeak.congr_blocks_right hblks hnhl⟩)⟩,
   alloced, heff.post_ext hle hblks, hnull_a, fun gw hr hinv2 => hptr_a gw hr (GzStateInv.congr_blocks (fun b _ => (hblks b).symm) (fun b _ _ _ _ => (hblks b).symm) hinv2)⟩

private theorem gzOpenPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp0 : GzOpenPre prog gEnv m0 os0 m_clean os args) :
    GzOpenPre prog gEnv m0 os0 m os args := by
  rcases hp0 with ⟨hlib, pathPtr, fd, modePtr, hargs, hp, hm, hpd, hmd⟩
  exact ⟨hslot.libGlobalsOk hlib, pathPtr, fd, modePtr, hargs,
    hp.imp id (fun ⟨b, o, l, heq, hsl⟩ => ⟨b, o, l, heq, by rwa [strlenAt_of_blocks_eq (hslot.agree b (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩),
    hm.imp id (fun ⟨b, o, l, heq, hsl⟩ => ⟨b, o, l, heq, by rwa [strlenAt_of_blocks_eq (hslot.agree b (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩), hpd, hmd⟩

private theorem frozenGzOpenPost_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzOpenPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzOpenPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzOpenPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpo with ⟨⟨hlib', hos_e, hos_s, hstk', hos_r, hdisj⟩, alloced, heff, hnull_a, hptr_a⟩
  exact ⟨⟨hslot.drop_libGlobalsOk hp.1 hlib', hos_e, hos_s, hslot.drop_stackPostPreserved hstk', hos_r,
    hdisj.imp (fun ⟨hr, hfp, hnhl⟩ => ⟨hr, hslot.drop_framePreserved hfp, hslot.drop_noHeapLeak hnhl⟩)
      (fun ⟨gw, hr, hi, ho, hm, hs, hfm, hfm0, hinv, hfp, hnhl⟩ => ⟨gw, hr, hi, ho, hm, hs,
        fun b hb => by
          have hn := hfm b hb
          have hnb : b ∉ bs := fun hm => (by obtain ⟨_, hs, _⟩ := hslot.is_stack b hm; simp [hs] at hn)
          rw [← hslot.agree b hnb]; exact hn,
        hfm0, hslot.drop_gzStateInv hstk hinv, hslot.drop_framePreserved hfp, hslot.drop_noHeapLeak hnhl⟩)⟩,
   alloced, heff.post_drop hslot (fun _ _ hf => False.elim hf), hnull_a,
   fun gw hr hinv_d b hb => by
     have h_old := hptr_a gw hr (GzStateInv.congr_blocks
       (fun x hx => (dropBlks_blocks_not_mem _ _ (fun hm => by obtain ⟨_, hd, _⟩ := hinv_d.owned_heap x hx; rw [dropBlks_blocks_mem _ _ hm] at hd; cases hd)).symm)
       (fun x _ hxa _ _ => (dropBlks_blocks_not_mem _ _ (fun hm => by rw [dropBlks_blocks_mem _ _ hm] at hxa; cases hxa)).symm) hinv_d) b hb
     have hnb : b ∉ bs := fun hm => (by obtain ⟨_, hs, _⟩ := hslot.is_stack b hm; simp [hs] at h_old)
     exact ⟨h_old.1, by rw [← hslot.agree b hnb]; exact h_old.2.1, h_old.2.2⟩⟩

noncomputable def gz_openSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzlibTU_fn_gz_open (GzOpenPre prog gEnv m0 os0) (FrozenGzOpenPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_osLocalEffect (gzOpenSpecs h userExt) gzlibTU_fn_gz_open (annotateCStmt (gzOpenAnnCfg prog gEnv m0 os0) gzlibTU_fn_gz_open.body)
    (GzOpenPre prog gEnv m0 os0) (FrozenGzOpenPost prog gEnv m0 os0) h.prog_fns_gz_open (erase_annotateCStmt _ _)
    gz_open_params_scalar (Or.inl rfl) (fun hp => hp.1)
    frozenGzOpenPost_eff frozenGzOpenPost_post_ext gzOpenPre_mono frozenGzOpenPost_post_drop
    (gz_open_vcFn h userExt)

/-! ## `gzopen` & `gzopen64` -/

private theorem gzopen_common_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fn : FnDef) (c : FnContract ClientView)
    (hfn : prog.fns fn.name = some fn) (hname : fn.name = c.fnName) (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hstat : prog.fnStatics fn.name = []) (hretTy : fn.retTy = .typedef "gzFile" (.ptr (.structTy "gzFile_s")))
    (hparams : fn.params = [⟨"path", .ptr (.const_ (.int .i8))⟩, ⟨"mode", .ptr (.const_ (.int .i8))⟩]) (hvar : fn.variadic = false ∧ c.variadic = false)
    (hbody : fn.body = .block [.returnStmt (some (.call (.var "gz_open") [.var "path", .unary .neg (.lit 1), .var "mode"]))])
    (hptys : c.paramTys = [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))])
    (hpre_eq : ∀ owned v m args, c.pre prog.tags owned v m args → ∃ p md, args = [p, md] ∧ OptCString m p ∧ OptCString m md)
    (hpost_mk : ∀ owned v m m' p md ret v', v' = (if ret == .null then v else v.addGz ret) → c.post prog.tags owned v m [p, md] ret m' v')
    (hnotMulti : c.fnName ∉ streamMultiOps := by decide) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c := by
  let Pre : Mem → OSState → List Val → Prop := fun m os args => LibGlobalsOk prog gEnv m0 os0 m os ∧ ∃ p md, args = [p, md] ∧ OptCString m p ∧ OptCString m md ∧
    DisjointFrom p (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧ DisjointFrom md (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)
  let Post : Mem → OSState → List Val → Val → Mem → OSState → Prop := fun m os args ret m' os' =>
    ∃ p md, args = [p, md] ∧ FrozenGzOpenPost prog gEnv m0 os0 m os [p, .int .i32 (BitVec.ofInt 32 (-1)), md] ret m' os'
  let specs : SpecEnv prog zlibPointerConfig (zlibExt userExt) := SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) (gz_openSpec h userExt).spec
  have hvc : vcFn prog zlibPointerConfig specs fn (annotateCStmt {} fn.body) Pre Post := by
    rw [vcFn_nonVoid (ty := .typedef "gzFile" (.ptr (.structTy "gzFile_s"))) hvar.1 hretTy rfl]
    rintro m os _ _ _ ⟨hlib, p, md, rfl, hp, hmd, hpd, hmdd⟩
    rw [hstat, List.nil_append, hbody]; dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
    rw [hparams]; simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]; unfold vcStmtGen; unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_open ?_
    have hlu : specs "gz_open" = some (gz_openSpec h userExt).spec := (gz_openSpec h userExt).insert_lookup _
    try dsimp only [CTy.unqual, SpecEnv.toContracts]; rw [hlu]; dsimp only [Option.map_some, CallSpec.toCallContract]
    refine ⟨(gz_openSpec h userExt).sym_eq, (gz_openSpec h userExt).retTy_eq.symm, by rw [(gz_openSpec h userExt).paramTys_eq], (gz_openSpec h userExt).variadic_eq.symm, ?_⟩
    unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    have hpv_ne : p ≠ .undef := hp.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, _, _, r, _⟩ => r ▸ Val.noConfusion)
    have hmdv_ne : md ≠ .undef := hmd.elim (fun r => r ▸ Val.noConfusion) (fun ⟨_, _, _, r, _⟩ => r ▸ Val.noConfusion)
    refine ⟨rfl, by decide, hpv_ne, ?_⟩; unfold vcCallArgs; refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    unfold vcCallArgs; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]; refine ⟨rfl, by decide, hmdv_ne, ?_⟩; unfold vcCallArgs
    have hco : Sem.coerceCallArgs m (gz_openSpec h userExt).spec.paramTys (gz_openSpec h userExt).spec.variadic [(p, .ptr (.const_ (.int .i8))), (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32), (md, .ptr (.const_ (.int .i8)))] = some [p, .int .i32 (BitVec.ofInt 32 (-1)), md] := by
      rw [(gz_openSpec h userExt).paramTys_eq, (gz_openSpec h userExt).variadic_eq]
      dsimp only [gzlibTU_fn_gz_open, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum, Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
      rcases hp with rfl | ⟨_, _, _, rfl, _⟩ <;> rcases hmd with rfl | ⟨_, _, _, rfl, _⟩ <;>
        simp [CTy.isVoid, CTy.unqual, bind, Option.bind, pure, Pure.pure]
    change match Sem.coerceCallArgs m (gz_openSpec h userExt).spec.paramTys (gz_openSpec h userExt).spec.variadic [(p, .ptr (.const_ (.int .i8))), (.int .i32 (BitVec.ofInt 32 (-1)), .int .i32), (md, .ptr (.const_ (.int .i8)))] with
      | some coerced => _ | none => False
    rw [hco, (gz_openSpec h userExt).pre_eq, (gz_openSpec h userExt).post_eq]
    refine ⟨⟨hlib, p, BitVec.ofInt 32 (-1), md, rfl, hp, hmd, hpd, hmdd⟩, fun rv m' os' hpo => ?_⟩
    have hfs : m'.freeStack [] = m' := by cases m'; simp [Mem.freeStack]
    rcases hpo.1.2.2.2.2.2 with ⟨rfl, _⟩ | ⟨gw, rfl, _⟩
    · apply vcReturn_ptr_null; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨p, md, rfl, hpo⟩
    · apply vcReturn_ptr_ptr; dsimp only [SymState.exitFn, List.map]; rw [hfs]; exact ⟨p, md, rfl, hpo⟩
  have cert := h.base.internalContractOK_of_fns hfn
  let fspec := FrozenCallSpec.of_vcFn_osLocalEffect specs fn (annotateCStmt {} fn.body) Pre Post hfn (erase_annotateCStmt {} _)
    (fun q hq => by rw [hparams] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
    (Or.inl (by rw [hretTy]; rfl)) (fun hp => hp.1)
    (fun _ _ ⟨_, _, _, ⟨⟨_, _, hstr, _⟩, alloced, heff, _⟩⟩ => ⟨[], fun _ => False, alloced, fun _ => False, heff, hstr, fun _ _ => ⟨fun ht => False.elim (touchesBlock_nil _ ht), id⟩⟩)
    (fun hle hblks ⟨p, md, hargs, hpo⟩ => ⟨p, md, hargs, frozenGzOpenPost_post_ext hle hblks hpo⟩)
    (fun hslot ⟨hlib, p, md, hargs, hp, hmd, hpd, hmdd⟩ => ⟨hslot.libGlobalsOk hlib, p, md, hargs,
      hp.imp id (fun ⟨b, o, l, r, hsl⟩ => ⟨b, o, l, r, by rwa [strlenAt_of_blocks_eq (hslot.agree b (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩),
      hmd.imp id (fun ⟨b, o, l, r, hsl⟩ => ⟨b, o, l, r, by rwa [strlenAt_of_blocks_eq (hslot.agree b (hslot.not_mem_of_some (strlenAt_spec hsl).choose_spec.1))]⟩), hpd, hmdd⟩)
    (fun {m_clean m m_after os os' args rv bs} hslot hstk ⟨hlib, p, md, hargs, hp, hmd, hpd, hmdd⟩ ⟨p', md', hargs', hpo⟩ => by
      rw [hargs] at hargs'; cases hargs'
      exact ⟨p, md, hargs, frozenGzOpenPost_post_drop hslot hstk ⟨hlib, p, BitVec.ofInt 32 (-1), md, rfl, hp, hmd, hpd, hmdd⟩ hpo⟩) hvc
  refine gz_to_contractSafe fspec hname ⟨hvar.2, hvar.1⟩ hproto (by rw [hparams, hptys]; rfl) (fun q hq => by rw [hparams] at hq; simp at hq; rcases hq with rfl | rfl <;> trivial)
    (fun v owned m os args hInv hcp _ hdisj_os => let ⟨p, md, hargs, hp, hmd⟩ := hpre_eq owned v m args hcp
      ⟨hInv.toLibGlobalsOk, p, md, hargs, hp, hmd, hdisj_os p (by rw [hargs]; simp), hdisj_os md (by rw [hargs]; simp)⟩)
    (fun v owned m os args ret m' os' hInv _ _ _ _ ⟨p, md, hargs, ⟨⟨_, _, hstr, _, _, hdisj⟩, alloced, heff, hna, hpa⟩⟩ => by
      subst hargs; rcases hdisj with ⟨rfl, _, _⟩ | ⟨gw, rfl, hin, _, _, hstrm, hfm, _, hgz_inv, _, _⟩
      · exact ⟨.null, by rw [hretTy]; rfl, [], fun _ => False, fun _ => False, fun _ => False, owned, v, heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun x h => False.elim (hna rfl x h)),
          fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim), fun _ hf => False.elim hf, fun _ h => Or.inl h, hpost_mk owned v m m' p md .null v (by simp), hInv.os_ro (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun x h => False.elim (hna rfl x h))) hstr⟩
      · obtain ⟨ha_own, hownf, hInv'⟩ := hInv.add_gz gw hfm hgz_inv heff (fun b hb => (hpa gw rfl hgz_inv b hb).1) hstr
          (GzStrmMsgSafe.of_stream_none hgz_inv hstrm) (GzRest.of_in_none hgz_inv hin)
        exact ⟨.ptr gw.gzBid 0, by rw [hretTy]; rfl, [], fun _ => False, alloced, fun _ => False, (fun b => owned b ∨ b ∈ gw.ownedList), v.addGz (.ptr gw.gzBid 0), heff,
          fun _ _ h => h.elim (fun ht => False.elim (touchesBlock_nil _ ht)) (fun h2 => h2.elim False.elim False.elim), ha_own, hownf, hpost_mk owned v m m' p md (.ptr gw.gzBid 0) _ (by simp), hInv'⟩)
    hnotMulti

theorem gzopen_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzopen_contract :=
  gzopen_common_safe h gzlibTU_fn_gzopen gzopen_contract h.prog_fns_gzopen rfl h.prog_fnProtos_gzopen h.prog_fnStatics_gzopen rfl rfl ⟨rfl, rfl⟩ rfl rfl
    (fun _ _ _ args hp => by cases args with | nil => cases hp | cons a l => cases l with | nil => cases hp | cons b l2 => cases l2 with | nil => exact ⟨a, b, rfl, hp.1, hp.2⟩ | cons _ _ => cases hp)
    (fun _ _ _ _ _ _ _ _ h => by simpa [gzopen_contract] using h)

theorem gzopen64_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite Zlib.Gzlib.gzopen64_contract :=
  gzopen_common_safe h gzlibTU_fn_gzopen64 gzopen64_contract h.prog_fns_gzopen64 rfl h.prog_fnProtos_gzopen64 h.prog_fnStatics_gzopen64 rfl rfl ⟨rfl, rfl⟩ rfl rfl
    (fun _ _ _ args hp => by cases args with | nil => cases hp | cons a l => cases l with | nil => cases hp | cons b l2 => cases l2 with | nil => exact ⟨a, b, rfl, hp.1, hp.2⟩ | cons _ _ => cases hp)
    (fun _ _ _ _ _ _ _ _ h => by simpa [gzopen64_contract] using h)

end Zlib.Proof
