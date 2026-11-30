import Zlib.Proof.Deflate.Api.Params.Params4
import Zlib.Proof.Deflate.Main.LeadThen

/-!
# `deflateParams` segment 3a (`Zlib.Proof.DeflateApiParams5`): `func = configuration_table[s->level].func`
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Copy of `dm_stCell` (DeflateMainInitSem), decoupled from that import chain. -/
theorem dap_stCell {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) :
    StructAt prog.tags m dw.stBid 0 internalStateSchema true FieldVals.empty := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv.1.2.1
  refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hb, hk, hp, by exact hsz, by exact hal⟩ ?_
  intro blk' hb'
  have rStrm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := hinv.1
    exact hs
  have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
  rw [h0] at hrs
  exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs

theorem dap_vcExprR_config_table_func {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b_ct : BlockId} {blk_ct : Block} {stBid : BlockId} {vals : FieldVals}
    {lvl : Int} {fld : String} {fd : FieldDesc} {fnm : String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlu : gEnv.lookup "configuration_table" = some (b_ct, configConstTy.array (some 10)))
    (hb_ct : s.mem.blocks b_ct = some blk_ct)
    (hsz_ct : blk_ct.size = 160)
    (hreg_ct : s.regs.lookup "configuration_table" = none)
    (hstk_ct : s.stack.lookup "configuration_table" = none)
    (hs_reg : s.regs.lookup "s" =
      some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hs_at : StructAt prog.tags s.mem stBid 0 internalStateSchema true vals)
    (hnmv_s : "s" ∉ mv)
    (hmh : mh = [])
    (hlvl_val : vals "level" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits lvl)))
    (hlvl_lo : 0 ≤ lvl) (hlvl_hi : lvl ≤ 9)
    (hf : configSchema.field? fld = some fd)
    (hfty : fd.ty = configFuncFieldTy)
    (hrv : Sem.readVal prog.tags s.mem b_ct (Int64.ofNat (16 * lvl.toNat + fd.off)) configFuncFieldTy =
      some (.fnPtr fnm))
    (hk : K (.fnPtr fnm) fd.ty.decay s mv []) :
    vcExprR prog cfg contracts gEnv s mv mh
      (.member (.index (.var "configuration_table") (.arrow (.var "s") "level")) fld) K := by
  subst hmh
  have hok_cfg := configLayoutOK_of_init h
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl_cfg : fieldLayout? prog.tags configConstTy fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual]
    have hu : configConstTy.unqual = configSchema.ty := rfl
    rw [hu, ← hname_fd]
    exact hok_cfg.fieldLayoutSome fd hmem_fd
  have hlvl_toInt : (BitVec.ofInt IntKind.i32.bits lvl).toInt = lvl := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hadd_ct : Sem.evalPtrAdd cfg prog.tags s.mem (.ptr b_ct 0) configConstTy lvl =
      some (.ptr b_ct (Int64.ofInt (16 * lvl))) := by
    have hsz16 : sizeofTy prog.tags configConstTy = 16 := by
      rw [← sizeofTy_unqual]; exact hok_cfg.sizeEq
    by_cases hkz : (lvl == 0 && cfg.allowAddZeroAny) = true
    · have hl0 : lvl = 0 := by
        have h1 := (Bool.and_eq_true _ _).mp hkz |>.1
        simpa using h1
      subst hl0; unfold Sem.evalPtrAdd; rw [hkz]; rfl
    · have hkz_f : (lvl == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
      have hmax16 : max (1 : Int) (16 : Nat) = 16 := by decide
      unfold Sem.evalPtrAdd
      simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb_ct, hsz16,
        show (0 : Int64).toInt = 0 from rfl, Int.zero_add, hmax16,
        bind, Option.bind, guard, Pure.pure]
      have hg : (0 ≤ lvl * 16 && lvl * 16 ≤ (blk_ct.size : Int)) = true := by
        rw [hsz_ct]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [hg]; simp only [↓reduceIte, Option.some.injEq]
      rw [Int.mul_comm]
  have hoff_eq : Int64.ofInt ((Int64.ofInt (16 * lvl)).toInt + (fd.off : Int)) =
      Int64.ofNat (16 * lvl.toNat + fd.off) := by
    obtain ⟨_, hfd_le, _, _⟩ := hok_cfg.fieldMeta hmem_fd
    have hsz_c : configSchema.size = 16 := rfl
    have h1 : (Int64.ofInt (16 * lvl)).toInt = 16 * lvl := int64_ofInt_toInt (by omega) (by omega)
    rw [h1]
    have h2 : 16 * lvl + (fd.off : Int) = ((16 * lvl.toNat + fd.off : Nat) : Int) := by omega
    rw [h2]
    exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  have hrv_fd : Sem.readVal prog.tags s.mem b_ct (Int64.ofNat (16 * lvl.toNat + fd.off)) fd.ty =
      some (.fnPtr fnm) := by
    rw [hfty]; exact hrv
  unfold vcExprR vcExprL
  refine vcExprR_var_global_array hreg_ct hstk_ct hlu ?_
  refine vcExprR_arrow_var_structAt hs_reg (by decide) hnmv_s rfl rfl hs_at
    (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp) hlvl_val ?_
  simp only [CTy.unqual, Sem.valAsInt?, IntKind.signed, ↓reduceIte]
  rw [hlvl_toInt, hadd_ct]
  dsimp only
  rw [hfl_cfg]
  dsimp only
  rw [hoff_eq]
  rw [hfty] at hrv_fd hk ⊢
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy]
  rw [hrv_fd]
  dsimp only
  refine ⟨rfl, ⟨blk_ct, hb_ct⟩, ?_, hk⟩
  intro _ hp; cases hp



/-- Registers after `func = configuration_table[s->level].func;`. -/
def dapRegs3 (sb : BlockId) (soff : Int64) (lv st : BitVec IntKind.i32.bits) (stB : BlockId) (fnm : String) :
    RegEnv :=
  [("func", Val.fnPtr fnm, dapFuncTy),
   ("s", Val.ptr stB 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("strategy", Val.int IntKind.i32 st, CTy.int IntKind.i32),
   ("level", Val.int IntKind.i32 lv, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 3b–5): the body from the flush condition onward; `func` holds the
compression function of the old level `k` (`configurationTableVals[k]`). -/
def DapTail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (k : Nat),
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int) → k ≤ 9 →
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      (dapKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
      { regs := dapRegs3 sb soff lv' st dw.stBid (configurationTableVals[k]!).2.2.2.2, stack := [], mem := mc,
        os := os } (dapStmts.drop 7)

theorem dapTail2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (ht : DapTail3 h userExt fd) : DapTail2 h userExt fd := by
  intro m mc os sb soff lv st lv' dw hpre hinv hmu hlibc a1 a2 a3 a4
  have hok_d := internalStateLayoutOK_of_init h
  have hinvc : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw := DeflateApi.DeflateStateInv.congr_all hmu.2 hinv
  obtain ⟨_, _, _, lvl, _, _, _, _, _, hlv, hl0, hl9, _⟩ := hinvc.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k, rfl⟩ : ∃ k : Nat, lvl = k := ⟨lvl.toNat, by omega⟩
  have hlvm : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int) :=
    (readIntField?_congr_block _ (hmu.2 _)).symm.trans hlv
  have hseg := ht m mc os sb soff lv st lv' dw k hpre hinv hmu hlibc a1 a2 a3 a4 hlvm (by omega)
  have hsplit : dapStmts.drop 6 = (dapStmts.drop 6).take 1 ++ dapStmts.drop 7 := by
    have e7 : dapStmts.drop 7 = (dapStmts.drop 6).drop 1 := by rw [List.drop_drop]
    rw [e7]; exact (List.take_append_drop 1 _).symm
  rw [hsplit]
  refine vcStmtListGen_append (J := fun s' => s' = ⟨dapRegs3 sb soff lv' st dw.stBid
      (configurationTableVals[k]!).2.2.2.2, [], mc, os⟩)
    (fun _ => rfl) (fun _ => rfl) ?_ (fun s' hs' => hs' ▸ hseg)
  dsimp only [dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [dapRegs2, List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  vc_steps
  have rLV := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlv
  obtain ⟨b_ct, blk_ct, hlu_ct, hm0_ct, hro_ct, _, hsz_ct, _, hct_rows⟩ := h.configuration_table_prop
  have hm_ct : mc.blocks b_ct = some blk_ct := libGlobals_ro_block_eq_dw h hlibc hm0_ct hro_ct
  obtain ⟨_, _, _, _, fnm, _, _, _, _, hrvf, _, _, _, _, hfnm, _, _, _, _, _⟩ := hct_rows k (by omega)
  have hrvf' : Sem.readVal prog.tags mc b_ct (Int64.ofNat (16 * k + 8)) configFuncFieldTy =
      some (.fnPtr fnm) := by rw [readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; exact hrvf
  have hsa := (dap_stCell h hinvc).withField (fld := "level") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rLV)
  refine dap_vcExprR_config_table_func (lvl := (k : Int)) (fnm := fnm)
    (fd := ⟨"func", 8, configFuncFieldTy, 8, 8⟩) h hlu_ct hm_ct hsz_ct (by simp [dapRegs2])
    rfl rfl hsa (by simp) rfl (FieldVals.set_self _ _ _) (by omega) (by omega) rfl rfl
    (by simpa using hrvf') ?_
  subst hfnm
  vc_steps
  simp only [dapFuncTy, CTy.unqual, CTy.isVoid, CTy.intKind?, CTy.isConst, Bool.false_eq_true, ↓reduceIte,
    vcBindVal, true_and]
  refine ⟨?_, ?_⟩
  · simp only [ValScalarTyped, CTy.unqual]
    exact Or.inr ⟨_, rfl⟩
  · rfl

end Zlib.Proof.DeflateApiParams
