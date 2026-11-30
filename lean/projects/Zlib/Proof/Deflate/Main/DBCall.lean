import Zlib.Proof.Deflate.Main.DispBody

/-!
# `deflate()` — the block-function call (`Zlib.Proof.DeflateMainDBCall`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dm_vcExprR_config_table_func {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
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


set_option hygiene false in
local macro "dm_ctr" key:term : tactic => `(tactic| (
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  have e6 : (TreesCore.trStoredBlockSpec' h userExt).spec.sym = "_tr_stored_block" :=
    (TreesCore.trStoredBlockSpec' h userExt).sym_eq
  have e7 : (TreesCore.trAlignSpec' h userExt).spec.sym = "_tr_align" := (TreesCore.trAlignSpec' h userExt).sym_eq
  have e8 : (putShortMSBSpec h userExt).spec.sym = "putShortMSB" := (putShortMSBSpec h userExt).sym_eq
  have e9 : (flushPendingSpec h userExt).spec.sym = "flush_pending" := (flushPendingSpec h userExt).sym_eq
  have e10 : (deflateStateCheckSpec h userExt).spec.sym = "deflateStateCheck" :=
    (deflateStateCheckSpec h userExt).sym_eq
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "memset"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "memcpy"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "crc32_z"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "crc32"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show _ ≠ "adler32"; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e6]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e7]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e8]; decide)]
  try rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e9]; decide)]
  rw [← $key, Zlib.Proof.SpecEnv.insert_self]
  rfl))

theorem dm_ctr_stored {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "deflate_stored" = some B.stored.spec.toCallContract := by
  dm_ctr e5

theorem dm_ctr_fast {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "deflate_fast" = some B.fast.spec.toCallContract := by
  dm_ctr e4

theorem dm_ctr_slow {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "deflate_slow" = some B.slow.spec.toCallContract := by
  dm_ctr e3

theorem dm_ctr_rle {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "deflate_rle" = some B.rle.spec.toCallContract := by
  dm_ctr e2

theorem dm_ctr_huff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "deflate_huff" = some B.huff.spec.toCallContract := by
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [← e1, Zlib.Proof.SpecEnv.insert_self]
  rfl

theorem dm_vc_fn {prog : Prog} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState} {x : String}
    {ret : CTy} {ps : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop} {o : Option (Val × CTy)}
    (ho : o = none) (hg : gEnv.lookup x = none) (he : Sem.enumConst? prog.tags x = none)
    (hp : prog.fnProtos x = some (ret, ps, va))
    (hk : K (.fnPtr x) (.fnPtr ret ps va) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcVarCont prog gEnv r [] m os [] [] x K o := by
  subst ho
  unfold vcVarCont
  simp only [List.lookup]
  rw [hg]; dsimp only; rw [he]; dsimp only; rw [hp]; exact hk

theorem dm_bs_cast (r : BitVec IntKind.u32.bits) :
    vcPureCast? dmBsTy (.int .u32 r) = some (.int .u32 r) := by
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
    valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The return value of a block function. -/
theorem dm_bpost_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m' : Mem} {os os' : OSState}
    {args : List Val} {rv : Val}
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 mm os args rv m' os') :
    ∃ r : BitVec IntKind.u32.bits, rv = .int .u32 r := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, hret, _⟩, _⟩ := hpo
  exact ⟨r, hret⟩

set_option hygiene false in
/-- The tail of an indirect block-function call, after the callee is known. -/
local macro "dm_bcall2 " F:term ", " ctr:term ", " hpre:term ", " sym:term : tactic => `(tactic| (
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts $sym with
    | none => False | some spec => _
  rw [$ctr h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨($F).sym_eq, ($F).retTy_eq.symm, by rw [($F).paramTys_eq]; rfl, ($F).variadic_eq.symm, ?_⟩
  vc_steps
  rw [show (dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf)).lookup "s" =
    some (Val.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr) from rfl]
  unfold vcVarCont
  refine ⟨by decide, by simp, by simp, ?_⟩
  vc_steps
  rw [show (dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf)).lookup "flush" =
    some (Val.int IntKind.i32 flush, CTy.int IntKind.i32) from rfl]
  unfold vcVarCont
  refine ⟨by decide, by simp, by simp, ?_⟩
  vc_steps
  have hco : coerceCallArgs mm ($F).spec.paramTys ($F).spec.variadic
      [(.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .i32 flush, (CTy.int IntKind.i32).decay)] = some [.ptr dw.stBid 0, .int .i32 flush] := by
    rw [($F).paramTys_eq, ($F).variadic_eq]
    simp [deflateTU_fn_deflate_stored, deflateTU_fn_deflate_huff, deflateTU_fn_deflate_rle,
      deflateTU_fn_deflate_fast, deflateTU_fn_deflate_slow, Sem.coerceCallArgs, Sem.castVal, CTy.unqual,
      CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard, CTy.decay]
  first | rw [hco] | (simp only [CTy.decay] at hco ⊢; rw [hco])
  dsimp only
  refine ⟨$hpre, fun rv m' os' hpo => ?_⟩
  have hpo' := hpo
  rw [($F).post_eq] at hpo'
  obtain ⟨r, rfl⟩ := dm_bpost_ret hpo'
  refine vcCast_of_pure (dm_bs_cast r) ⟨⟨_, rfl⟩, ?_⟩
  have hco' : DMDBCallOut B mm os dw.stBid flush m' os' r := ⟨_, by simp, hpo⟩
  intro bv' e; rw [e]; exact hK m' os' r hco'))

set_option hygiene false in
/-- The tail of a direct block-function call `bstate = f(s, flush)`. -/
local macro "dm_bcall " F:term ", " ctr:term ", " proto:term ", " hpre:term ", " sym:term : tactic => `(tactic| (
  vc_steps
  refine dm_vc_fn (by simp [dmRegs3]) (h.base.gEnv_lookup_none _ (by decide))
    (by rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)) $proto ?_
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts $sym with
    | none => False | some spec => _
  rw [$ctr h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨($F).sym_eq, ($F).retTy_eq.symm, by rw [($F).paramTys_eq], ($F).variadic_eq.symm, ?_⟩
  vc_steps
  rw [show (dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf)).lookup "s" =
    some (Val.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr) from rfl]
  unfold vcVarCont
  refine ⟨by decide, by simp, by simp, ?_⟩
  vc_steps
  rw [show (dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf)).lookup "flush" =
    some (Val.int IntKind.i32 flush, CTy.int IntKind.i32) from rfl]
  unfold vcVarCont
  refine ⟨by decide, by simp, by simp, ?_⟩
  vc_steps
  have hco : coerceCallArgs mm ($F).spec.paramTys ($F).spec.variadic
      [(.ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .i32 flush, (CTy.int IntKind.i32).decay)] = some [.ptr dw.stBid 0, .int .i32 flush] := by
    rw [($F).paramTys_eq, ($F).variadic_eq]
    simp [deflateTU_fn_deflate_stored, deflateTU_fn_deflate_huff, deflateTU_fn_deflate_rle,
      deflateTU_fn_deflate_fast, deflateTU_fn_deflate_slow, Sem.coerceCallArgs, Sem.castVal, CTy.unqual,
      CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard, CTy.decay]
  first | rw [hco] | (simp only [CTy.decay] at hco ⊢; rw [hco])
  dsimp only
  refine ⟨$hpre, fun rv m' os' hpo => ?_⟩
  have hpo' := hpo
  rw [($F).post_eq] at hpo'
  obtain ⟨r, rfl⟩ := dm_bpost_ret hpo'
  refine vcCast_of_pure (dm_bs_cast r) ⟨⟨_, rfl⟩, ?_⟩
  have hco' : DMDBCallOut B mm os dw.stBid flush m' os' r := ⟨_, by simp, hpo⟩
  intro bv' e; rw [e]; exact hK m' os' r hco'))

/-- Named hypothesis (semantic): the frozen preconditions of the block function selected by `level` / `strategy`
(for the table branch, the function named in `configuration_table[level]`). -/
def DMDBPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    ∀ lvl sg, readIntField? prog.tags mm (.ptr st 0) "internal_state" "level" = some lvl →
      readIntField? prog.tags mm (.ptr st 0) "internal_state" "strategy" = some sg →
      (lvl = 0 → B.stored.spec.pre mm os [.ptr st 0, .int .i32 flush]) ∧
      (lvl ≠ 0 → sg = 2 → B.huff.spec.pre mm os [.ptr st 0, .int .i32 flush]) ∧
      (lvl ≠ 0 → sg ≠ 2 → sg = 3 → B.rle.spec.pre mm os [.ptr st 0, .int .i32 flush]) ∧
      (lvl ≠ 0 → sg ≠ 2 → sg ≠ 3 → ∀ c ∈ [B.stored.spec, B.fast.spec, B.slow.spec],
        c.sym = (configurationTableVals[lvl.toNat]!).2.2.2.2 → c.pre mm os [.ptr st 0, .int .i32 flush])

theorem dmDBCall_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hP : DMDBPre B) : DMDBCall h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm K E
  have hok_d := internalStateLayoutOK_of_init h
  have hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
  have hdw := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, lvl, sg, _, _, _, _, hlv, hl0, hl9, hsg, hs0, hs4⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.1
  have P := hP m mc m3 os sb soff flush st lf dw mm E lvl sg (hdw ▸ hlv) (hdw ▸ hsg)
  subst hdw
  obtain ⟨k, rfl⟩ : ∃ k : Nat, lvl = k := ⟨lvl.toNat, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Nat, sg = j := ⟨sg.toNat, by omega⟩
  have hK : ∀ m1 os1 bs, DMDBCallOut B mm os dw.stBid flush m1 os1 bs →
      ({ K with normal := fun s' => ∃ m1 os1 bs, DMDBCallOut B mm os dw.stBid flush m1 os1 bs ∧
        s' = { regs := dmRegsB sb soff flush dw.stBid lf (.int .u32 bs), stack := [], mem := m1, os := os1 } } :
        ContPost).normal { regs := dmRegsB sb soff flush dw.stBid lf (.int .u32 bs), stack := [], mem := m1, os := os1 } :=
    fun m1 os1 bs hc => ⟨m1, os1, bs, hc, rfl⟩
  dsimp only [dmDBStmts, dmDispThen, dmDispStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  vc_steps
  have rLV := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlv
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "level")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rLV
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  rw [dm_toInt_small k (by omega), show (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 by decide]
  by_cases hk0 : (k : Int) = 0
  · simp only [hk0, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    dm_bcall B.stored, dm_ctr_stored, h.prog_fnProtos_deflate_stored, P.1 hk0, "deflate_stored"
  · simp only [hk0, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    have rSG := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsg
    vc_steps
    apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strategy")
      (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
    · exact rSG
    rw [vcExprR_lit_mk]
    refine dm_eqi ?_
    rw [dm_toInt_small j (by omega), show (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 by decide]
    by_cases hj2 : (j : Int) = 2
    · simp only [hj2, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
        true_implies]
      dm_bcall B.huff, dm_ctr_huff, h.prog_fnProtos_deflate_huff, P.2.1 hk0 hj2, "deflate_huff"
    · simp only [hj2, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
        true_implies]
      vc_steps
      apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strategy")
        (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
      · exact rSG
      rw [vcExprR_lit_mk]
      refine dm_eqi ?_
      rw [dm_toInt_small j (by omega), show (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 by decide]
      by_cases hj3 : (j : Int) = 3
      · simp only [hj3, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
          true_implies]
        dm_bcall B.rle, dm_ctr_rle, h.prog_fnProtos_deflate_rle, P.2.2.1 hk0 hj2 hj3, "deflate_rle"
      · simp only [hj3, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
          true_implies]
        vc_steps
        obtain ⟨b_ct, blk_ct, hlu_ct, hm0_ct, hro_ct, _, hsz_ct, _, hct_rows⟩ := h.configuration_table_prop
        have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1.1.2.1
        have hm_ct : mm.blocks b_ct = some blk_ct := libGlobals_ro_block_eq_dw h hlibm hm0_ct hro_ct
        obtain ⟨_, _, _, _, fnm, _, _, _, _, hrvf, _, _, _, _, hfnm, _, _, _, _, hfn3⟩ := hct_rows k (by omega)
        have hrvf' : Sem.readVal prog.tags mm b_ct (Int64.ofNat (16 * k + 8)) configFuncFieldTy =
            some (.fnPtr fnm) := by rw [readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; exact hrvf
        have hsa := (dm_stCell h hinvm).withField (fld := "level") (by deflate_schema_field_tac)
          (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rLV)
        refine dm_vcExprR_config_table_func (lvl := (k : Int)) (fnm := fnm)
          (fd := ⟨"func", 8, configFuncFieldTy, 8, 8⟩) h hlu_ct hm_ct hsz_ct (by simp [dmRegsB, dmRegs3])
          rfl rfl hsa (by simp) rfl (FieldVals.set_self _ _ _) (by omega) (by omega) rfl rfl
          (by simpa using hrvf') ?_
        have hPt := P.2.2.2 hk0 hj2 hj3
        simp only [Int.toNat_natCast] at hPt
        rcases hfn3 with rfl | rfl | rfl
        · dm_bcall2 B.stored, dm_ctr_stored, hPt _ (by simp) (B.stored.sym_eq.trans hfnm), "deflate_stored"
        · dm_bcall2 B.fast, dm_ctr_fast, hPt _ (by simp) (B.fast.sym_eq.trans hfnm), "deflate_fast"
        · dm_bcall2 B.slow, dm_ctr_slow, hPt _ (by simp) (B.slow.sym_eq.trans hfnm), "deflate_slow"

end Zlib.Proof
