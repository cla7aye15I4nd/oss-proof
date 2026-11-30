import Zlib.Proof.Trees.Flush.Block.Main

/-!
# `_tr_flush_block` stage (ii), `level > 0`, statement 1 (`Zlib.Proof.TreesFlushBlockDt`)

`if (s->strm->data_type == Z_UNKNOWN) s->strm->data_type = detect_data_type(s);`

* `tfb_vcR_strm_fld`: reading `s->strm->fld` through the `internal_state` / `z_stream_s` schemas.
* `tfb_dt_vc`: the whole statement; the continuation receives the new memory `m1` together with
  `TfbDtEff m m1 sb soff` (only `data_type` of the stream may have changed).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem fd_zs_data_type : zStreamSchema.field? "data_type" = some ⟨"data_type", 88, .int .i32, 4, 4⟩ := rfl

theorem tfb_structAt_zs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {sb : BlockId} {soff : Int64}
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) :
    StructAt prog.tags m sb soff zStreamSchema true FieldVals.empty := by
  obtain ⟨b, o, blk, hp, hb, hrw, hin, hal⟩ := htc
  cases hp
  refine ⟨zStreamLayoutOK_of_init h, ⟨blk, hb, fun _ => hrw, ?_, ?_⟩, fun _ _ _ hv => by cases hv⟩
  · rw [h.prog_tags_eq, sizeofTy_z_stream_s] at hin; exact hin
  · rw [h.prog_tags_eq, alignofTy_z_stream_s] at hal; exact hal

/-- Read `s->strm->fld`. -/
theorem tfb_vcR_strm_fld {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {st sb : BlockId} {soff : Int64}
    {fld : String} {fd : FieldDesc} {v : Val} {valsS : FieldVals}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : r.lookup "s" = some (.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hstrm : readField? prog.tags m (.ptr st 0) "internal_state" "strm" = some (.ptr sb soff))
    (hsS : StructAt prog.tags m sb soff zStreamSchema true valsS)
    (hf : zStreamSchema.field? fld = some fd) (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hvS : valsS fld = some v)
    (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.arrow (.arrow (.var "s") "strm") fld) K := by
  rw [vcExprR_arrow_mk]
  refine vcExprR_arrow_readField?_schema (x := "s") (b := st) (off := 0)
    (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
    hreg (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) hstrm ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hsS.layoutOK.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl hf]
  exact hsS.vc_read_match hf hnonAgg (by intro _ hp; cases hp) hvS hk

/-- Lvalue `s->strm->fld`. -/
theorem tfb_vcL_strm_fld {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {st sb : BlockId} {soff : Int64}
    {fld : String} {fd : FieldDesc} {valsS : FieldVals}
    {K : BlockId → Int64 → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : r.lookup "s" = some (.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hstrm : readField? prog.tags m (.ptr st 0) "internal_state" "strm" = some (.ptr sb soff))
    (hsS : StructAt prog.tags m sb soff zStreamSchema true valsS)
    (hf : zStreamSchema.field? fld = some fd)
    (hk : K sb (Int64.ofInt (soff.toInt + fd.off)) fd.ty { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.arrow (.arrow (.var "s") "strm") fld) K := by
  rw [vcExprL_arrow_mk]
  refine vcExprR_arrow_readField?_schema (x := "s") (b := st) (off := 0)
    (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
    hreg (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) hstrm ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hsS.layoutOK.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl hf]
  exact hk

theorem tfb_ctr_detect {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "detect_data_type" =
      some (TreesTallyDetect.detectDataTypeSpec h userExt).spec.toCallContract := by
  have e1 : (biWindupSpec h userExt).spec.sym = "bi_windup" := (biWindupSpec h userExt).sym_eq
  have e2 : (initBlockSpec h userExt).spec.sym = "init_block" := (initBlockSpec h userExt).sym_eq
  have e3 : (TreesSend.sendAllTreesSpec h userExt).spec.sym = "send_all_trees" :=
    (TreesSend.sendAllTreesSpec h userExt).sym_eq
  have e4 : (TreesCompress.compressBlockSpec h userExt).spec.sym = "compress_block" :=
    (TreesCompress.compressBlockSpec h userExt).sym_eq
  have e5 : (trStoredBlockRawSpec h userExt).spec.sym = "_tr_stored_block" := (trStoredBlockRawSpec h userExt).sym_eq
  have e6 : (TreesBlTree.buildBlTreeSpec h userExt).spec.sym = "build_bl_tree" :=
    (TreesBlTree.buildBlTreeSpec h userExt).sym_eq
  have e7 : (TreesBuildTree.buildTreeSpec h userExt).spec.sym = "build_tree" :=
    (TreesBuildTree.buildTreeSpec h userExt).sym_eq
  have e8 : (TreesTallyDetect.detectDataTypeSpec h userExt).spec.sym = "detect_data_type" :=
    (TreesTallyDetect.detectDataTypeSpec h userExt).sym_eq
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv, Zlib.Proof.SpecEnv.insert, insertSpec]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp

def tfbPos : List AnnStmt :=
  match tfbThen0 with
  | .block ss => ss
  | _ => []

def tfbPosDt : AnnStmt :=
  match tfbPos with
  | a :: _ => a
  | _ => .nop

theorem tfbPosDt_eq : tfbPosDt =
    .ifStmt (.binary .eq (.arrow (.arrow (.var "s") "strm") "data_type") (.lit 2))
      (.expr (.assign .eq (.arrow (.arrow (.var "s") "strm") "data_type")
        (.call (.var "detect_data_type") [.var "s"]))) none := rfl

/-- Read a `z_stream_s` field outside the `data_type` bytes after a `BlkMut` confined to them. -/
theorem tfb_zs_rf_bm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {sb : BlockId} {soff : Int64}
    {vals : FieldVals} {P : Nat → Prop} {fld : String} {fd : FieldDesc}
    (hsS : StructAt prog.tags m sb soff zStreamSchema true vals) (hbm : BlkMut m m' sb P)
    (hP : ∀ i, P i → soff.toInt.toNat + 88 ≤ i ∧ i < soff.toInt.toNat + 88 + 4)
    (hf : zStreamSchema.field? fld = some fd) (hd : fd.off + fd.sz ≤ 88 ∨ 92 ≤ fd.off) :
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := by
  obtain ⟨blk, hb, _, hin, _⟩ := hsS.cell
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hok := zStreamLayoutOK_of_init h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl := hok.fieldLayoutSome fd hmem
  have hsz := (hok.fieldSizesAligns fd hmem).1
  have hle := (hok.fieldMeta hmem).2.1
  unfold readField?
  dsimp only [bind, Option.bind]
  simp only [zStreamSchema] at hfl hle hblk_in
  rw [← hname, hfl]
  dsimp only
  have hoff : (Int64.ofInt (soff.toInt + fd.off)).toInt = soff.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  exact hbm.readVal_unchanged hb (fun j hj hp => by
    have := hP _ hp
    rw [hoff] at this
    rw [hsz] at hj
    omega)

theorem tfb_strmFields_disj : ∀ fld ∈ tfbStrmFields, ∃ fd, zStreamSchema.field? fld = some fd ∧
    (fd.off + fd.sz ≤ 88 ∨ 92 ≤ fd.off) := by
  intro fld hf
  simp only [tfbStrmFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, by decide⟩

/-- Effect of the `data_type` statement on memory. -/
def TfbDtEff (tags : TypeEnv) (m m1 : Mem) (sb : BlockId) (soff : Int64) : Prop :=
  (∃ P : Nat → Prop, BlkMut m m1 sb P ∧ ∀ i, P i → soff.toInt.toNat + 88 ≤ i ∧ i < soff.toInt.toNat + 88 + 4) ∧
  (∀ fld ∈ tfbStrmFields,
    readField? tags m1 (.ptr sb soff) "z_stream_s" fld = readField? tags m (.ptr sb soff) "z_stream_s" fld) ∧
  (∃ dt, readIntField? tags m1 (.ptr sb soff) "z_stream_s" "data_type" = some dt)

theorem tfb_dt_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m : Mem} {os : OSState} {st sb : BlockId} {soff : Int64} {bufPtr : Val} {storedLen : BV64}
    {last : BV32} {dt : Int}
    (hstrm : readField? prog.tags m (.ptr st 0) "internal_state" "strm" = some (.ptr sb soff))
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hdt : readIntField? prog.tags m (.ptr sb soff) "z_stream_s" "data_type" = some dt)
    (hddt : TreesTallyDetect.DetectDataTypePre prog gEnv m0 os0 m os [.ptr st 0])
    (hk : ∀ m1, TfbDtEff prog.tags m m1 sb soff →
      J { regs := tfbRegs0 st bufPtr storedLen last, stack := [], mem := m1, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegs0 st bufPtr storedLen last, stack := [], mem := m, os := os } tfbPosDt := by
  have hsS0 := tfb_structAt_zs h htc
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema (zStreamLayoutOK_of_init h) rfl fd_zs_data_type rfl hdt
  have hsS := hsS0.withField fd_zs_data_type hrv
  rw [tfbPosDt_eq, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine tfb_vcR_strm_fld (v := .int .i32 (BitVec.ofInt IntKind.i32.bits dt)) h rfl hstrm hsS fd_zs_data_type
    (by decide) (by simp [FieldVals.set]) ?_
  vc_steps
  refine ⟨fun _ => ?_, fun _ => hk m ⟨⟨fun _ => False, BlkMut.refl m sb, fun _ hf => hf.elim⟩,
    fun _ _ => rfl, ⟨dt, hdt⟩⟩⟩
  rw [vcExprDiscard_assign_arrow_mk]
  refine tfb_vcL_strm_fld h rfl hstrm hsS fd_zs_data_type ?_
  simp only [show isAggTy (CTy.int IntKind.i32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  let fdd := TreesTallyDetect.detectDataTypeSpec h userExt
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_detect_data_type ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_detect h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fdd.sym_eq.symm, fdd.retTy_eq.symm, by rw [fdd.paramTys_eq], fdd.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [tfbRegs0, tfbParamRegs]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m fdd.spec.paramTys fdd.spec.variadic
      [(.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr st 0] := by
    rw [fdd.paramTys_eq, fdd.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨st, 0, rfl⟩)
  rw [hco]; dsimp only; rw [fdd.pre_eq]
  refine ⟨hddt, ?_⟩
  intro rv m' os' hpost
  rw [fdd.post_eq] at hpost
  obtain ⟨hmu, hos', _, ⟨r, rfl, _⟩, _⟩ := hpost
  subst hos'
  have hsS' := hsS.of_blocks_eq (hmu.2 sb)
  obtain ⟨blk', hblk'⟩ := hsS'.blk_some
  refine ⟨⟨blk', hblk'⟩, ?_⟩
  dsimp only
  refine ⟨fun _ hp => (List.not_mem_nil hp).elim, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m'', hw, hsS'', hmmr⟩ := hsS'.writeField_some fd_zs_data_type rfl
    (v := .int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 r))) ⟨_, rfl⟩
  rw [hw]
  have hbm0 : BlkMut m m' sb (fun _ => False) :=
    ⟨hmu.1, fun b _ => hmu.2 b, fun s0 hs0 => ⟨s0, (hmu.2 sb).trans hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩⟩
  have hP12 : ∀ i, ((fun _ => False) i ∨
      (soff.toInt.toNat + 88 ≤ i ∧ i < soff.toInt.toNat + 88 + 4)) →
      soff.toInt.toNat + 88 ≤ i ∧ i < soff.toInt.toNat + 88 + 4 := fun i hi => by
    rcases hi with hf | ⟨h1, h2⟩
    · exact hf.elim
    · exact ⟨h1, h2⟩
  have hbmw := BlkMut.of_memMutRange hmmr
  have hrd := hsS''.readField (v := .int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 r)))
    fd_zs_data_type (by simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte])
  dsimp only
  refine hk m'' ⟨⟨_, hbm0.trans hbmw, hP12⟩, fun fld hf => ?_,
    ⟨(BitVec.ofInt IntKind.i32.bits (valIntNum .i32 r)).toInt, ?_⟩⟩
  · obtain ⟨fd, hfd, hd⟩ := tfb_strmFields_disj fld hf
    exact (tfb_zs_rf_bm h hsS' hbmw (fun i hi => hi) hfd hd).trans
      (readField?_congr_block prog.tags (hmu.2 sb))
  · have hfl := (zStreamLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_zs_data_type).1
    simp only [zStreamSchema] at hfl
    unfold readIntField? readField?
    simp only [hfl, bind, Option.bind]
    rw [hrd]

end Zlib.Proof.TreesFlushBlock
