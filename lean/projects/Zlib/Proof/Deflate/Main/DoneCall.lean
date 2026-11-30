import Zlib.Proof.Deflate.Main.DoneSplit

/-!
# `deflate()` — `_tr_align(s)` / `_tr_stored_block(s, (char *)0, 0L, 0)` in the `block_done` branch
(`Zlib.Proof.DeflateMainDoneCall`)

The two call statements given their frozen preconditions (`TrAlignPre`, `TrStoredBlockPre`); the continuation
gets the frozen posts.  The call pattern is `dsBodyBVC_of` (`DeflateStoredBodyB1`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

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


theorem dm_ctr_tra {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "_tr_align" =
      some (TreesCore.trAlignSpec' h userExt).spec.toCallContract := by
  dm_ctr e7

theorem dm_ctr_tsb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "_tr_stored_block" =
      some (TreesCore.trStoredBlockSpec' h userExt).spec.toCallContract := by
  dm_ctr e6

theorem dm_tra_coerce (m : Mem) (st : BlockId) :
    Sem.coerceCallArgs m (Zlib.Trees.treesTU_fn__tr_align.params.map (·.ty))
      Zlib.Trees.treesTU_fn__tr_align.variadic
      ([] ++ [(Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr.decay)]) =
      some [.ptr st 0] := by
  simp only [List.nil_append]
  refine coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_) (coerceCallArgs_nil m)
  unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩

theorem dm_tsb_coerce (m : Mem) (st : BlockId) :
    Sem.coerceCallArgs m (Zlib.Trees.treesTU_fn__tr_stored_block.params.map (·.ty))
      Zlib.Trees.treesTU_fn__tr_stored_block.variadic
      ([] ++ [(Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr.decay)] ++
        [(Val.null, (CTy.int IntKind.i8).ptr)] ++
        [(Sem.ofIntCast .i64 0, .int .i64)] ++ [(Sem.ofIntCast .i32 0, .int .i32)]) =
      some [.ptr st 0, .null, .int .u64 (BitVec.ofInt IntKind.u64.bits 0), Sem.ofIntCast .i32 0] := by
  simp only [List.nil_append, List.cons_append]
  refine coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
    (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_)
      (coerceCallArgs_cons_nonvariadic ?_
        (coerceCallArgs_cons_nonvariadic (ValScalarTyped.castVal_self m ?_) (coerceCallArgs_nil m))))
  · unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩
  · unfold ValScalarTyped; exact Or.inl rfl
  · rfl
  · unfold ValScalarTyped; exact ⟨_, rfl⟩

/-- `_tr_align(s);` -/
theorem dm_tr_align_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {K : ContPost} {sb : BlockId} {soff : Int64} {flush lfv : BitVec IntKind.i32.bits} {bsv : Val} {st : BlockId}
    {m2 : Mem} {os1 : OSState}
    (hpre : TrAlignPre prog gEnv m0 os0 m2 os1 [.ptr st 0])
    (hk : ∀ m' os', FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os1 [.ptr st 0] .void m' os' →
      K.normal { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m', os := os' }) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m2, os := os1 }
      (.expr ((CExpr.var "_tr_align").call [CExpr.var "s"])) := by
  let f := TreesCore.trAlignSpec' h userExt
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos__tr_align ?_
  dsimp only [CTy.unqual]; rw [dm_ctr_tra h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨f.sym_eq, f.retTy_eq.symm, by rw [f.paramTys_eq], f.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only
  rw [f.paramTys_eq, f.variadic_eq, dm_tra_coerce]
  dsimp only
  rw [f.pre_eq]
  refine ⟨hpre, fun rv m1 os2 hp => ?_⟩
  rw [f.post_eq] at hp
  have hrv : rv = .void := hp.1.1
  subst hrv
  exact hk m1 os2 hp

/-- `_tr_stored_block(s, (char *)0, 0L, 0);` -/
theorem dm_tr_stored_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {K : ContPost} {sb : BlockId} {soff : Int64} {flush lfv : BitVec IntKind.i32.bits} {bsv : Val} {st : BlockId}
    {m2 : Mem} {os1 : OSState}
    (hpre : TrStoredBlockPre prog gEnv m0 os0 m2 os1
      [.ptr st 0, .null, .int .u64 (BitVec.ofInt IntKind.u64.bits 0), Sem.ofIntCast .i32 0])
    (hk : ∀ m' os', FrozenTrStoredBlockPost prog gEnv m0 os0 m2 os1
      [.ptr st 0, .null, .int .u64 (BitVec.ofInt IntKind.u64.bits 0), Sem.ofIntCast .i32 0] .void m' os' →
      K.normal { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m', os := os' }) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m2, os := os1 }
      (.expr ((CExpr.var "_tr_stored_block").call
        [CExpr.var "s", CExpr.cast (CTy.int IntKind.i8).ptr (CExpr.lit 0), CExpr.lit 0 IntKind.i64 LitSuffix.L,
         CExpr.lit 0])) := by
  let f := TreesCore.trStoredBlockSpec' h userExt
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos__tr_stored_block ?_
  dsimp only [CTy.unqual]; rw [dm_ctr_tsb h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨f.sym_eq, f.retTy_eq.symm, by rw [f.paramTys_eq], f.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk, vcExprR_lit_mk]
  refine vcCast_of_pure (rv := .null) rfl ?_
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only
  rw [f.paramTys_eq, f.variadic_eq, dm_tsb_coerce]
  dsimp only
  rw [f.pre_eq]
  refine ⟨hpre, fun rv m1 os2 hp => ?_⟩
  rw [f.post_eq] at hp
  have hrv : rv = .void := hp.1.1
  subst hrv
  exact hk m1 os2 hp


/-- The `_tr_stored_block` arguments. -/
abbrev dmTsbArgs (st : BlockId) : List Val :=
  [.ptr st 0, .null, .int .u64 (BitVec.ofInt IntKind.u64.bits 0), Sem.ofIntCast .i32 0]

/-- Named hypothesis: the `block_done` branch with the two calls, `CLEAR_HASH` and the `lookahead` reset
proved; left: the callee preconditions, the out-relation `Out` after the first `if`, and the tail. -/
def DMDBDoneParts2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    ∃ Out : Mem → OSState → Prop,
      (flush.toInt = 1 → TrAlignPre prog gEnv m0 os0 m2 os1 [.ptr st 0] ∧
        ∀ m' os', FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os1 [.ptr st 0] .void m' os' → Out m' os') ∧
      (flush.toInt ≠ 1 → flush.toInt ≠ 5 → TrStoredBlockPre prog gEnv m0 os0 m2 os1 (dmTsbArgs st)) ∧
      (∀ m' os', FrozenTrStoredBlockPost prog gEnv m0 os0 m2 os1 (dmTsbArgs st) .void m' os' →
        flush.toInt ≠ 1 → flush.toInt ≠ 5 →
        (flush.toInt = 3 → ∃ la, DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
          readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
        (flush.toInt ≠ 3 → Out m' os') ∧
        (∀ m4, flush.toInt = 3 → DMCHOut prog.tags m' m4 os' dw → Out m4 os')) ∧
      (flush.toInt = 5 → Out m2 os1) ∧
      (∀ m' os', Out m' os' →
        vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
          { normal := fun s' => (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).normal (s'.exitBlock 5 0)
            onBreak := fun s' => (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onBreak (s'.exitBlock 5 0)
            onContinue := fun s' =>
              (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onContinue (s'.exitBlock 5 0)
            onReturn := (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn
            onGoto := fun lbl s' =>
              (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onGoto lbl (s'.exitBlock 5 0) }
          { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m', os := os' }
          (dmDoneL.drop 1))

theorem dmDBDoneParts_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hp : DMDBDoneParts2 h userExt B) : DMDBDoneParts h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  obtain ⟨Out, pTA, pTSpre, pTS, p5, pTail⟩ := hp m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  refine ⟨Out, fun m' os' => FrozenTrStoredBlockPost prog gEnv m0 os0 m2 os1 (dmTsbArgs st) .void m' os' ∧
      flush.toInt ≠ 1 ∧ flush.toInt ≠ 5,
    fun hf K hk => dm_tr_align_vc h userExt B (pTA hf).1 (fun m' os' hpo => hk m' os' ((pTA hf).2 m' os' hpo)),
    fun hf1 hf5 K hk => dm_tr_stored_vc h userExt B (pTSpre hf1 hf5) (fun m' os' hpo => hk m' os' ⟨hpo, hf1, hf5⟩),
    fun m' os' ⟨hpo, hf1, hf5⟩ hf3 => (pTS m' os' hpo hf1 hf5).1 hf3,
    fun m' os' ⟨hpo, hf1, hf5⟩ hf3 => (pTS m' os' hpo hf1 hf5).2.1 hf3,
    fun m' os' m4 ⟨hpo, hf1, hf5⟩ hf3 => (pTS m' os' hpo hf1 hf5).2.2 m4 hf3,
    p5, pTail⟩

end Zlib.Proof
