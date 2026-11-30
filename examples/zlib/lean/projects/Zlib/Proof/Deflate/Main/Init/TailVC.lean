import Zlib.Proof.Deflate.Main.Init.Adler
import Zlib.Proof.Deflate.Main.StatusInv

/-!
# `deflate()` — INIT_STATE tail statements (`Zlib.Proof.DeflateMainInitTailVC`)

`s->status = BUSY_STATE;`, `flush_pending(strm);`, `if (s->pending != 0) { s->last_flush = -1; return Z_OK; }`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The INIT_STATE registers after the header computation. -/
abbrev dmRegsI (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int)
    (hv lfv : BitVec IntKind.u32.bits) : RegEnv :=
  ("level_flags", Val.int IntKind.u32 lfv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
  ("header", Val.int IntKind.u32 hv, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
  dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf)

def dmIStatusStmts : List AnnStmt := (dmInitStmts.drop 9).take 1
def dmIFfpStmts : List AnnStmt := (dmInitStmts.drop 10).take 1
def dmIPendStmts : List AnnStmt := dmInitStmts.drop 11

theorem dm_init_status {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m8 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    (hv lfv : BitVec IntKind.u32.bits)
    (hsa : StructAt prog.tags m8 st 0 internalStateSchema true FieldVals.empty)
    (hK : ∀ m9, MemMutRange m8 m9 st 8 12 →
      readIntField? prog.tags m9 (.ptr st 0) "internal_state" "status" = some 113 →
      K.normal { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m9, os := os }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m8, os := os } dmIStatusStmts := by
  dsimp only [dmIStatusStmts]
  rw [show (dmInitStmts.drop 9).take 1 = [match dmInitStmts.drop 9 with | s :: _ => s | [] => .block []] by rfl]
  rw [vcStmtListGen_singleton_mk]
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3, dmRegsI]
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  vc_steps
  refine StructAt.vc_write_match_at (fd := ⟨"status", 8, .int .i32, 4, 4⟩) (fld := "status") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .i32 113)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m9 _ hs9 hmut9 => ?_⟩
  have hm9 : MemMutRange m8 m9 st 8 12 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut9
  have hrd9 := structAt_readField?_eq hs9 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hst9 : readIntField? prog.tags m9 (.ptr st 0) "internal_state" "status" = some 113 := by
    unfold readIntField?; rw [hrd9]; decide
  vc_steps
  first
    | exact hK m9 hm9 hst9
    | (simp only [SymState.exitBlock, freeStack_nil, dmRegs3]; exact hK m9 hm9 hst9)

theorem dm_init_ffp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m9 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    (hv lfv : BitVec IntKind.u32.bits)
    (hpre : FlushPendingPre prog gEnv m0 os0 m9 os [.ptr sb soff])
    (hK : ∀ m10, FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
      K.normal { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m10, os := os }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m9, os := os } dmIFfpStmts := by
  let fp := flushPendingSpec h userExt
  dsimp only [dmIFfpStmts]
  rw [show (dmInitStmts.drop 10).take 1 = [match dmInitStmts.drop 10 with | s :: _ => s | [] => .block []] by rfl]
  rw [vcStmtListGen_singleton_mk]
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3, dmRegsI]
  rw [vcStmtGen_expr_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "flush_pending" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "flush_pending" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_flush_pending]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "flush_pending" with
    | none => False | some spec => _
  rw [dm_ctr_fp h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨fp.sym_eq, fp.retTy_eq.symm, by rw [fp.paramTys_eq]; rfl, fp.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : coerceCallArgs m9 fp.spec.paramTys fp.spec.variadic
      [(.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [fp.paramTys_eq, fp.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fp.pre_eq]
  refine ⟨hpre, fun rv m10 os10 hpo => ?_⟩
  rw [fp.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hos10, _⟩, _⟩ := hpo
  subst hrv; subst os10
  vc_steps
  first
    | exact hK m10 hpo0
    | (simp only [SymState.exitBlock, freeStack_nil, dmRegs3]; exact hK m10 hpo0)

theorem dm_init_pend {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m10 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    (hv lfv : BitVec IntKind.u32.bits) {p : Nat}
    (hsa : StructAt prog.tags m10 st 0 internalStateSchema true FieldVals.empty)
    (hpd : readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p)
    (hRet : p ≠ 0 → ∀ m11, MemMutRange m10 m11 st 76 80 →
      readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
      K.onReturn (.int .i32 0) m11 os)
    (hFall : p = 0 → K.normal { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m10, os := os }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsI sb soff flush st lf hv lfv, stack := [], mem := m10, os := os } dmIPendStmts := by
  have hok_d := internalStateLayoutOK_of_init h
  dsimp only [dmIPendStmts]
  dsimp only [dmInitStmts, dmInitThen, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3, dmRegsI]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  obtain ⟨hp64, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hpd
  have rP : readField? prog.tags m10 (.ptr st 0) "internal_state" "pending" =
      some (.int .u64 (BitVec.ofNat 64 p)) := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending")
    (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  rw [vcExprR_lit_mk]
  refine dm_ne0_64 hp64 ?_
  by_cases hz : p = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true, true_implies]
    first
      | exact hFall rfl
      | (vc_steps; exact hFall rfl)
      | (vc_steps; simp only [SymState.exitBlock, freeStack_nil, dmRegs3]; exact hFall rfl)
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    vc_steps
    apply sh1_vcExprDiscard_assign_arrow hsa
    focus reg_lookup_tac
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    vc_steps
    have em1 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = -1 := by decide
    rw [em1]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
      (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .int .i32 (-1))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
    refine ⟨⟨_, rfl⟩, fun m11 _ hs11 hmut11 => ?_⟩
    have hm11 : MemMutRange m10 m11 st 76 80 := by
      have h0 : (0 : Int64).toInt.toNat = 0 := by decide
      simpa only [h0, Nat.zero_add] using hmut11
    have hrd11 : readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) :=
      structAt_readField?_eq hs11 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    vc_steps
    first
      | exact hRet hz m11 hm11 hrd11
      | (simp only [SymState.exitBlock, freeStack_nil]; exact hRet hz m11 hm11 hrd11)
      | done

end Zlib.Proof
