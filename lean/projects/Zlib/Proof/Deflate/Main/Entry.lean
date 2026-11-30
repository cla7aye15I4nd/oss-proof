import Zlib.Proof.Deflate.Main.Noop
import Zlib.Proof.Deflate.Main.XLem
import Zlib.Proof.Deflate.Main.Ctr

/-!
# `deflate()` segment 1 (`Zlib.Proof.DeflateMainEntry`): declarations and the first entry check
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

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

theorem vcStmtGen_block_cons_mk' {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {l : List AnnStmt} (hne : l ≠ []) :
    vcStmtGen strict prog cfg contracts baseEnv retTy k
        { regs := r, stack := stk, mem := m, os := os } (.block l) =
      vcStmtListGen strict prog cfg contracts baseEnv retTy
        { normal := fun s' => k.normal (s'.exitBlock r.length stk.length)
          onBreak := fun s' => k.onBreak (s'.exitBlock r.length stk.length)
          onContinue := fun s' => k.onContinue (s'.exitBlock r.length stk.length)
          onReturn := k.onReturn
          onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock r.length stk.length) }
        { regs := r, stack := stk, mem := m, os := os } l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons hd tl => exact vcStmtGen_block_cons_mk

theorem dm_one : ((1 : BitVec 32) ≠ 0) = True := by decide
theorem dm_zero : ((0 : BitVec 32) ≠ 0) = False := by decide
theorem dm_one' : ((1 : BitVec IntKind.i32.bits) ≠ 0) = True := by decide
theorem dm_zero' : ((0 : BitVec IntKind.i32.bits) ≠ 0) = False := by decide

/-- Annotated statement list of the `deflate` body. -/
def dmStmts : List AnnStmt :=
  match deflateMainAnn with
  | .block l => l
  | _ => []

/-- Function-level continuation of `deflate` (as produced by `vcFn_nonVoid`). -/
def dmKF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => DeflatePostWFT prog gEnv m0 os0 m os args .undef s'.exitFn s'.os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' => DeflatePostWFT prog gEnv m0 os0 m os args rv m' os' }

/-- Block-level continuation (exit of the outer body block with 2 parameter registers). -/
def dmKB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => (dmKF prog gEnv m0 os0 m os args).normal (s'.exitBlock 2 0)
    onBreak := fun s' => (dmKF prog gEnv m0 os0 m os args).onBreak (s'.exitBlock 2 0)
    onContinue := fun s' => (dmKF prog gEnv m0 os0 m os args).onContinue (s'.exitBlock 2 0)
    onReturn := (dmKF prog gEnv m0 os0 m os args).onReturn
    onGoto := fun lbl s' => (dmKF prog gEnv m0 os0 m os args).onGoto lbl (s'.exitBlock 2 0) }

/-- `dmKF`/`dmKB` against the corrected post (used after the entry checks). -/
def dmKFC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => DeflatePostWFC prog gEnv m0 os0 m os args .undef s'.exitFn s'.os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' => DeflatePostWFC prog gEnv m0 os0 m os args rv m' os' }

/-- Block-level continuation (exit of the outer body block with 2 parameter registers). -/
def dmKBC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => (dmKFC prog gEnv m0 os0 m os args).normal (s'.exitBlock 2 0)
    onBreak := fun s' => (dmKFC prog gEnv m0 os0 m os args).onBreak (s'.exitBlock 2 0)
    onContinue := fun s' => (dmKFC prog gEnv m0 os0 m os args).onContinue (s'.exitBlock 2 0)
    onReturn := (dmKFC prog gEnv m0 os0 m os args).onReturn
    onGoto := fun lbl s' => (dmKFC prog gEnv m0 os0 m os args).onGoto lbl (s'.exitBlock 2 0) }

/-- `dmKFC`/`dmKBC` after the `last_flush` write (entry value `lf` as a parameter). -/
def dmKFCL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) (lf : Int) : ContPost :=
  { normal := fun s' => DeflatePostWFCL prog gEnv m0 os0 lf m os args .undef s'.exitFn s'.os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' => DeflatePostWFCL prog gEnv m0 os0 lf m os args rv m' os' }

/-- Block-level continuation (exit of the outer body block with 2 parameter registers). -/
def dmKBCL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) (lf : Int) : ContPost :=
  { normal := fun s' => (dmKFCL prog gEnv m0 os0 m os args lf).normal (s'.exitBlock 2 0)
    onBreak := fun s' => (dmKFCL prog gEnv m0 os0 m os args lf).onBreak (s'.exitBlock 2 0)
    onContinue := fun s' => (dmKFCL prog gEnv m0 os0 m os args lf).onContinue (s'.exitBlock 2 0)
    onReturn := (dmKFCL prog gEnv m0 os0 m os args lf).onReturn
    onGoto := fun lbl s' => (dmKFCL prog gEnv m0 os0 m os args lf).onGoto lbl (s'.exitBlock 2 0) }

/-- Registers after the two declarations. -/
def dmRegs1 (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) : RegEnv :=
  [("s", Val.undef, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("old_flush", Val.undef, CTy.int IntKind.i32),
   ("flush", Val.int IntKind.i32 flush, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 1b–5): the body after the first entry check. -/
def DM1Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs1 sb soff flush, stack := [], mem := mc, os := os } (dmStmts.drop 3)

theorem deflateMainVC_of_tail1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM1Tail h userExt B) : DeflateMainVCW h userExt B := by
  let fchk := deflateStateCheckSpec h userExt
  unfold DeflateMainVCW
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hpre, hx⟩
  have hpre0 := hpre
  obtain ⟨hlib, strmPtr, flush, rfl, hst⟩ := hpre
  rw [vcStmt_eq_vcStmtGen]
  rw [show deflateMainAnn = .block (dmStmts.take 3 ++ dmStmts.drop 3) from by
    rw [List.take_append_drop]; rfl]
  dsimp only [fnEntryState, fnEntryPost, deflateTU_fn_deflate,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflate, List.nil_append, h.globalEnv_eq]
  rw [vcStmtGen_block_cons_mk' (by rw [List.take_append_drop]; intro hc; cases hc)]
  refine vcStmtListGen_append (J := fun s' => ∃ sb soff mc, strmPtr = .ptr sb soff ∧ 0 ≤ flush.toInt ∧
      flush.toInt ≤ 5 ∧ MemBlocksUnchanged m mc ∧ LibGlobalsOk prog gEnv m0 os0 mc os ∧
      s' = { regs := dmRegs1 sb soff flush, stack := [], mem := mc, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨sb, soff, mc, rfl, f1, f2, hmu, hlibc, rfl⟩
    exact ht m mc os sb soff flush hpre0 hx f1 f2 hmu hlibc
  dsimp only [dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
  rw [vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [dm_ctr_chk h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst with rfl | ⟨sb, soff, dw, nextIn, nextOut, availIn, availOut, owned, hd, rfl, htc, hdw, _⟩
  · refine ⟨Val.noConfusion, ?_⟩
    have hco : coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    simp only [vcBranch, vcTruthy, dm_one, dm_one', not_true_eq_false, false_implies, true_implies, and_true]
    exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_noop' hpre0 (by decide) hmu hlib').toC, dmX_null⟩, dmXET_r2 (by decide), fun h => h.congr (hmu.2 _)⟩
  · refine ⟨Val.noConfusion, ?_⟩
    have hco : coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    have e5 : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := by decide
    have e0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
    by_cases hf1 : 5 < flush.toInt
    · simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e5, e0, gt_iff_lt, decide_true, decide_false,
        ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true,
        true_and, hf1]
      vc_steps
      exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_noop' hpre0 (by decide) hmu hlib').toC, dmX_noOut rfl rfl (by decide) (readNatField?_congr_block _ (hmu.2 _)) (fun _ h => absurd (by decide) h) (fun h => absurd (by decide) h)⟩, dmXET_r2 (by decide), fun h => h.congr (hmu.2 _)⟩
    by_cases hf2 : flush.toInt < 0
    · simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e5, e0, gt_iff_lt, decide_true, decide_false,
        ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true,
        true_and, hf1, hf2]
      vc_steps
      exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_noop' hpre0 (by decide) hmu hlib').toC, dmX_noOut rfl rfl (by decide) (readNatField?_congr_block _ (hmu.2 _)) (fun _ h => absurd (by decide) h) (fun h => absurd (by decide) h)⟩, dmXET_r2 (by decide), fun h => h.congr (hmu.2 _)⟩
    simp only [vcBranch, vcTruthy, dm_one, dm_one', dm_zero, dm_zero', e5, e0, gt_iff_lt, decide_true, decide_false,
        ↓reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true,
        true_and, hf1, hf2]
    exact ⟨sb, soff, m_chk, rfl, by omega, by omega, hmu, hlib', rfl⟩

end Zlib.Proof
