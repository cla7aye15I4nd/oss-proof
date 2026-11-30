import Zlib.Proof.Deflate.Api.Params.Params2
import Zlib.Proof.Deflate.Main.Entry

/-!
# `deflateParams` segment 2a (`Zlib.Proof.DeflateApiParams3`): declarations and `deflateStateCheck`

* `dap_post_ofC`: a `deflate` post (`FrozenDeflatePostC`, args `[strm, flush]`) projects to
  `FrozenDeflateParamsPost` (args `[strm, level, strategy]`); `dap_post_noop` (no memory change).
* `dapVC_of_tail1`: `DapVC` from the named continuation `DapTail1` (statements S2 onward).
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

/-- A `deflate` post projects to the `deflateParams` post (same frame clauses). -/
theorem dap_post_ofC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {sp : Val} {fl lv st r : BitVec 32}
    (hpo : FrozenDeflatePostC prog gEnv m0 os0 m os [sp, .int .i32 fl] (.int .i32 r) m' os') :
    FrozenDeflateParamsPost prog gEnv m0 os0 m os [sp, .int .i32 lv, .int .i32 st] (.int .i32 r) m' os' := by
  rcases hpo with ⟨⟨hos, hlib, strm, flush, r', hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩
  injection hargs with e1 _; subst e1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  refine ⟨⟨hos, hlib, sp, lv, st, r', rfl, hret, ?_⟩, sp, mr, mb, rfl, heff, hnull, hfoot⟩
  rcases hor with h0 | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, e, hinv, hinv',
    hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22,
    _, _, _, _, _, hpor, hfp, hspp, hnhl, hslk⟩
  · exact Or.inl h0
  · refine Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', e, hinv, hinv', hacc, hgz'.trans hgz.symm,
      fun w0 hw0 hne => ?_, hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22,
      hpor, hfp, hspp, hnhl, hslk⟩
    rw [hwrap] at hw0; injection hw0 with e0; subst e0; exact hwr' hne

/-- The `deflateParams` post for an early return without memory change. -/
theorem dap_post_noop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {sp : Val} {lv st r : BitVec 32}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [sp, .int .i32 lv, .int .i32 st]) (hr : r.toInt = -2)
    (hmu : MemBlocksUnchanged m m') (hlib' : LibGlobalsOk prog gEnv m0 os0 m' os) :
    DapPostE prog gEnv m0 os0 m os [sp, .int .i32 lv, .int .i32 st] (.int .i32 r) m' os :=
  ⟨dap_post_ofC (fl := lv) (frozenDeflatePost_noop' ((dap_pre_iff (fl := lv)).1 hpre) hr hmu hlib').toC,
   fun he => he.congr (hmu.2 _)⟩

theorem dap_ctr_chk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) :
    (dapSpecs h userExt fd).toContracts "deflateStateCheck" =
      some (deflateStateCheckSpec h userExt).spec.toCallContract := by
  have hs : (slideHashSpec h userExt).spec.sym = "slide_hash" := (slideHashSpec h userExt).sym_eq
  have hd : fd.spec.sym = "deflate" := fd.sym_eq
  dsimp only [dapSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflateStateCheck" ≠ "memset"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hs]; decide), Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hd]; decide)]
  have := DeflateApi.chkSpecs_ctr h userExt
  rw [SpecEnv.toContracts_apply] at this
  exact this

/-- Annotated statement list of the `deflateParams` body. -/
def dapStmts : List AnnStmt :=
  match dapAnn with
  | .block l => l
  | _ => []

/-- Function-level continuation of `deflateParams` (as produced by `vcFn_nonVoid`). -/
def dapKF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => DapPostE prog gEnv m0 os0 m os args .undef s'.exitFn s'.os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' => DapPostE prog gEnv m0 os0 m os args rv m' os' }

/-- Block-level continuation (exit of the outer body block with 3 parameter registers). -/
def dapKB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) : ContPost :=
  { normal := fun s' => (dapKF prog gEnv m0 os0 m os args).normal (s'.exitBlock 3 0)
    onBreak := fun s' => (dapKF prog gEnv m0 os0 m os args).onBreak (s'.exitBlock 3 0)
    onContinue := fun s' => (dapKF prog gEnv m0 os0 m os args).onContinue (s'.exitBlock 3 0)
    onReturn := (dapKF prog gEnv m0 os0 m os args).onReturn
    onGoto := fun lbl s' => (dapKF prog gEnv m0 os0 m os args).onGoto lbl (s'.exitBlock 3 0) }

def dapFuncTy : CTy :=
  CTy.typedef "compress_func" ((CTy.typedef "block_state" (CTy.int IntKind.u32)).fnPtr
    [(CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr, CTy.int IntKind.i32])

/-- Registers after the two declarations. -/
def dapRegs1 (sb : BlockId) (soff : Int64) (lv st : BitVec IntKind.i32.bits) : RegEnv :=
  [("func", Val.undef, dapFuncTy),
   ("s", Val.undef, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("strategy", Val.int IntKind.i32 st, CTy.int IntKind.i32),
   ("level", Val.int IntKind.i32 lv, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 2b–5): the body after `deflateStateCheck` returned 0. -/
def DapTail1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st : BitVec IntKind.i32.bits),
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      (dapKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
      { regs := dapRegs1 sb soff lv st, stack := [], mem := mc, os := os } (dapStmts.drop 3)

theorem dapVC_of_tail1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (ht : DapTail1 h userExt fd) : DapVC h userExt fd := by
  let fchk := deflateStateCheckSpec h userExt
  unfold DapVC
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, strmPtr, lv, st, rfl, hst⟩ := hpre
  rw [vcStmt_eq_vcStmtGen]
  rw [show dapAnn = .block (dapStmts.take 3 ++ dapStmts.drop 3) from by
    rw [List.take_append_drop]; rfl]
  dsimp only [fnEntryState, fnEntryPost, deflateTU_fn_deflateParams,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateParams, List.nil_append, h.globalEnv_eq]
  rw [vcStmtGen_block_cons_mk' (by rw [List.take_append_drop]; intro hc; cases hc)]
  refine vcStmtListGen_append (J := fun s' => ∃ sb soff mc, strmPtr = .ptr sb soff ∧
      MemBlocksUnchanged m mc ∧ LibGlobalsOk prog gEnv m0 os0 mc os ∧
      s' = { regs := dapRegs1 sb soff lv st, stack := [], mem := mc, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨sb, soff, mc, rfl, hmu, hlibc, rfl⟩
    exact ht m mc os sb soff lv st hpre0 hmu hlibc
  dsimp only [dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
  rw [vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  have hs8 : sizeofTy prog.tags dapFuncTy = 8 := by
    rw [← sizeofTy_unqual]; simp [dapFuncTy, CTy.unqual]
  have ha8 : alignofTy prog.tags dapFuncTy = 8 := by
    rw [← alignofTy_unqual]; simp [dapFuncTy, CTy.unqual]
  simp only [dapFuncTy] at hs8 ha8
  simp only [hs8, ha8, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [dap_ctr_chk h userExt fd]; dsimp only [CallSpec.toCallContract]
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
    vc_steps
    exact ⟨⟨by decide, by decide⟩, dap_post_noop hpre0 (by decide) hmu hlib'⟩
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
    simp only [vcBranch, vcTruthy, dm_zero, dm_zero', not_false_eq_true, false_implies, true_implies, true_and]
    exact ⟨sb, soff, m_chk, rfl, hmu, hlib', rfl⟩

end Zlib.Proof.DeflateApiParams
