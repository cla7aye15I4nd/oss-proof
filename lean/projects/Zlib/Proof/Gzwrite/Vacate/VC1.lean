import Zlib.Proof.Gzwrite.Vacate.Spec

/-! # `gz_vacate`, segment 1: declarations, `strm = &(state->strm)`, top-level assembly
(`Zlib.Proof.GzwriteVacateVC1`)

`gzVacateSpec` builds the `gz_vacate` field of `FrozenGzwriteSpecs` from `GzVacateBodyVC`, the VC of
the body after `strm = &(state->strm);` (the `if` / `gz_comp` / `memmove` part, segments 2+). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzwStateTy : CTy := .typedef "gz_statep" (.ptr gzStateAnonTy)
abbrev gzwStrmTy : CTy := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr

/-- The body block's continuation (registers of the function entry restored on exit). -/
def gzwKBlk (k : ContPost) (n : Nat) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock n 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock n 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock n 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock n 0) }

/-- The statements of the `gz_vacate` body block. -/
def gzVacateBodyList : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gz_vacate.body with
  | .block l => l
  | _ => []

/-- Registers after `strm = &(state->strm);`. -/
abbrev gzVacateRegs (gz : BlockId) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy),
   ("state", .ptr gz 0, gzwStateTy)]

/-- Remaining VC of `gz_vacate` after `strm = &(state->strm);`. -/
def GzVacateRestVC (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
    { regs := gzVacateRegs gz, stack := [], mem := m, os := os }
    (gzVacateBodyList.drop 2)

theorem gzVacate_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : GzVacateRestVC prog contracts gEnv k m os gz) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzwriteTU_fn_gz_vacate m os [.ptr gz 0]) (annotateCStmt {} gzwriteTU_fn_gz_vacate.body) := by
  dsimp only [gzwriteTU_fn_gz_vacate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by rw [← sizeofTy_unqual]; exact of_eq_true (decl_sz_ptr _ _),
    by rw [← alignofTy_unqual]; exact of_eq_true (decl_al_ptr _ _), rfl, ?_⟩
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwStrmTy
      (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
      some (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  simp only [string_beq_eq_decide, decide_true, ↓reduceIte, RegEnv.set]
  exact H

/-- The post-declaration VC of `gz_vacate`. -/
def GzVacateBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzVacateRestVC prog specs.toContracts gEnv
      (fnEntryPost gzwriteTU_fn_gz_vacate (FrozenGzVacatePost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
      m os gw.gzBid

theorem gz_vacate_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzVacateBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_vacate
      (annotateCStmt {} gzwriteTU_fn_gz_vacate.body)
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, _, rfl, _⟩ := hpre
  rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_vacate.name = [] from h.prog_fnStatics_gz_vacate, List.nil_append,
    h.base.globalEnv_eq]
  exact gzVacate_decl h (V m os gw hpre0)

/-- `gz_vacate` as the `gz_vacate` field of `FrozenGzwriteSpecs`, from its post-declaration VC under the
`gz_vacate` callee environment (`gz_comp` as a parameter, libc `memmove`). -/
noncomputable def gzVacateSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (V : GzVacateBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzVacateSpecs h userExt C)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpecOfVC h userExt (gzVacateSpecs h userExt C) {} (gz_vacate_vcFn h _ V)

end Zlib.Proof
