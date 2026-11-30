import Zlib.Proof.Gzwrite.Api.Write
import Zlib.Proof.Gzwrite.Vacate.VC1

/-! # `gzsetparams` body, segment 1 (`Zlib.Proof.GzwriteApiSetp`)

`file == NULL` (`return Z_STREAM_ERROR`), `state = (gz_statep)file`, `strm = &(state->strm)`; continuation
`GzwaSetpTailHyp`: the mode / error / `direct` test, `gz_error(state, Z_OK, NULL)`, the `level`/`strategy` test,
`gz_zero` under `skip`, the `gz_comp(state, Z_BLOCK)` + `deflateParams` block, the two stores. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwaSetpTail : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzsetparams.body with
  | .block ss => ss.drop 5
  | _ => []

abbrev gzwaSetpRegs (gz : BlockId) (lv st : BitVec 32) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("strategy", .int .i32 st, .int .i32), ("level", .int .i32 lv, .int .i32),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzsetparams` after `strm = &(state->strm);`. -/
def GzwaSetpTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (lv st : BitVec 32) (k : ContPost),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32 m os [.ptr gw.gzBid 0, .int .i32 lv, .int .i32 st] →
    GzStateInv prog.tags gEnv m gw → HeapBlocksFreshFromLib m0 os0 gw.ownedList →
    OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) → GzwaRest prog.tags m gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzsetparams (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 lv, .int .i32 st]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m, os := os } gzwaSetpTail

theorem gzwa_setp_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzwaSetpTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzsetparams (annotateCStmt {} gzwriteTU_fn_gzsetparams.body)
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, file, hfile, hcase⟩ := hpre
  obtain ⟨lv, st, rfl⟩ : ∃ lv st : BitVec 32, args = [file, .int .i32 lv, .int .i32 st] := by
    rcases hcase with ⟨_, a, b, hx⟩ | ⟨_, _, _, _, _, _, ⟨a, b, hx⟩, _⟩ <;> exact ⟨a, b, hx⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzsetparams" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzsetparams, List.nil_append]
  dsimp only [gzwriteTU_fn_gzsetparams, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState,
    fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  gz_file_entry hfn_ne
  rcases hcase with ⟨rfl, _⟩ | ⟨gw, rfl, hgz_inv, hfresh, hstrv, _, _, hrest⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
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
        (Val.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
        some (Val.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
    rw [hpc]
    dsimp only
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    rw [vcBindVal_ptr]
    intro off' hoff'
    subst hoff'
    simp only [string_beq_eq_decide, decide_true, ↓reduceIte, RegEnv.set]
    exact HT m os gw lv st _ hpre0 hgz_inv hfresh hstrv hrest rfl

end Zlib.Proof.GzwriteApi
