import Zlib.Proof.GzwriteApiMode
import Zlib.Proof.GzwriteApiBase

/-! # `gzclose_w` body, segment 1 (`Zlib.Proof.GzwriteApiCloseW`)

`gzwa_closeW_vc`: the `vcFn` of `gzclose_w` against the frozen `GzCloseWPre` / `FrozenGzCloseWPost`, proved for
`ret = Z_OK`, `file == NULL` and `state->mode != GZ_WRITE` (both `return Z_STREAM_ERROR` without effect:
`view.closeGz file m = view` because the handle block is still allocated), from the named continuation
`GzwaCloseWTailHyp` (`gz_zero` under `skip`, `gz_comp(state, Z_FINISH)`, the frees, `deflateEnd`, `close`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- An effect-free return of `gzclose_w` meets its frozen post when the handle block (if any) is live. -/
theorem gzwa_closeW_noop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {file : Val} {r : BitVec 32}
    (hlive : ∀ b, PtrBlock file = some b → (m.blocks b).isSome = true) :
    FrozenGzCloseWPost prog gEnv m0 os0 m os [file] (.int .i32 r) m os := by
  refine ⟨fun v owned file' hargs hInv _ => ?_, fun v owned file' hargs hInv _ => ?_⟩
  · simp only [List.cons.injEq, and_true] at hargs; subst hargs
    have hc : v.closeGz file m = v := by
      unfold ClientView.closeGz
      split
      · rename_i b hb
        have hs := hlive b hb
        cases hmb : m.blocks b with
        | none => rw [hmb] at hs; cases hs
        | some _ => simp
      · rfl
    refine ⟨owned, v, ?_, hInv, fun b hb => Or.inl hb, OSLocalEffect.to_osStepPreserved (OSLocalEffect.refl m os),
      ⟨fun _ _ _ => rfl, fun b blk h1 h2 _ => by rw [h1] at h2; cases h2⟩, fun b blk hb _ => Or.inl (by simp [hb]),
      hInv.empty_owned, StackPostPreserved.refl m _, rfl⟩
    simp only [gzclose_w_contract]; exact hc.symm
  · exact ⟨[], fun _ => False, fun _ => False, fun _ => False, OSLocalEffect.refl m os, rfl,
      fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) (fun h => h.elim False.elim False.elim),
      fun _ h => h⟩

def gzwaCloseWTail : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzclose_w.body with
  | .block ss => ss.drop 5
  | _ => []

abbrev gzwaCloseWRegs (gz : BlockId) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("ret", .int .i32 (BitVec.ofInt 32 0), .int .i32),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzclose_w` after the mode test, for a write-mode handle of `ZlibInv`. -/
def GzwaCloseWTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness) (k : ContPost),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzclose_w (FrozenGzCloseWPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaCloseWRegs gw.gzBid, stack := [], mem := m, os := os } gzwaCloseWTail

theorem gzwa_closeW_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzwaCloseWTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzclose_w (annotateCStmt {} gzwriteTU_fn_gzclose_w.body)
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ ⟨v, owned, file, rfl, hInv, hrdy⟩
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzclose_w" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzclose_w, List.nil_append]
  dsimp only [gzwriteTU_fn_gzclose_w, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩ <;> exact Val.noConfusion
  gz_only_decls
  refine ⟨vst_int _, vcBindVal_i32 fun bv hbv => ?_⟩
  subst hbv
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  try simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hfn_ne, ?_⟩
  rw [vcExprR_lit_mk]
  rcases hrdy with rfl | ⟨⟨gb, rfl⟩, gb', hpb, hhas⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact gzwa_closeW_noop (fun b hb => by simp [PtrBlock] at hb)
  · injection hpb with hgb; subst hgb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hbid, hgz_inv, _, _⟩ := hInv.lookup_gz hhas
    subst hbid
    refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    have hinv0 := hgz_inv
    rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, _, _,
      f1, _, _, _, _, _, _, _, _, _, _, _, _, b1, _⟩
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        (FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))) :=
      (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2
    have hlive : ∀ b, PtrBlock (.ptr gw.gzBid 0) = some b → (m.blocks b).isSome = true := fun b hb => by
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb; rw [hgz_blk.choose_spec.1]; rfl
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    gz_read h, hsat, "mode"
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_ne ?_
    rcases b1 with rfl | rfl
    · refine vcBranch_int_ne_zero (by decide) ?_
      unfold vcStmtGen
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact gzwa_closeW_noop hlive
    · refine vcBranch_int_eq_zero rfl ?_
      exact HT m os v owned gw _ hInv hhas hinv0 f1 rfl

end Zlib.Proof.GzwriteApi
