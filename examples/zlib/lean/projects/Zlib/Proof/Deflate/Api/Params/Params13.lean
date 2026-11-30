import Zlib.Proof.Deflate.Api.Params.Params12

/-!
# `deflateParams` segment 4a (`Zlib.Proof.DeflateApiParams13`): the S7 condition `s->level != level`

`dap_s7_cond`: for any state predicate `J` after S7, the code from S7 on follows from the then-block (level
changes), `J` for the unchanged level, and the code after S7 (`dapStmts.drop 9`, i.e. S8–S9) from `J`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.GzlibCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- The then-block of S7. -/
def dapLevelThen : AnnStmt :=
  match dapStmts.drop 8 with
  | .ifStmt _ t _ :: _ => t
  | _ => .block []

theorem dap_s7_cond {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) {K : ContPost}
    {m1 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {fnm : String} {l1 : Int}
    (hlv1 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some l1)
    (J : SymState → Prop)
    (hthen : l1 ≠ lv'.toInt →
      vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
        { K with normal := J } ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ dapLevelThen)
    (hsame : l1 = lv'.toInt → J ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩)
    (ht : ∀ s', J s' →
      vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32) K s'
        (dapStmts.drop 9)) :
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32) K
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m1, os⟩ (dapStmts.drop 8) := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hlo, hhi, _⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hlv1
  have rLV := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlv1
  have hsplit : dapStmts.drop 8 = (dapStmts.drop 8).take 1 ++ dapStmts.drop 9 := by
    have e9 : dapStmts.drop 9 = (dapStmts.drop 8).drop 1 := by rw [List.drop_drop]
    rw [e9]; exact (List.take_append_drop 1 _).symm
  rw [hsplit]
  refine vcStmtListGen_append (J := J) (fun _ => rfl) (fun _ => rfl) ?_ ht
  dsimp only [dapLevelThen] at hthen
  dsimp only [dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    at hthen ⊢
  simp only [List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hthen ⊢
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "level")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rLV
  rw [vcExprR_var_mk]
  dsimp only [dapRegs3, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine dm_nei ?_
  have hI : (BitVec.ofInt IntKind.i32.bits l1).toInt = l1 := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hI]
  by_cases hE : l1 = lv'.toInt
  · simp only [hE, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    exact hsame hE
  · simp only [hE, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    exact hthen hE

end Zlib.Proof.DeflateApiParams
