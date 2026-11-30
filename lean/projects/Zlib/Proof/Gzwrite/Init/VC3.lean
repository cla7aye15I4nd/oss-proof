import Zlib.Proof.Gzwrite.Init.VC2

/-! # `gz_init`, segment 3: `if (state->in == NULL) { gz_error(...); return -1; }`
(`Zlib.Proof.GzwriteInitVC3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The failure branch `{ gz_error(state, Z_MEM_ERROR, "out of memory"); return -1; }`. -/
def gzInitInFail : AnnStmt :=
  match gzInitBodyList.drop 3 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzInit_in_test {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {mm : Mem} {osm : OSState} {vals : FieldVals} {vi : Val}
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals)
    (hvin : vals "in" = some vi) (hvi : vi = .null ∨ ∃ b, vi = .ptr b 0)
    (HT : vi = .null → ∀ kk : ContPost, kk.onReturn = K.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzInitRegs gz, stack := [], mem := mm, os := osm } gzInitInFail)
    (HJ : vi ≠ .null →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzInitRegs gz, stack := [], mem := mm, os := osm } (gzInitBodyList.drop 4)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzInitRegs gz, stack := [], mem := mm, os := osm } (gzInitBodyList.drop 3) := by
  have hbi : vcPtrEqBool? vi (.int .i32 0) = some (decide (vi = .null)) := by
    rcases hvi with rfl | ⟨b, rfl⟩ <;> rfl
  dsimp only [gzInitInFail, gzInitBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    gzwriteTU_fn_gz_init] at HT HJ ⊢
  simp only [List.drop] at HT HJ ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) (fun _ hp => by cases hp) hvin ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_ptr_eq_null rfl hbi ?_
  by_cases hn : vi = .null
  · simp only [hn, decide_true, ↓reduceIte]
    exact vcBranch_int_ne_zero (by decide) (HT hn _ rfl)
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_int_eq_zero rfl (HJ hn)

end Zlib.Proof
