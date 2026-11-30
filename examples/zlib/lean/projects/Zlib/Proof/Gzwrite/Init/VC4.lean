import Zlib.Proof.Gzwrite.Init.VC3

/-! # `gz_init`, segment 4: `if (!state->direct) { … out / deflateInit2 … }` (`Zlib.Proof.GzwriteInitVC4`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The compressed-mode block (`out` allocation, allocator fields, `deflateInit2`). -/
def gzInitDirBlock : AnnStmt :=
  match gzInitBodyList.drop 4 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzInit_dir_test {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {mm : Mem} {osm : OSState} {vals : FieldVals}
    {d : BitVec IntKind.i32.bits}
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals) (hvd : vals "direct" = some (.int .i32 d))
    (HT : d = 0 → ∀ kk : ContPost,
      kk.normal = (fun s1 => vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K s1
        (gzInitBodyList.drop 5)) →
      kk.onReturn = K.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzInitRegs gz, stack := [], mem := mm, os := osm } gzInitDirBlock)
    (HF : d ≠ 0 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzInitRegs gz, stack := [], mem := mm, os := osm } (gzInitBodyList.drop 5)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzInitRegs gz, stack := [], mem := mm, os := osm } (gzInitBodyList.drop 4) := by
  dsimp only [gzInitDirBlock, gzInitBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    gzwriteTU_fn_gz_init] at HT HF ⊢
  simp only [List.drop] at HT HF ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_unary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (by decide) (fun _ hp => by cases hp) hvd ?_
  erw [vcUnary_int_mk]
  dsimp only [vcUnBody]
  refine ⟨trivial, ?_⟩
  by_cases hd : d = 0
  · subst hd
    exact vcBranch_int_ne_zero (by decide) (HT rfl _ rfl rfl)
  · refine vcBranch_int_eq_zero ?_ (HF hd)
    have : (d == 0) = false := beq_false_of_ne hd
    simp only [this, Bool.false_eq_true, ↓reduceIte]

end Zlib.Proof
