import Zlib.Proof.Gzread.Look.VC.VC4

/-! # `gz_look`, allocation segment: `if (state->in == NULL || state->out == NULL) {...}`
(`Zlib.Proof.GzreadLookVC10`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The failure branch: `free(state->out); free(state->in); gz_error(state, Z_MEM_ERROR, "out of memory"); return -1;`. -/
def gzLookAllocFail : AnnStmt :=
  match gzLookAllocList.drop 2 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzLook_alloc_test {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {J1 : SymState → Prop} {gz : BlockId} {mm : Mem}
    {osm : OSState} {vals : FieldVals} {vi vo : Val}
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals)
    (hvin : vals "in" = some vi) (hvout : vals "out" = some vo)
    (hvi : vi = .null ∨ ∃ b, vi = .ptr b 0) (hvo : vo = .null ∨ ∃ b, vo = .ptr b 0)
    (HT : (vi = .null ∨ vo = .null) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } gzLookAllocFail)
    (HJ : vi ≠ .null → vo ≠ .null →
      J1 { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLookBlkK K with normal := J1 }
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := mm, os := osm } (gzLookAllocList.drop 2) := by
  have hbi : vcPtrEqBool? vi (.int .i32 0) = some (decide (vi = .null)) := by
    rcases hvi with rfl | ⟨b, rfl⟩ <;> rfl
  have hbo : vcPtrEqBool? vo (.int .i32 0) = some (decide (vo = .null)) := by
    rcases hvo with rfl | ⟨b, rfl⟩ <;> rfl
  dsimp only [gzLookAllocFail, gzLookAllocList, gzLookInitBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at HT ⊢
  simp only [List.drop, List.take] at HT ⊢
  rw [vcStmtListGen_singleton_mk]
  refine vcStmt_if_logOr_pure (P := decide (vi = .null)) (Q := decide (vo = .null)) ?_ ?_ ?_ ?_
  · unfold vcExprR
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (by decide) (fun _ hp => by cases hp) hvin ?_
    rw [vcExprR_lit_mk]
    exact vcBinary_ptr_eq_null rfl hbi ⟨rfl, rfl⟩
  · intro _
    unfold vcExprR
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (by decide) (fun _ hp => by cases hp) hvout ?_
    rw [vcExprR_lit_mk]
    exact vcBinary_ptr_eq_null rfl hbo ⟨rfl, rfl⟩
  · intro hPQ
    refine HT ?_
    rcases hPQ with h1 | h1
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr (of_decide_eq_true h1)
  · intro hP hQ
    exact HJ (of_decide_eq_false hP) (of_decide_eq_false hQ)

end Zlib.Proof
