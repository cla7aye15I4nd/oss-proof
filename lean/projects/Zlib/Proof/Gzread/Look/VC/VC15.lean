import Zlib.Proof.Gzread.Look.VC.VC14

/-! # `gz_look`, allocation failure branch assembled up to `gz_error` (`Zlib.Proof.GzreadLookVC15`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzLookAllocFailList : List AnnStmt :=
  match gzLookAllocFail with
  | .block l => l
  | _ => []

theorem gzLook_allocFail_block {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {s0 : SymState} (hregs : s0.regs.length = 2) (hstk : s0.stack.length = 0)
    (HB : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K) s0
      gzLookAllocFailList) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 gzLookAllocFail := by
  rcases s0 with ⟨r, stk, m, os⟩
  dsimp only at hregs hstk
  dsimp only [gzLookAllocFailList, gzLookAllocFail, gzLookAllocList, gzLookInitBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HB ⊢
  simp only [List.drop, List.take] at HB ⊢
  rw [vcStmtGen_block_cons_mk, hregs, hstk]
  exact HB

theorem gzLook_allocFail_frees {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {vals : FieldVals} {vi vo : Val}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false) (hpost : c.post = FreePost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvout : vals "out" = some vo)
    (hvi : vi = .null ∨ ∃ b, vi = .ptr b 0) (hvo : vo = .null ∨ ∃ b, vo = .ptr b 0)
    (hpre : c.pre m os [vo])
    (HS1 : ∀ rv m1 os1, FreePost m os [vo] rv m1 os1 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧ vals1 "in" = some vi ∧ c.pre m1 os1 [vi])
    (HG : ∀ rv1 m1 os1 rv2 m2 os2, FreePost m os [vo] rv1 m1 os1 → FreePost m1 os1 [vi] rv2 m2 os2 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m2, os := os2 } (gzLookAllocFailList.drop 2)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookAllocFailList := by
  dsimp only [gzLookAllocFailList, gzLookAllocFail, gzLookAllocList, gzLookInitBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HG ⊢
  simp only [List.drop, List.take] at HG ⊢
  refine gzLook_free_stmt h hc hsym hret hpt hva (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl
    hsat hvout hvo hpre hpost ?_
  intro rv1 m1 os1 hpo1
  obtain ⟨vals1, hsat1, hvin1, hpre1⟩ := HS1 rv1 m1 os1 hpo1
  refine gzLook_free_stmt h hc hsym hret hpt hva (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl
    hsat1 hvin1 hvi hpre1 hpost ?_
  intro rv2 m2 os2 hpo2
  exact HG rv1 m1 os1 rv2 m2 os2 hpo1 hpo2

end Zlib.Proof
