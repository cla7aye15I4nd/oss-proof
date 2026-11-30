import Zlib.Proof.Gzread.Look.VC.VC16
import Zlib.Proof.Gzread.Look.AllocFailC
import Zlib.Proof.Gzread.Look.VC.VC29
import Zlib.Proof.Gzread.Look.VC.VC12

/-! # `gz_look`, `inflateInit2` failure: `free(out); free(in); size = 0; gz_error(...); return -1;`
(`Zlib.Proof.GzreadLookInitFailC`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzLookInitFailList : List AnnStmt :=
  match gzLookInitFail with
  | .block l => l
  | _ => []

theorem gzLookInitFailList_drop3 : gzLookInitFailList.drop 3 = gzLookAllocFailList.drop 2 := by
  rfl

theorem gzLook_initFail_block {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {s0 : SymState} (hregs : s0.regs.length = 2) (hstk : s0.stack.length = 0)
    (HB : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K) s0
      gzLookInitFailList) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K s0 gzLookInitFail := by
  rcases s0 with ⟨r, stk, m, os⟩
  dsimp only at hregs hstk
  dsimp only [gzLookInitFailList, gzLookInitFail, gzLookSetupList, gzLookInitBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at HB ⊢
  simp only [List.drop] at HB ⊢
  rw [vcStmtGen_block_cons_mk, hregs, hstk]
  exact HB

theorem gzLook_initFail_C {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cf c2 : CallContract} {K : ContPost}
    {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals} {vi vo : Val}
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvout : vals "out" = some vo)
    (hvi : vi = .null ∨ ∃ b, vi = .ptr b 0) (hvo : vo = .null ∨ ∃ b, vo = .ptr b 0)
    (hpre : cf.pre m os [vo])
    (HS1 : ∀ rv m1 os1, FreePost m os [vo] rv m1 os1 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧ vals1 "in" = some vi ∧ cf.pre m1 os1 [vi])
    (HS2 : ∀ rv1 m1 os1 rv2 m2 os2, FreePost m os [vo] rv1 m1 os1 → FreePost m1 os1 [vi] rv2 m2 os2 →
      ∃ vals2, StructAt prog.tags m2 gz 0 gzStateSchema true vals2 ∧
        ∀ m3, StructAt prog.tags m3 gz 0 gzStateSchema true (vals2.set "size" (.int .u32 (BitVec.ofInt 32 0))) →
          MemMutRange m2 m3 gz 40 44 → GzLookOomObl c2 (gzLookBlkK K) m3 os2 gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookInitFail := by
  refine gzLook_initFail_block rfl rfl ?_
  have E : ∀ m3 os3, GzLookOomObl c2 (gzLookBlkK K) m3 os3 gz →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK K)
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m3, os := os3 } (gzLookInitFailList.drop 3) := by
    intro m3 os3 hO
    rw [gzLookInitFailList_drop3]
    exact gzLook_allocFail_err h hc2 hsym2 hret2 hpt2 hva2 hO
  have E' := E
  dsimp only [gzLookInitFailList, gzLookInitFail, gzLookSetupList, gzLookInitBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at E' ⊢
  simp only [List.drop] at E' ⊢
  refine gzLook_free_stmt h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl
    hsat hvout hvo hpre hpostf ?_
  intro rv1 m1 os1 hpo1
  obtain ⟨vals1, hsat1, hvin1, hpre1⟩ := HS1 rv1 m1 os1 hpo1
  refine gzLook_free_stmt h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl
    hsat1 hvin1 hvi hpre1 hpostf ?_
  intro rv2 m2 os2 hpo2
  obtain ⟨vals2, hsat2, HK⟩ := HS2 rv1 m1 os1 rv2 m2 os2 hpo1 hpo2
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat2
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m3 _ hsat3 hmut3 => ?_⟩
  exact E' m3 os2 (HK m3 hsat3 hmut3)

end Zlib.Proof
