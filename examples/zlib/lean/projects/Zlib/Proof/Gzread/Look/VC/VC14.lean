import Zlib.Proof.Gzread.Look.VC.VC10

/-! # `gz_look`, allocation failure branch: `free(state->out); free(state->in);`
(`Zlib.Proof.GzreadLookVC14`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLook_free_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false)
    (hf : gzStateSchema.field? fld = some fd) (hfty : fd.ty = (CTy.int IntKind.u8).ptr)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals fld = some v)
    (hvp : v = .null ∨ ∃ b, v = .ptr b 0)
    (hpre : c.pre m os [v]) (hpost : c.post = FreePost)
    (H : ∀ rv m' os', FreePost m os [v] rv m' os' →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow fld]) :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat hf (by rw [hfty]; decide) (fun _ hp => by cases hp) hv ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  rw [hpt, hva]
  have hco : Sem.coerceCallArgs m [.ptr .void] false [(v, fd.ty)] = some [v] := by
    rw [hfty]
    rcases hvp with rfl | ⟨b, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, guard] <;> rfl
  erw [hco]
  refine ⟨hpre, fun rv m' os' hpo => ?_⟩
  rw [hpost] at hpo
  exact H rv m' os' hpo

end Zlib.Proof
