import Zlib.Proof.Gzread.Pub.Close.R5

/-! # `gzclose_r` tail VC, `if (state->size) { inflateEnd(…); free(out); free(in); }`
(`Zlib.Proof.GzreadPubCloseR6`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrp_coerceCallArgs_inflateEnd {m : Mem} {sb : BlockId} {off : Int64} {t : CTy} :
    Sem.coerceCallArgs m (Zlib.Inflate.inflateTU_fn_inflateEnd.params.map (·.ty)) false
      [(.ptr sb off, .ptr t)] = some [.ptr sb off] := by
  have h1 := coerceCallArgs_of_valScalarTyped (m := m)
    (params := Zlib.Inflate.inflateTU_fn_inflateEnd.params)
    (args := [.ptr sb off]) rfl (by
      intro pv hpv
      simp only [Zlib.Inflate.inflateTU_fn_inflateEnd, List.zip, List.zipWith,
        List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨sb, off, rfl⟩)
  unfold Sem.coerceCallArgs at h1 ⊢
  simpa [Zlib.Inflate.inflateTU_fn_inflateEnd] using h1

/-- `free(state->fld);` as the last statement of a block. -/
theorem gzrp_cr_freeFieldLast {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {e r : Val} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false)
    (hf : gzStateSchema.field? fld = some fd) (hfty : ∃ t, fd.ty = .ptr t)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals fld = some v)
    (hvp : v = .null ∨ ∃ b, v = .ptr b 0)
    (hpre : c.pre m os [v]) (hpost : c.post = FreePost)
    (H : ∀ rv m' os', FreePost m os [v] rv m' os' →
      k.normal { regs := gzrpCRRegs gz e r, stack := [], mem := m', os := os' }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      [AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow fld])] := by
  obtain ⟨t, hfty⟩ := hfty
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat hf (by rw [hfty]; rfl) (fun _ hp => by cases hp) hv ?_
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

theorem gzrp_cr_ifSize {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {ci cf : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {e r : Val} {vals : FieldVals} {w : BitVec 32} {s2 : AnnStmt} {rest : List AnnStmt}
    (hci : contracts "inflateEnd" = some ci) (hsymi : ci.sym = "inflateEnd") (hreti : ci.retTy = .int .i32)
    (hpti : ci.paramTys = Zlib.Inflate.inflateTU_fn_inflateEnd.params.map (·.ty)) (hvai : ci.variadic = false)
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvs : vals "size" = some (.int .u32 w))
    (H0 : w = 0 → vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os } (s2 :: rest))
    (H1 : w ≠ 0 → ci.pre m os [.ptr gz 136] ∧ ∀ rv m1 os1, ci.post m os [.ptr gz 136] rv m1 os1 →
      ∃ vals1 vo, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧ vals1 "out" = some vo ∧
        (vo = .null ∨ ∃ b, vo = .ptr b 0) ∧ cf.pre m1 os1 [vo] ∧
        ∀ rv2 m2 os2, FreePost m1 os1 [vo] rv2 m2 os2 →
          ∃ vals2 vi, StructAt prog.tags m2 gz 0 gzStateSchema true vals2 ∧ vals2 "in" = some vi ∧
            (vi = .null ∨ ∃ b, vi = .ptr b 0) ∧ cf.pre m2 os2 [vi] ∧
            ∀ rv3 m3 os3, FreePost m2 os2 [vi] rv3 m3 os3 →
              vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
                { regs := gzrpCRRegs gz e r, stack := [], mem := m3, os := os3 } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      (AnnStmt.ifStmt ((CExpr.var "state").arrow "size")
        (AnnStmt.block
          [AnnStmt.expr ((CExpr.var "inflateEnd").call [((CExpr.var "state").arrow "strm").paren.addrOf]),
            AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "out"]),
            AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "in"])])
        none :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) hvs ?_
  dsimp only [CTy.decay]
  by_cases hw : w = 0
  · refine vcBranch_int_eq_zero hw ?_
    exact H0 hw
  · refine vcBranch_int_ne_zero hw ?_
    obtain ⟨hprei, HI⟩ := H1 hw
    rw [vcStmtGen_block_cons_mk]
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateEnd ?_
    simp only [CTy.unqual]; rw [hci]
    refine ⟨hsymi, hreti.symm, by rw [hpti], hvai.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk]
    unfold vcExprR; try dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]
    rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
    dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hpti, hvai]
    erw [gzrp_coerceCallArgs_inflateEnd]
    have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
    dsimp only
    rw [h136]
    refine ⟨hprei, fun rv1 m1 os1 hpo1 => ?_⟩
    obtain ⟨vals1, vo, hsat1, hvo, hvop, hpre1, HF1⟩ := HI rv1 m1 os1 hpo1
    refine gzrp_cr_freeField h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      ⟨_, rfl⟩ hsat1 hvo hvop hpre1 hpostf (fun rv2 m2 os2 hpo2 => ?_)
    obtain ⟨vals2, vi, hsat2, hvi, hvip, hpre2, HF2⟩ := HF1 rv2 m2 os2 hpo2
    refine gzrp_cr_freeFieldLast h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      ⟨_, rfl⟩ hsat2 hvi hvip hpre2 hpostf (fun rv3 m3 os3 hpo3 => ?_)
    exact HF2 rv3 m3 os3 hpo3

end Zlib.Proof.GzreadPub
