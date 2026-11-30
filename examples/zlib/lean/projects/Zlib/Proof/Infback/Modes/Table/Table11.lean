import Zlib.Proof.Infback.Modes.Table.Table10

/-!
# `Zlib.Proof.InfbackModesTable11` — generic `ret = inflate_table(...)` call VC
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_coerce_table_u32 {m : Mem} {b : BlockId} {o1 o2 o3 o4 : Int64} {c0 c1 : Nat}
    (_h0 : c0 < 2 ^ 31) (_h1 : c1 < 2 ^ 32) :
    Sem.coerceCallArgs m [CTy.typedef "codetype" (.int .u32), (CTy.int .u16).ptr, .int .u32,
        codeCTy.ptr.ptr, (CTy.int .u32).ptr, (CTy.int .u16).ptr] false
      [(Sem.ofIntCast .i32 (c0 : Int), .int .i32), (.ptr b o1, (CTy.int .u16).ptr),
       (.int .u32 (BitVec.ofNat 32 c1), .int .u32), (.ptr b o2, codeCTy.ptr.ptr),
       (.ptr b o3, (CTy.int .u32).ptr), (.ptr b o4, (CTy.int .u16).ptr)] =
      some [.int .u32 (BitVec.ofNat 32 c0), .ptr b o1, .int .u32 (BitVec.ofNat 32 c1), .ptr b o2,
        .ptr b o3, .ptr b o4] := by
  have e : BitVec.ofInt IntKind.u32.bits (BitVec.ofNat IntKind.i32.bits c0).toInt = BitVec.ofNat 32 c0 := by
    change BitVec.ofInt 32 (BitVec.ofNat 32 c0).toInt = _
    rw [← BitVec.ofInt_natCast, BitVec.ofInt_toInt]
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind,
    Sem.ofIntCast, IntKind.signed]
  refine ⟨by rw [e], ?_⟩
  change Val.int .u32 (BitVec.ofNat 32 (BitVec.ofNat 32 c1).toNat) = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Generic `ret = inflate_table(E, e2, e3, &(state->next), &(state->bf), state->work);`. -/
theorem vc_table_call_gen {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {en : String} {ev : Nat} {e2 e3 : CExpr} {bf : String} {lo bo c : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hen_r : (mkIbRegs ctx rv).lookup en = none) (hen_s : ctx.stkEnv.lookup en = none)
    (hen_b : ctx.baseEnv.lookup en = none) (hen : Sem.enumConst? ctx.prog.tags en = some (ev : Int))
    (hev : ev < 2 ^ 31) (hc32 : c < 2 ^ 32)
    (he2 : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.ptr ctx.ibw.stBid (Int64.ofNat lo)) (CTy.int .u16).ptr s mv [] →
      vcExprR ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv s mv [] e2 K)
    (he3 : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) s mv [] →
      vcExprR ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv s mv [] e3 K)
    (hfl_bf : fieldLayout? ctx.prog.tags (.structTy "inflate_state") bf = some (bo, .int .u32))
    (hbo : Int64.ofInt ((0 : Int64).toInt + (bo : Nat)) = Int64.ofNat bo)
    (hpre : InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 ev), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat bo),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)])
    (hk : ∀ rv' m' os', InfbackTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 ev), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat bo),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)] rv' m' os' →
      ∃ r : BitVec 32, rv' = .int .i32 r ∧
        k.normal ⟨mkIbRegs ctx { rv with ret := .int .i32 r }, ctx.stkEnv, m', os'⟩) :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (.expr (.assign .eq (.var "ret") (.call (.var "inflate_table")
        [.var en, e2, e3, .addrOf (.paren (.arrow (.var "state") "next")),
         .addrOf (.paren (.arrow (.var "state") bf)), .arrow (.var "state") "work"]))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_ret : (mkIbRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_ret, vcDiscardAssignVarCont_some,
    vcExprR_call_mk]
  have hproto : ctx.prog.fnProtos "inflate_table" =
      some (fnDefSig Zlib.Inftrees.inftreesTU_fn_inflate_table) := ctx.h.prog_fnProtos_inflate_table
  refine ib_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨cc, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) ctx.inSpecs_inflate_table
  dsimp only [fnDefSig, CTy.unqual]
  rw [hc_lu]
  have hsym : cc.sym = "inflate_table" := by
    rw [hc_sym]; change ctx.inflateTable.spec.sym = _; rw [ctx.inflateTable.sym_eq]; rfl
  have hpt : cc.paramTys = Zlib.Inftrees.inftreesTU_fn_inflate_table.params.map (·.ty) := by
    rw [hc_ptys]; exact ctx.inflateTable.paramTys_eq
  refine ⟨hsym, (hc_ret.trans ctx.inflateTable.retTy_eq).symm, by rw [hpt],
    (hc_var.trans ctx.inflateTable.variadic_eq).symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hen_r, vcVarCont_none]
  try dsimp only
  rw [hen_s]
  try dsimp only
  rw [hen_b]
  try dsimp only
  rw [hen]
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine he2 _ _ (by simp) ?_
  rw [vcCallArgs_cons_mk]
  refine he3 _ _ (by simp) ?_
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_next : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "next" =
      some (160, .ptr codeCTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_next]
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_bf]
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine ib_read_state_arr hc (ib_fl_arr ctx "work" 808 576 (.int .u16) 288 2 (by zlib_schema_field_tac))
    (by simp) ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hpt' : cc.paramTys = [CTy.typedef "codetype" (.int .u32), (CTy.int .u16).ptr, .int .u32,
      codeCTy.ptr.ptr, (CTy.int .u32).ptr, (CTy.int .u16).ptr] := hpt
  have hvar' : cc.variadic = false := hc_var.trans ctx.inflateTable.variadic_eq
  rw [hpt', hvar']
  have e160 : Int64.ofInt ((0 : Int64).toInt + (160 : Nat)) = Int64.ofNat 160 := rfl
  have e808 : Int64.ofInt ((0 : Int64).toInt + (808 : Nat)) = Int64.ofNat 808 := rfl
  rw [e160, hbo, e808]
  erw [ib_coerce_table_u32 (c0 := ev) (c1 := c) hev hc32]
  try dsimp only
  refine ⟨hc_pre m os _ hc.bud_ok ?_, fun rv' m' os' hpo => ?_⟩
  · change ctx.inflateTable.spec.pre m os _
    rw [ctx.inflateTable.pre_eq]
    exact hpre
  · rw [hc_post] at hpo
    change ctx.inflateTable.spec.post m os _ rv' m' os' at hpo
    rw [ctx.inflateTable.post_eq] at hpo
    obtain ⟨r, hrv, hkn⟩ := hk rv' m' os' hpo
    subst hrv
    refine ⟨by simp, rfl, ?_⟩
    rw [hlu_ret, vcDiscardAssignStepCont_some]
    simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
      CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
    refine ⟨by trivial, ⟨_, rfl⟩, fun bv hbv => ?_⟩
    subst bv
    have hr : BitVec.ofInt 32 r.toInt = r := BitVec.ofInt_toInt
    erw [hr]
    exact hkn

end Zlib.Proof.Infback
