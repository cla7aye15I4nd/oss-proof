import Zlib.Proof.Infback.Modes.Table.Table6

/-!
# `Zlib.Proof.InfbackModesTable7` — the `inflate_table(CODES, ...)` call VC; `TableCodesCallW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_coerce_table {m : Mem} {b : BlockId} {o1 o2 o3 o4 : Int64} {c0 c1 : Nat}
    (h0 : c0 < 2 ^ 31) (h1 : c1 < 2 ^ 31) :
    Sem.coerceCallArgs m [CTy.typedef "codetype" (.int .u32), (CTy.int .u16).ptr, .int .u32,
        codeCTy.ptr.ptr, (CTy.int .u32).ptr, (CTy.int .u16).ptr] false
      [(Sem.ofIntCast .i32 (c0 : Int), .int .i32), (.ptr b o1, (CTy.int .u16).ptr),
       (Sem.ofIntCast .i32 (c1 : Int), .int .i32), (.ptr b o2, codeCTy.ptr.ptr),
       (.ptr b o3, (CTy.int .u32).ptr), (.ptr b o4, (CTy.int .u16).ptr)] =
      some [.int .u32 (BitVec.ofNat 32 c0), .ptr b o1, .int .u32 (BitVec.ofNat 32 c1), .ptr b o2,
        .ptr b o3, .ptr b o4] := by
  have e : ∀ c : Nat, c < 2 ^ 31 →
      BitVec.ofInt IntKind.u32.bits (BitVec.ofNat IntKind.i32.bits c).toInt = BitVec.ofNat 32 c := by
    intro c _
    change BitVec.ofInt 32 (BitVec.ofNat 32 c).toInt = _
    rw [← BitVec.ofInt_natCast, BitVec.ofInt_toInt]
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind,
    Sem.ofIntCast, IntKind.signed]
  exact ⟨by rw [e c0 h0], by rw [e c1 h1]⟩

theorem ib_fl_arr (ctx : IbCtx) (fld : String) (off sz : Nat) (elt : CTy) (n : Nat) (al : Nat)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .array elt (some n), sz, al⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .array elt (some n)) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

/-- `ret = inflate_table(CODES, state->lens, 19, &(state->next), &(state->lenbits), state->work);` -/
theorem vc_codes_call {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx)
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hsn : sf.snext = .ptr ctx.ibw.stBid (Int64.ofNat 1384)) (hlb : sf.lenbits = 7)
    (hl : LensOk ctx s.mem (fun i => i < 19) 7)
    (hk : ∀ (r : BitVec 32) (L : Nat) (v : Val) s',
      IbCore ctx strict { rv with ret := .int .i32 r } { sf with snext := v, lenbits := L } sv s' →
      s'.os = s.os →
      (r = 0 → 1 ≤ L ∧ L ≤ 15 ∧
        ∃ used, PrefixCodeTable ctx.prog.tags s'.mem (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) L used false) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (.expr ibTableCodesCallE) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibTableCodesCallE
  have hlu_ret : (mkIbRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_ret, vcDiscardAssignVarCont_some,
    vcExprR_call_mk]
  have hproto : ctx.prog.fnProtos "inflate_table" =
      some (fnDefSig Zlib.Inftrees.inftreesTU_fn_inflate_table) := ctx.h.prog_fnProtos_inflate_table
  refine ib_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) ctx.inSpecs_inflate_table
  dsimp only [fnDefSig, CTy.unqual]
  rw [hc_lu]
  have hsym : c.sym = "inflate_table" := by
    rw [hc_sym]; change ctx.inflateTable.spec.sym = _; rw [ctx.inflateTable.sym_eq]; rfl
  have hpt : c.paramTys = Zlib.Inftrees.inftreesTU_fn_inflate_table.params.map (·.ty) := by
    rw [hc_ptys]; exact ctx.inflateTable.paramTys_eq
  refine ⟨hsym, (hc_ret.trans ctx.inflateTable.retTy_eq).symm, by rw [hpt],
    (hc_var.trans ctx.inflateTable.variadic_eq).symm, ?_⟩
  -- argument 1: `CODES`
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  have hlu_c : (mkIbRegs ctx rv).lookup "CODES" = none := rfl
  have hlu_cs : ctx.stkEnv.lookup "CODES" = none := rfl
  have hlu_cb : ctx.baseEnv.lookup "CODES" = none :=
    ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hen : Sem.enumConst? ctx.prog.tags "CODES" = some 0 := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_CODES
  rw [hlu_c, vcVarCont_none]
  try dsimp only
  rw [hlu_cs]
  try dsimp only
  rw [hlu_cb]
  try dsimp only
  rw [hen]
  try dsimp only
  -- argument 2: `state->lens`
  rw [vcCallArgs_cons_mk]
  refine ib_read_state_arr hc (ib_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac))
    (by simp) ?_
  -- argument 3: `19`
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk]
  -- argument 4: `&(state->next)`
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
  -- argument 5: `&(state->lenbits)`
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [ib_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)]
  try dsimp only
  -- argument 6: `state->work`
  rw [vcCallArgs_cons_mk]
  refine ib_read_state_arr hc (ib_fl_arr ctx "work" 808 576 (.int .u16) 288 2 (by zlib_schema_field_tac))
    (by simp) ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hpt' : c.paramTys = [CTy.typedef "codetype" (.int .u32), (CTy.int .u16).ptr, .int .u32,
      codeCTy.ptr.ptr, (CTy.int .u32).ptr, (CTy.int .u16).ptr] := hpt
  have hvar' : c.variadic = false := hc_var.trans ctx.inflateTable.variadic_eq
  rw [hpt', hvar']
  have e168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  have e160 : Int64.ofInt ((0 : Int64).toInt + (160 : Nat)) = Int64.ofNat 160 := rfl
  have e136 : Int64.ofInt ((0 : Int64).toInt + (136 : Nat)) = Int64.ofNat 136 := rfl
  have e808 : Int64.ofInt ((0 : Int64).toInt + (808 : Nat)) = Int64.ofNat 808 := rfl
  rw [e168, e160, e136, e808]
  erw [ib_coerce_table (c0 := 0) (c1 := 19) (by decide) (by decide)]
  try dsimp only
  have hargs : [Val.int .u32 (BitVec.ofNat 32 0), .ptr ctx.ibw.stBid (Int64.ofNat 168),
      .int .u32 (BitVec.ofNat 32 19), .ptr ctx.ibw.stBid (Int64.ofNat 160),
      .ptr ctx.ibw.stBid (Int64.ofNat 136), .ptr ctx.ibw.stBid (Int64.ofNat 808)] = ibCodesArgs ctx := rfl
  rw [hargs]
  refine ⟨hc_pre m os _ hc.bud_ok ?_, fun rv' m' os' hpo => ?_⟩
  · change ctx.inflateTable.spec.pre m os (ibCodesArgs ctx)
    rw [ctx.inflateTable.pre_eq]
    exact ib_codes_pre hc hsn hlb hl
  · rw [hc_post] at hpo
    change ctx.inflateTable.spec.post m os (ibCodesArgs ctx) rv' m' os' at hpo
    rw [ctx.inflateTable.post_eq] at hpo
    obtain ⟨r, L, v, hrv, hos, hc', hsucc⟩ := ib_codes_post hfp hc hsn hlb hl hpo
    subst hrv hos
    refine ⟨by simp, rfl, ?_⟩
    rw [hlu_ret, vcDiscardAssignStepCont_some]
    simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
      CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
    refine ⟨by trivial, ⟨_, rfl⟩, fun bv hbv => ?_⟩
    subst bv
    have hr : BitVec.ofInt 32 r.toInt = r := BitVec.ofInt_toInt
    erw [hr]
    have hset : (mkIbRegs ctx rv).set "ret" (.int .i32 r) (.int .i32) =
        mkIbRegs ctx { rv with ret := .int .i32 r } := rfl
    rw [hset]
    exact hk r L v _ (hc'.with_regs _ (Or.inl ⟨_, rfl⟩) hc'.len_ty hc'.from_ty hc'.copy_ty hc'.bits_le
      hc'.hold_lt hc'.have_lt hc'.in_buf hc'.win_ok) rfl hsucc

/-- `TableCodesCallW` discharged from the footprint hypothesis. -/
theorem tableCodesCallW_of {ctx : IbCtx} {strict : Bool} (hfp : InflateTableFootprint ctx) :
    TableCodesCallW ctx strict := by
  intro W hm Q outer kp k cur s env blks m M rv sf sv rest hrest hk hr hst hsh hsn hlc hlb hg hnext
  obtain ⟨hc, hmo, _, _, _, _, _, _, _, hl, hme⟩ := hst
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr ibTableCodesCallE) rest
    (fun s' => ∃ (r : BitVec 32) (L : Nat) (v : Val),
      IbCore ctx strict { rv with ret := .int .i32 r } { sf with snext := v, lenbits := L } sv s' ∧
      s'.os = s.os ∧
      (r = 0 → 1 ≤ L ∧ L ≤ 15 ∧
        ∃ used, PrefixCodeTable ctx.prog.tags s'.mem (.ptr ctx.ibw.stBid (Int64.ofNat 1384)) L used false))
    hrest hk hr
    (vc_codes_call hfp hc (hsn.trans rfl) hlb (hl.mono (fun i hi => ordSet_all hsh i hi))
      (fun r L v s' hc' hos hsucc => ⟨r, L, v, hc', hos, hsucc⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨r, L, v, hc1, hos1, hsucc⟩
  exact hnext r _ _ _ _ cur1 env1 blks1 m1 hr1 hc1 rfl hmo rfl rfl rfl
    (fun hs => by rw [hos1]; exact hme hs) rfl
    (fun h0 => by
      obtain ⟨a, b, used, hp⟩ := hsucc h0
      exact ⟨a, b, used, by rw [hlc]; exact hp⟩)

end Zlib.Proof.Infback
