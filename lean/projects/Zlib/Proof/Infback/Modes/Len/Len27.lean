import Zlib.Proof.Infback.Modes.Len.Len26

/-!
# `Zlib.Proof.InfbackModesLen27` — `inflate_fast(strm, state->wsize);` through
`infbackInflateFastSpec` (`ctx.inflateFast`)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_read_wsize {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {regs : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    (hc : IbCore ctx strict rv sf sv { regs := regs, stack := stk, mem := m, os := os }) :
    Sem.readVal ctx.prog.tags m ctx.ibw.stBid 72 (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits))) := by
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  have hws_nf := hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold readNatField? at hws_nf
  rw [readField?_inflate_state_eq] at hws_nf
  dsimp only at hws_nf
  have h72o : Int64.ofNat 72 = (72 : Int64) := rfl
  rw [h72o] at hws_nf
  cases hr : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 72 (.int .u32) with
  | none => simp [hr] at hws_nf
  | some v =>
    rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _
    all_goals try (simp [hr] at hws_nf; done)
    have hik : ik = .u32 := by
      unfold Sem.readVal at hr
      rw [hstb] at hr
      dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind] at hr
      cases hal : Mem.isAligned stblk 72 IntKind.u32.align
      · simp [hal, guard] at hr
      · cases hrb : m.readBytes ctx.ibw.stBid 72 IntKind.u32.bytes with
        | none => simp [hal, hrb, guard] at hr
        | some bs =>
          cases hdec : Mem.decodeInt .u32 bs with
          | none => simp [hal, hrb, hdec, guard] at hr
          | some _ =>
            simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, Option.some.injEq] at hr
            injection hr with hik _
            exact hik.symm
    subst hik
    simp only [hr, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hws_nf
    congr 2
    apply BitVec.eq_of_toNat_eq
    have hwb15 := hc.ibw_inv.2.2.2.2.1
    have hws_lt : 2 ^ ctx.ibw.wbits < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hws_nf]
    dsimp only [IntKind.bits]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hws_lt]


def ibFastArgs (ctx : IbCtx) : List Val :=
  [.ptr ctx.sb ctx.soff, Sem.ofIntCast .u32 (((BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits)).toNat : Nat) : Int)]

theorem vc_call_inflate_fast {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hpre : InflateFastPre ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (ibFastArgs ctx))
    (hk : ∀ rv' m' os', InfbackFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (ibFastArgs ctx) rv' m' os' →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.call (.var "inflate_fast") [.var "strm", .arrow (.var "state") "wsize"])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "inflate_fast" =
      some (fnDefSig Zlib.Inffast.inffastTU_fn_inflate_fast) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "inflate_fast").trans prog0_fnProtos_inflate_fast
  refine ib_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) ctx.inSpecs_inflate_fast
  dsimp only [fnDefSig, CTy.unqual]
  rw [hc_lu]
  have hsym : c.sym = "inflate_fast" := by
    rw [hc_sym]; change ctx.inflateFast.spec.sym = _; rw [ctx.inflateFast.sym_eq]; rfl
  have hpt : c.paramTys = Zlib.Inffast.inffastTU_fn_inflate_fast.params.map (·.ty) := by
    rw [hc_ptys]; exact ctx.inflateFast.paramTys_eq
  refine ⟨hsym, (hc_ret.trans ctx.inflateFast.retTy_eq).symm, by rw [hpt],
    (hc_var.trans ctx.inflateFast.variadic_eq).symm, ?_⟩
  have hlu_strm : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  unfold vcCallArgs; rw [vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_ws : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wsize" =
      some (72, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wsize" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_ws]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  have h72 : Int64.ofInt ((0 : Int64).toInt + (72 : Nat)) = 72 := rfl
  rw [h72, ib_read_wsize hc]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append]
  have hvar' : c.variadic = false := hc_var.trans ctx.inflateFast.variadic_eq
  rw [hpt, hvar']
  have hco : Sem.coerceCallArgs m (Zlib.Inffast.inffastTU_fn_inflate_fast.params.map (·.ty)) false
      [(.ptr ctx.sb ctx.soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr),
       (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits)), CTy.int .u32)] =
      some (ibFastArgs ctx) := by
    simp [Zlib.Inffast.inffastTU_fn_inflate_fast, ibFastArgs, Sem.coerceCallArgs, Sem.castVal,
      CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind, IntKind.signed]
  rw [hco]
  refine ⟨hc_pre m os _ hc.bud_ok ?_, fun rv' m' os' hpo => ?_⟩
  · change ctx.inflateFast.spec.pre m os (ibFastArgs ctx)
    rw [ctx.inflateFast.pre_eq]
    exact hpre
  · rw [hc_post] at hpo
    change ctx.inflateFast.spec.post m os (ibFastArgs ctx) rv' m' os' at hpo
    rw [ctx.inflateFast.post_eq] at hpo
    exact hk rv' m' os' hpo

end Zlib.Proof.Infback
