import Zlib.Proof.Infback.Main.Main1

/-!
# `Zlib.Proof.InfbackMain2` — `TYPE` at the `ModeW` level, case-block entry, `state->mode` read
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_eraseList_append (a b : List AnnStmt) :
    AnnStmt.eraseList (a ++ b) = AnnStmt.eraseList a ++ AnnStmt.eraseList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, AnnStmt.eraseList_cons, ih]

/-- Label-free annotated copy of the switch arms after `TYPE`. -/
def ibAfterType : List AnnStmt := (annotateInfbackListAux {} 0 0 (ibSwitchList.drop 8)).1

theorem ibAfterType_noLabel : ∀ lbl, AnnStmt.annHasLabelList lbl ibAfterType = false :=
  fun _ => rfl

theorem ibSwitchList_drop1 (ctx : IbCtx) (strict : Bool) :
    ibSwitchList.drop 1 =
      AnnStmt.eraseList (ibTypeLastIf :: (ibTypeTail ctx strict ++ ibAfterType)) := by
  rw [AnnStmt.eraseList_cons, ib_eraseList_append, ibAfterType, erase_annotateInfbackList]
  rfl

/-- `TYPE` case (switch target `nop :: drop 1`) at the `ModeW` level. -/
theorem vc_type_case_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TYPE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 1) k)) := by
  rw [ibSwitchList_drop1 ctx strict]
  exact vcStmtListGen_mode_sound hm ctx.inSpecs hk hr
    (vc_type_case_inv ibAfterType_noLabel hinv hmode hg hbrk)

/-- Enter a switch-arm block `{ ; arm... }` and discharge the block-exit wrappers. -/
theorem ib_case_block {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {L : List CStmt} {t1 : CStmt} {ts : List CStmt}
    (hL : L = t1 :: ts)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hcase : ∀ (kp' : ContPost) (k' : Cont),
      ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) (cur :: outer) kp' k' →
      Refines ctx.prog.tags ctx.baseEnv [] (cur :: outer) s env [] m →
      (∀ s_g, GotoLeavePost ctx strict s_g → kp'.onGoto "inf_leave" s_g) →
      (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
        kp'.onBreak s') →
      W Q (.running (.stmt .nop) env [] m s.os (.stmts L k'))) :
    W Q (.running (.stmt (.block (.nop :: L))) env blks m s.os k) := by
  subst hL
  refine wpMode_block_cons hm .nop t1 ts hk hr (fun hin hr' => hcase _ _ hin hr' ?_ ?_)
  · intro s_g hgp
    obtain ⟨rv', sf', sv', r, hret, hc'⟩ := id hgp
    show kp.onGoto "inf_leave" (s_g.exitBlock s.regs.length s.stack.length)
    rw [exitBlock_same_len (hc'.regs_len.trans hc.regs_len.symm)
      (hc'.stack_len.trans hc.stack_len.symm)]
    exact hg _ hgp
  · intro s' hlt hinv'
    obtain ⟨rv', sf', sv', hc', _⟩ := id hinv'
    show kp.onBreak (s'.exitBlock s.regs.length s.stack.length)
    rw [exitBlock_same_len (hc'.regs_len.trans hc.regs_len.symm)
      (hc'.stack_len.trans hc.stack_len.symm)]
    exact hbrk _ hlt hinv'

/-- Rvalue `state->mode`. -/
theorem vc_read_mode {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hK : ∀ ty, K (.int .u32 (BitVec.ofNat 32 sf.mode)) ty s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] (.arrow (.var "state") "mode") K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 8 (.typedef "inflate_mode" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 sf.mode)) := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  rw [h8, hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK _⟩

end Zlib.Proof.Infback
