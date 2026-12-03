import Zlib.Proof.Infback.Main.Main13

/-!
# `Zlib.Proof.InfbackMain14` — statement 14 (`state = (struct inflate_state *)strm->state;`) and
`IbAfterNullW` from the post-statement-14 obligation `IbAfterStateW`

## Hand-off notes (current; supersedes `InfbackMain5`)
* Top-level theorem: `inflateBack_safe_afterState` (this file), exactly the
  `FrozenInfbackSpecs.inflateBack_safe` type, with hypotheses
  - `hcb` (callback assumption, as in `IbCtx.hcb`),
  - `htail : ∀ ctx strict, LenTailW ctx strict` (LEN tail: length extra bits ... window copy),
  - `hafter : IbAfterStateW ...` (statements 15..24: `strm->msg = Z_NULL`, `state->mode = TYPE`,
    `state->last = 0`, `state->whave = 0`, `next = strm->next_in`, `have = ...`, `hold = 0`,
    `bits = 0`, `put = state->window`, `left = state->wsize`, then building `IbCtx` and
    `IbLoopInv ctx strict (ibMeas ctx s) s` and calling the given `IbTailOK ctx`).
* Chain: Main1 (switch dispatch), Main2 (TYPE at ModeW, case-block entry, `state->mode` read),
  Main3 (`vc_switch_arm`, `vc_for_switch`), Main4 (`vc_main_tail`: for + `inf_leave`), Main5
  (`IbTailOK`, `IbParamPushOK`, ContractSafe builder for fn-pointer params), Main6
  (`ibParamPushOK`), Main7 (`IbBodyW`, callFrame plumbing), Main8/9 (generic decl steps),
  Main10 (block entry + 13 declarations, `IbDeclPost`), Main11 (`IbAfterDeclsW`), Main12/13
  (statement 13 incl. the `Z_STREAM_ERROR` return postcondition, `IbAfterNullW`), Main14.
* `ArgsWellTyped` already forces callback symbols to be non-library, non-libc (gives
  `IbCtx.hin_nfn` / `hin_nl` / `hin_nstd`); no contract problem found.
* Next: prove `IbAfterStateW` statement by statement with `wpMode_cons_nogoto` (pattern of
  `vc_null_check_ptr` / `vc_state_assign`), then assemble `IbCtx` (stack bids `nb hb lb` from
  `IbDeclPost`, `ibw` from `ZlibInv.lookup_stream`, callback syms from `ArgsWellTyped`, specs from
  `frozenInftreesSpecs` / `infbackInflateTableSpec` / `infbackInflateFastSpec`) and `IbCore`.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibStateAssignA : AnnStmt :=
  .expr (CExpr.assign AssignOp.eq (CExpr.var "state")
    (CExpr.cast (CTy.structTy "inflate_state").ptr ((CExpr.var "strm").arrow "state")))

theorem ibStateAssignA_erase : ibStateAssignA.erase = infbackFnStmts[14]! := rfl

theorem vc_state_assign {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {a1 a2 a3 a4 : Val}
    {sb st : BlockId} {soff : Int64}
    (hregs : regs = ibDeclRegs ++ ibParamRegs [.ptr sb soff, a1, a2, a3, a4])
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hst : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0))
    (hblk : ∃ blk, mem.blocks sb = some blk)
    (hk : kp.normal ⟨(ibDeclRegs ++ ibParamRegs [.ptr sb soff, a1, a2, a3, a4]).set "state" (.ptr st 0)
      (.ptr (.structTy "inflate_state")), stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      ibStateAssignA := by
  subst hregs
  unfold ibStateAssignA
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  vc_unfold_to_loop
  rw [show (ibDeclRegs ++ ibParamRegs [Val.ptr sb soff, a1, a2, a3, a4]).lookup "state" =
    some (Val.undef, .ptr (.structTy "inflate_state")) from rfl]
  dsimp only
  rw [vcExprR_arrow_mk, vcExprR_var_mk, show (ibDeclRegs ++ ibParamRegs [Val.ptr sb soff, a1, a2, a3, a4]).lookup "strm" =
    some (Val.ptr sb soff, _) from rfl, vcVarCont_some]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "state" =
      some (56, .ptr (.structTy "internal_state")) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "state" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "state" = some _) hst
  have hrd' : Sem.readVal prog.tags mem sb (Int64.ofInt (soff.toInt + ((56 : Nat) : Int)))
      (.ptr (.structTy "internal_state")) = some (.ptr st 0) := hrd
  rw [hrd']
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  vc_unfold_to_loop
  rw [show (ibDeclRegs ++ ibParamRegs [Val.ptr sb soff, a1, a2, a3, a4]).lookup "state" =
    some (Val.undef, .ptr (.structTy "inflate_state")) from rfl]
  exact ⟨rfl, Or.inr ⟨st, 0, rfl⟩, fun _ h => h ▸ hk⟩

/-- Prologue obligation from statement 15 on, after `state = strm->state` (`state` register holds
`&ibw.stBid`). -/
def IbAfterStateW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  (∀ ctx : IbCtx, IbTailOK ctx) →
  ∀ v owned m os (sb : BlockId) (soff : Int64) (a1 a2 a3 a4 : Val) (ibw : InflateBackWitness),
    ZlibInv prog gEnv m0 os0 v owned m os →
    IbCbPre prog m0 userWrite userIn userExt v owned m [.ptr sb soff, a1, a2, a3, a4] →
    inflateBack_contract.pre prog.tags owned v m [.ptr sb soff, a1, a2, a3, a4] →
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false [.ptr sb soff, a1, a2, a3, a4] →
    (∀ a ∈ [.ptr sb soff, a1, a2, a3, a4],
      Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    StreamCallGuard prog.tags owned v m inflateBack_contract [.ptr sb soff, a1, a2, a3, a4] →
    ((sb, soff), .inflateBack) ∈ v.streams →
    InflateBackInv prog.tags m (.ptr sb soff) ibw →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig (zlibExt userExt) strict W →
      (strict = true → os.readBudget.isSome = true) →
    ∀ (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (env : Env) (blks : List BlockId) (k : Cont)
      (regs : RegEnv) (stk : Env) (mem : Mem) (nb hb lb : BlockId) (cur1 : FrameScope) (env1 : Env)
      (blks1 : List BlockId) (m1' : Mem) (kpB : ContPost),
    ContOKGen prog zlibPointerConfig W (prog.fnStatics "inflateBack" ++ prog.globalEnv) Q
      infbackTU_fn_inflateBack.retTy [cur] kpB (.blockEnd env blks k) →
    (∀ rv m' os', kpB.onReturn rv m' os' =
      IbPostC (IbRetQ prog gEnv m0 os0 userWrite userIn v owned m os [.ptr sb soff, a1, a2, a3, a4]) m os
        [.ptr sb soff, a1, a2, a3, a4] rv m' os') →
    IbDeclPost prog.tags (ibParamRegs [.ptr sb soff, a1, a2, a3, a4]) m os ⟨regs, stk, mem, os⟩ nb hb lb →
    Refines prog.tags (prog.fnStatics "inflateBack" ++ prog.globalEnv) cur1 [cur]
      ⟨regs.set "state" (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), stk, mem, os⟩
      env1 blks1 m1' →
    W Q (.running (.stmt .nop) env1 blks1 m1' os
      (.stmts (infbackFnStmts.drop 15) (.blockEnd env blks k)))

theorem ibAfterNullW_of_afterState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hafter : IbAfterStateW prog gEnv m0 os0 userWrite userIn userExt) :
    IbAfterNullW prog gEnv m0 os0 userWrite userIn userExt := by
  intro htl v owned m os sb soff a1 a2 a3 a4 hInv hcbp hpre hawt hdisj hmodStream strict W hm hbud Q cur env blks k s'
    nb hb lb cur1 env1 blks1 m1' kpB hk hret hpost hr
  have hsr : StreamAlive prog.tags owned v m (.ptr sb soff) .inflateBack := by
    have hpre' := hpre
    dsimp only [inflateBack_contract] at hpre'
    exact hpre'.1.1
  rw [show infbackFnStmts.drop 14 = ibStateAssignA.erase :: infbackFnStmts.drop 15 from rfl]
  have hpost' := id hpost
  obtain ⟨hregs, hstk, hos, hnb, hhb, hlb, hnext, hoth, _⟩ := hpost'
  rcases s' with ⟨regs, stk, mem, os'⟩
  dsimp only at hregs hstk hos hnext hoth
  subst os'
  rcases hsr with hnull | ⟨⟨sb', soff', hpeq, hhas⟩, htc, _⟩
  · cases hnull
  injection hpeq with h1 h2; subst h1 h2
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, _, _, _⟩ := hInv.lookup_stream hhas
  cases sw with
  | deflate _ | inflate _ => cases hkind
  | inflateBack ibw =>
    have hibw : InflateBackInv prog.tags m (.ptr sb soff) ibw := hsw_inv
    rcases htc with ⟨_, _, sblk0, hpt_tc, hsb0, _⟩; cases hpt_tc
    have hsb_lt : sb < m.nextBlock := by
      exact Nat.lt_of_not_le fun hc => by rw [m.fresh _ hc] at hsb0; cases hsb0
    have hsb_mem : mem.blocks sb = m.blocks sb :=
      hoth sb (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsb_lt hnb))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsb_lt (Nat.le_trans hnb (Nat.le_of_lt hhb))))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hsb_lt (Nat.le_trans hnb (Nat.le_of_lt (Nat.lt_trans hhb hlb)))))
    have hst : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "state" = some (.ptr ibw.stBid 0) :=
      (readField?_congr_block _ hsb_mem).trans hibw.2.2.2.2.2.2.1
    refine wpMode_cons_nogoto hm (fun _ => none) ibStateAssignA (infbackFnStmts.drop 15)
      (fun s2 => s2 = ⟨regs.set "state" (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), stk, mem, os⟩)
      hk hr ?_ ?_
    · subst hregs
      exact vc_state_assign rfl (zStreamLayoutOK_of_init hInv.toAllProps) hst ⟨sblk0, hsb_mem.trans hsb0⟩ rfl
    · rintro cur2 s2 env2 blks2 m2 hr2 rfl
      exact hafter htl v owned m os sb soff a1 a2 a3 a4 ibw hInv hcbp hpre hawt hdisj hmodStream hhas hibw hm hbud Q cur
        env blks k regs stk mem nb hb lb cur2 env2 blks2 m2 kpB hk hret hpost hr2

/-- `inflateBack_safe` from `LenTailW` and the post-statement-14 prologue obligation. -/
theorem inflateBack_safe_afterState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (htail : ∀ (ctx : IbCtx) strict, LenTailW ctx strict)
    (hafter : IbAfterStateW prog gEnv m0 os0 userWrite userIn userExt) :
    ContractSafeCbLocal (IbCbPre prog m0 userWrite userIn userExt) prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b)
      Zlib.Infback.inflateBack_contract :=
  inflateBack_safe_afterNull h htail (ibAfterNullW_of_afterState hafter)

end Zlib.Proof.Infback
