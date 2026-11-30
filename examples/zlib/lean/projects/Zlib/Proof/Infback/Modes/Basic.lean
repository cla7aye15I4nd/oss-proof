import Zlib.Proof.Infback.Macros

/-!
# `Zlib.Proof.InfbackModes` — Per-Mode Building Blocks for the `inflateBack` State Machine

## Decomposition of `for (;;) switch (state->mode)` (hand-off notes)

Outer loop: `wpMode_forSwitch` (InfbackCtx) with `Inv := IbLoopInv ctx strict`,
`meas := ibMeas ctx`. For mode `M`, `hstep` hands over the raw target
`Sem.findSwitchTarget M (.block ibSwitchList) = .block (.nop :: ibSwitchList.drop (i+1))`
(each `case M:` label wraps a `nop`; the case body is the following list elements).
Annotate that list (`ibTypeTail`, `ibStoredTail` here are the hand-written annotated prefixes,
bridged to the raw AST by `rfl` in `ibSwitchList_type` / `ibSwitchList_stored`; the remainder
can be `annotateInfbackListAux` output, only `hrest : no labels` is needed), then
`vcStmtListGen_mode_sound`. Break ⇒ `IbLoopInv` at smaller `ibMeas`; `goto inf_leave` ⇒
`GotoLeavePost` (consumed by `inf_leave_vc`).

* `TYPE` (env `ctx.inSpecs` only): DONE. `vc_type_case_inv` / `vc_type_case_full`
  (last-block arm `vc_type_last_if`; `NEEDBITS(3)`; `vc_set_last`; `DROPBITS(1)`;
  inner switch `vc_type_inner_switch` with `vc_set_mode_named`, `vc_set_msg`; the
  `inflate_fixed` arm `vc_type_fixed_arm` via `vc_call_inflate_fixed`, `IbCore.step_fixed`,
  `ib_lenTables_fixed`; `DROPBITS(2)`; measure decrease by ≥ 3 bits or mode BAD/DONE).
* `STORED` (mixed envs): AST bridged (`ibSwitchList_stored`), header `BYTEBITS; NEEDBITS(32)`
  done (`vc_stored_head`). Remaining: length check (pure u64 `&`, `>>`, `^`, `!=` VC, then
  `vcStmtList_bad_msg`), `state->length = (unsigned)hold & 0xffff` (field write, cf.
  `vc_set_last`), `INITBITS` (`vc_initbits`), copy loop `while (state->length != 0)`, then
  `vc_set_mode_named` TYPE + break. The copy body mixes `PULL` (`vc_pull`, `inSpecs`) and
  `ROOM` (`vc_room`, `outSpecs`) and `memcpy` (`inSpecs_memcpy`): use `wpMode_while` +
  `wpMode_cons_stmt` to switch env per statement (or build a combined env and prove a
  contract-monotonicity lemma for `vcStmtGen`; none exists). Loop measure: `length`
  (copy ≥ 1 since PULL gives `have > 0`, ROOM gives `left ≥ 1`); outer measure: after
  `INITBITS`, `infbackProgMeas` is ≥ 32 below the entry value and the loop only lowers it.
  Missing: `IbWin` update for `put += copy; left -= copy` (window fill), `IbInBuf` update
  for `next += copy; have -= copy`, memcpy pre (readable `next`, writable `put`, disjoint).
  Estimate ~900 lines.
* `TABLE`: `NEEDBITS(14)` + 3 field writes + bound check; `while (have < ncode)` with
  `order[]` static reads; zero-fill loop; `inflate_table(CODES)` (needs an
  `IbCore.step_*` transfer like `IbCore.step_fixed`, from `InfbackTablePost`); code-length
  decode loop (`root_pull_step`), repeat codes 16/17/18 (`NEEDBITS(here.bits + k)`);
  `lens[256]` check; two more `inflate_table` calls; then FALLS THROUGH into `LEN`
  (TABLE's target list contains the LEN body: split at `case LEN:` with a lemma reusing
  the LEN VC). Estimate ~2500 lines.
* `LEN`: fast path (`RESTORE`, `inflate_fast` via `InfbackFastPost`, `LOAD`), root/sub
  decode loops (`root_pull_step`/`sub_pull_step`, measure `22 - bits`), literal
  (`ROOM` + `*put++`, mixed env), end-of-block, invalid code, length/distance extra bits,
  distance decode, too-far-back check, copy `do { ROOM(); ... } while (length)`.
  Estimate ~3000 lines.
* `DONE` / `BAD` / `default`: `ret = c; goto inf_leave;` ⇒ `GotoLeavePost` (register write
  of `ret` only). ~80 lines for one generic lemma.

### Observations
* `IbLoopInv` was adequate for `TYPE` (no change needed). The `inflate_fixed` post is
  field-level (`readField?` equalities), not byte-level, so `IbCore.step_st_mut` cannot be
  used after calls; `IbCore.step_fixed` re-proves `InflateBackInv` / `IbStateAt` from field
  equalities. `inflate_table` / `inflate_fast` will need analogous transfer lemmas.
* `vcStmtList_bad_msg` requires a trailing `break`; the `TYPE` `default:` arm has none
  (it falls out of the inner switch), hence `vc_set_msg`.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. Generic `state->mode = NAME;` -/

/-- `state->mode = NAME;` for an enum constant `NAME` with value `mv`. -/
theorem vc_set_mode {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hlu_r : (mkIbRegs ctx rv).lookup name = none)
    (hlu_s : ctx.stkEnv.lookup name = none)
    (hlu_g : ctx.baseEnv.lookup name = none)
    (henum : Sem.enumConst? ctx.prog.tags name = some (mv : Int))
    (hmv : mv < 2 ^ 31)
    (hk : ∀ s',
      IbCore ctx strict rv { sf with mode := mv } sv s' →
      s'.os = s.os →
      (∀ b, b ≠ ctx.ibw.stBid → s'.mem.blocks b = s.mem.blocks b) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_r, vcVarCont_none]
  rw [hlu_s, hlu_g, henum]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  rw [h8]
  have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (mv : Int)).toInt =
      BitVec.ofNat 32 mv := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 (mv : Int)).toInt = BitVec.ofNat 32 mv
    rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rw [hbv]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr_mode, hrd_mode, hmut_mode⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 mv)) (by rw [hsz_m]; decide)
      ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut_mode
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m ctx.ibw.stBid 8 (.typedef "inflate_mode" (.int .u32))
    (.int .u32 (BitVec.ofNat 32 mv)) = some m3 at hwr_mode
  rw [hwr_mode]
  dsimp only
  have hsf3 : IbStateAt ctx m3 { sf with mode := mv } := by
    rcases hc.state_at with ⟨_, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      _, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have hdisj := fun off ty (hlo : 12 ≤ off) (hhi : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
      state_readVal_disj (m1 := m) hc.ibw_inv hmut_mode off ty hhi (Or.inr hlo)
    have hrd_u32 : Sem.readVal ctx.prog.tags m3 ctx.ibw.stBid 8 (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 mv)) := by
      simpa [Sem.readVal, CTy.unqual] using hrd_mode
    exact ⟨(by omega : mv < 2 ^ 32), b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      hrd_u32,
      (hdisj 12 _ (by decide) (by rw [sizeofTy_int]; decide)).trans r2,
      (hdisj 76 _ (by decide) (by rw [sizeofTy_int]; decide)).trans r3,
      IbRdK.congr (hdisj 108 _ (by decide) (by rw [sizeofTy_int]; decide)) r4,
      IbRdK.congr (hdisj 112 _ (by decide) (by rw [sizeofTy_int]; decide)) r5,
      IbRdK.congr (hdisj 116 _ (by decide) (by rw [sizeofTy_int]; decide)) r6,
      IbRdK.congr (hdisj 120 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r7,
      IbRdK.congr (hdisj 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
      IbRdK.congr (hdisj 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
      IbRdK.congr (hdisj 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
      IbRdK.congr (hdisj 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
      IbRdK.congr (hdisj 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
      IbRdK.congr (hdisj 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
      IbRdK.congr (hdisj 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
      IbRdK.congr (hdisj 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩
  obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
  have hc3 := hc.step_st_mut hmut_mode (Or.inl (by decide)) hsf3
    (hc.win_ok.congr_win (hmut_mode.2.1 _ hwin_ne_st))
  exact hk _ hc3 rfl (fun b hb => hmut_mode.2.1 b hb)

/-! ## 2. Raw/Annotated AST of the `switch` and the `TYPE` Case -/

def ibForStmt : CStmt := infbackFnStmts[25]!

def ibSwitchList : List CStmt :=
  match ibForStmt with
  | .forStmt _ _ _ (.switchStmt _ (.block ss)) => ss
  | _ => []

theorem ibForStmt_eq :
    ibForStmt = .forStmt none none none
      (.switchStmt (.arrow (.var "state") "mode") (.block ibSwitchList)) := rfl

/-- `BITS(e)` = `((unsigned)hold & ((1U << (e)) - 1))`. -/
def ibBitsE (e : CExpr) : CExpr :=
  .paren (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.paren e))) (.lit 1))))

def ibDropAnn (e : CExpr) : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren e)),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren e))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ibByteBitsAnn : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.binary .bitAnd (.var "bits") (.lit 7))),
      .expr (.assign .subEq (.var "bits") (.binary .bitAnd (.var "bits") (.lit 7))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ibPullByteAnn : AnnStmt :=
  pullbyteAnn .none .none .none .none .none .none .none .dec .dec .dec .dec .dec .dec .dec
    none none none none none none none

def ibNeedAnn (ctx : IbCtx) (strict : Bool) (nValFn : SymState → Nat) (e : CExpr) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop (.binary .lt (.var "bits") (.cast (.int .u32) (.paren e)))
        ibPullByteAnn (needbitsInv ctx strict nValFn) needbitsMeas ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ibSetMode (name : String) : CExpr :=
  .assign .eq (.arrow (.var "state") "mode") (.var name)

def ibMsg (str : String) : CExpr :=
  .assign .eq (.arrow (.var "strm") "msg") (.cast (.ptr (.const_ (.int .i8))) (.strLit str))

def ibInnerList : List AnnStmt :=
  [ .caseStmt 0 .nop, .expr (ibSetMode "STORED"), .breakStmt,
    .caseStmt 1 .nop, .expr (.call (.var "inflate_fixed") [.var "state"]),
    .expr (ibSetMode "LEN"), .breakStmt,
    .caseStmt 2 .nop, .expr (ibSetMode "TABLE"), .breakStmt,
    .defaultStmt .nop, .expr (ibMsg "invalid block type"),
    .expr (ibSetMode "BAD") ]

def ibTypeInnerBody : AnnStmt := .block ibInnerList

/-- Inner-switch target for `case 1:` (`inflate_fixed(state); state->mode = LEN; break; ...`). -/
def ibTypeFixedTgt : AnnStmt := .block (.nop :: ibInnerList.drop 4)

theorem ibInner_tgt0 : AnnStmt.findSwitchAnnTarget ((0 : Nat) : Int) ibTypeInnerBody =
    some (.block (.nop :: ibInnerList.drop 1)) := rfl
theorem ibInner_tgt1 : AnnStmt.findSwitchAnnTarget ((1 : Nat) : Int) ibTypeInnerBody =
    some ibTypeFixedTgt := rfl
theorem ibInner_tgt2 : AnnStmt.findSwitchAnnTarget ((2 : Nat) : Int) ibTypeInnerBody =
    some (.block (.nop :: ibInnerList.drop 8)) := rfl
theorem ibInner_tgt3 : AnnStmt.findSwitchAnnTarget ((3 : Nat) : Int) ibTypeInnerBody =
    some (.block (.nop :: ibInnerList.drop 11)) := rfl

def ibTypeLastIf : AnnStmt :=
  .ifStmt (.arrow (.var "state") "last")
    (.block [ibByteBitsAnn, .expr (ibSetMode "DONE"), .breakStmt]) none

/-- Annotated `TYPE` case body after the `case TYPE:` label (ends in `break`). -/
def ibTypeTail (ctx : IbCtx) (strict : Bool) : List AnnStmt :=
  [ ibNeedAnn ctx strict (fun _ => 3) (.lit 3),
    .expr (.assign .eq (.arrow (.var "state") "last") (ibBitsE (.lit 1))),
    ibDropAnn (.lit 1),
    .switchStmt (ibBitsE (.lit 2)) ibTypeInnerBody,
    ibDropAnn (.lit 2),
    .breakStmt ]


theorem ibSwitchList_type (ctx : IbCtx) (strict : Bool) :
    ibSwitchList.take 8 =
      .caseStmt 16191 .nop :: AnnStmt.eraseList (ibTypeLastIf :: ibTypeTail ctx strict) := rfl
/-! ## 3. Mode-Name Facts and `if (state->last) { BYTEBITS(); state->mode = DONE; break; }` -/

theorem ib_baseEnv_lookup_none (ctx : IbCtx) (name : String)
    (hne : name ≠ "order") (hg : ctx.gEnv.lookup name = none) :
    ctx.baseEnv.lookup name = none := by
  simp only [IbCtx.baseEnv, List.cons_append, List.nil_append]
  simp [List.lookup, hne, hg]

theorem vc_set_mode_named {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hname : (name = "TYPE" ∧ mv = MODE_TYPE) ∨ (name = "STORED" ∧ mv = MODE_STORED) ∨
      (name = "TABLE" ∧ mv = MODE_TABLE) ∨ (name = "LEN" ∧ mv = MODE_LEN) ∨
      (name = "DONE" ∧ mv = MODE_DONE) ∨ (name = "BAD" ∧ mv = MODE_BAD))
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict rv { sf with mode := mv } sv s' →
      s'.os = s.os →
      (∀ b, b ≠ ctx.ibw.stBid → s'.mem.blocks b = s.mem.blocks b) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (ibSetMode name)) := by
  unfold ibSetMode
  rcases hname with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact vc_set_mode hc rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_STORED) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TABLE) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_DONE) (by decide) hk
  · exact vc_set_mode hc rfl rfl
      (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_BAD) (by decide) hk

theorem IbCore.regs_len {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) : s.regs.length = 15 := by
  rw [hc.regs_eq]; rfl

theorem IbCore.stack_len {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) : s.stack.length = 3 := by
  rw [hc.stack_eq]; rfl

/-- `if (state->last) { BYTEBITS(); state->mode = DONE; break; }`. -/
theorem vc_type_last_if {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hlast1 : sf.last = 1 → ∀ s',
      IbCore ctx strict
        { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
        { sf with mode := MODE_DONE } sv s' →
      s'.os = s.os → k.onBreak s')
    (hlast0 : sf.last = 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ibTypeLastIf := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibTypeLastIf
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_last : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "last" =
      some (12, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_last]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h12 : Int64.ofInt ((0 : Int64).toInt + (12 : Nat)) = 12 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 12 (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 sf.last)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  rw [h12, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  have hl01 : sf.last = 0 ∨ sf.last = 1 := hc.state_at.2.1
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hl1 : sf.last = 1 := by
      rcases hl01 with h0 | h1
      · rw [h0] at hne; exact absurd rfl hne
      · exact h1
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine vc_bytebits hc (fun s1 hc1 _ hos1 => ?_)
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    dsimp only at hos1 ⊢
    rw [vcStmtListGen_cons_mk]
    refine vc_set_mode_named (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hc1
      (fun s2 hc2 hos2 _ => ?_)
    rcases s2 with ⟨regs2, stk2, m2, os2⟩
    dsimp only at hos2 ⊢
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [exitBlock_same_len (hc2.regs_len.trans (mkIbRegs_length ctx rv).symm)
      (hc2.stack_len.trans (ibStkEnv_length ctx).symm)]
    exact hlast1 hl1 _ hc2 (hos2.trans hos1)
  · have hl0 : sf.last = 0 := by
      rcases hl01 with h0 | h1
      · exact h0
      · rw [h1] at heq; exact absurd heq (by intro h; exact h (by change ¬ ((1 : BitVec 32) = 0); decide))
    exact hlast0 hl0

/-! ## 4. `strm->msg = (z_const char *)str;` and `state->last = BITS(1);` -/

private theorem ib_allocAt_roExt (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : al > 0) (hba : base.toNat % al = 0) :
    ROExt m (allocAt m bid hle sz al .ro .global base init hsz hal hba) := by
  refine ⟨by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid),
    fun b hb => allocAt_blocks_ne m bid hle sz al .ro .global base init hsz hal hba
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle)),
    fun b blk hge hs => ?_⟩
  by_cases heq : b = bid
  · subst heq; rw [allocAt_blocks_eq] at hs; injection hs with hblk; subst hblk; exact ⟨rfl, rfl⟩
  · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs

/-- `strm->msg = (z_const char *)str;` (no trailing `break`). -/
theorem vc_set_msg {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict rv sf sv s' →
      s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (ibMsg str)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibMsg
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb 0, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := ib_allocAt_roExt m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  rcases hc1.sb_tc with ⟨_, _, sblk1, hinj1, hsb1, hsp1, hsin1, hsal1⟩; cases hinj1
  have h48 : Int64.ofInt ((0 : Int64).toInt + (48 : Nat)) = 48 := rfl
  rw [h48]
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold sizeofTy sizeofAux; rfl
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 48 (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    have hbnd := inBounds_iff.mp hsin1
    rw [hsz_z] at hbnd
    have h48tn : (48 : Int64).toInt.toNat = 48 := rfl
    rw [inBounds_iff, h48tn, hsz_p]; refine ⟨by decide, by omega⟩
  have hal48 : Mem.isAligned sblk1 48 (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_z] at hsal1; rw [hal_p]
    unfold Mem.isAligned at hsal1 ⊢
    have h0 : (0 : Int64).toInt = 0 := rfl
    have h48i : (48 : Int64).toInt = 48 := rfl
    rw [h0] at hsal1; rw [h48i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal1 ⊢
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  obtain ⟨m2, hwr_msg, _, hmut_msg⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (off := 48) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (48 : Int64).toInt.toNat = 48 := rfl
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (Or.inl (by decide))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  dsimp only
  exact hk _ hc2 rfl

/-- `state->last = BITS(1);` -/
theorem vc_set_last {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict rv { sf with last := rv.hold % 2 } sv s' →
      s'.os = s.os →
      (∀ b, b ≠ ctx.ibw.stBid → s'.mem.blocks b = s.mem.blocks b) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "last") (ibBitsE (.lit 1)))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_last : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "last" =
      some (12, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_last]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hh64 : rv.hold < 2 ^ 64 := by
    have h1 := hc.hold_lt; have h2 := hc.bits_le
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  unfold ibBitsE
  refine vc_bits_expr (n := 1) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 1)
    rfl hh64 (by decide) (by decide) (by simp) (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h12 : Int64.ofInt ((0 : Int64).toInt + (12 : Nat)) = 12 := rfl
  rw [h12]
  have hlt2 : rv.hold % 2 ^ 1 < 2 := by simp; omega
  have hbv : BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat 32 (rv.hold % 2 ^ 1)).toNat : Int) =
      BitVec.ofNat 32 (rv.hold % 2) := by
    change BitVec.ofInt 32 ((BitVec.ofNat 32 (rv.hold % 2 ^ 1)).toNat : Int) = BitVec.ofNat 32 (rv.hold % 2)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.ofInt_natCast, Nat.pow_one]
  erw [hbv]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  obtain ⟨m3, hwr, hrd, hmut⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 12 (.int .i32)
      (.int .i32 (BitVec.ofNat 32 (rv.hold % 2))) (by rw [sizeofTy_int]; decide)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m ctx.ibw.stBid 12 (.int .i32)
    (.int .i32 (BitVec.ofNat 32 (rv.hold % 2))) = some m3 at hwr
  rw [hwr]
  dsimp only
  have hsf3 : IbStateAt ctx m3 { sf with last := rv.hold % 2 } := by
    rcases hc.state_at with ⟨b1, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      r1, _, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have hdisj := fun off ty (hlo : 16 ≤ off) (hhi : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
      state_readVal_disj (m1 := m) hc.ibw_inv hmut off ty hhi (Or.inr hlo)
    have hrd8 := state_readVal_disj (m1 := m) hc.ibw_inv hmut 8 (.int .u32)
      (by rw [sizeofTy_int]; decide) (Or.inl (by rw [sizeofTy_int]; decide))
    exact ⟨b1, Nat.mod_two_eq_zero_or_one _, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      hrd8.trans r1, hrd,
      (hdisj 76 _ (by decide) (by rw [sizeofTy_int]; decide)).trans r3,
      IbRdK.congr (hdisj 108 _ (by decide) (by rw [sizeofTy_int]; decide)) r4,
      IbRdK.congr (hdisj 112 _ (by decide) (by rw [sizeofTy_int]; decide)) r5,
      IbRdK.congr (hdisj 116 _ (by decide) (by rw [sizeofTy_int]; decide)) r6,
      IbRdK.congr (hdisj 120 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r7,
      IbRdK.congr (hdisj 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
      IbRdK.congr (hdisj 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
      IbRdK.congr (hdisj 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
      IbRdK.congr (hdisj 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
      IbRdK.congr (hdisj 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
      IbRdK.congr (hdisj 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
      IbRdK.congr (hdisj 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
      IbRdK.congr (hdisj 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩
  obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
  have hc3 := hc.step_st_mut hmut (Or.inl (by decide)) hsf3
    (hc.win_ok.congr_win (hmut.2.1 _ hwin_ne_st))
  exact hk _ hc3 rfl (fun b hb => hmut.2.1 b hb)

/-! ## 5. Inner `switch (BITS(2))` of `TYPE` -/

/-- Inner `switch (BITS(2))`: arms 0/2/3 are discharged here; arm 1 (`inflate_fixed`) is the
hypothesis `hfixed` (see `vc_type_fixed_arm`). -/
theorem vc_type_inner_switch {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hfixed : rv.hold % 4 = 1 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
        { k with onBreak := k.normal } s ibTypeFixedTgt)
    (hk : ∀ mv s',
      ((mv = MODE_STORED ∧ rv.hold % 4 = 0) ∨ (mv = MODE_TABLE ∧ rv.hold % 4 = 2) ∨
        (mv = MODE_BAD ∧ rv.hold % 4 = 3)) →
      IbCore ctx strict rv { sf with mode := mv } sv s' →
      s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.switchStmt (ibBitsE (.lit 2)) ibTypeInnerBody) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hh64 : rv.hold < 2 ^ 64 := by
    have h1 := hc.hold_lt; have h2 := hc.bits_le
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  refine vcStmtGen_switch_dispatch ?_
  unfold ibBitsE
  refine vc_bits_expr (n := 2) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 2)
    rfl hh64 (by decide) (by decide) (by simp) (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  refine ⟨.u32, ((rv.hold % 4 : Nat) : Int), ?_, ?_⟩
  · have h4 : rv.hold % 2 ^ 2 < 2 ^ 32 := by omega
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 (rv.hold % 2 ^ 2)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
  · have hexit : ∀ (s2 : SymState), s2.regs.length = 15 → s2.stack.length = 3 →
        s2.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length = s2 :=
      fun _ hr hs => exitBlock_same_len hr hs
    have hcase : rv.hold % 4 = 0 ∨ rv.hold % 4 = 1 ∨ rv.hold % 4 = 2 ∨ rv.hold % 4 = 3 := by omega
    rcases hcase with h | h | h | h
    · rw [h, ibInner_tgt0]
      dsimp only
      simp only [ibInnerList, List.drop_succ_cons, List.drop_zero]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      dsimp only
      rw [vcStmtListGen_cons_mk]
      refine vc_set_mode_named (Or.inr (Or.inl ⟨rfl, rfl⟩)) hc (fun s2 hc2 hos2 _ => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
      dsimp only
      rw [hexit _ hc2.regs_len hc2.stack_len]
      exact hk _ _ (Or.inl ⟨rfl, h⟩) hc2 hos2
    · rw [h, ibInner_tgt1]
      exact hfixed h
    · rw [h, ibInner_tgt2]
      dsimp only
      simp only [ibInnerList, List.drop_succ_cons, List.drop_zero]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      dsimp only
      rw [vcStmtListGen_cons_mk]
      refine vc_set_mode_named (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hc (fun s2 hc2 hos2 _ => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
      dsimp only
      rw [hexit _ hc2.regs_len hc2.stack_len]
      exact hk _ _ (Or.inr (Or.inl ⟨rfl, h⟩)) hc2 hos2
    · rw [h, ibInner_tgt3]
      dsimp only
      simp only [ibInnerList, List.drop_succ_cons, List.drop_zero]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
      dsimp only
      rw [vcStmtListGen_cons_mk]
      refine vc_set_msg (by decide) hc (fun s2 hc2 hos2 => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      dsimp only
      rw [vcStmtListGen_singleton_mk]
      refine vc_set_mode_named (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) hc2
        (fun s3 hc3 hos3 _ => ?_)
      dsimp only
      rw [hexit _ hc3.regs_len hc3.stack_len]
      exact hk _ _ (Or.inr (Or.inr ⟨rfl, h⟩)) hc3 (hos3.trans hos2)

/-! ## 6. Sequencing Helper and the `TYPE` Case VC -/

theorem ib_lit_vc {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {v : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : K (.int .i32 (BitVec.ofInt IntKind.i32.bits v)) (.int .i32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.lit v) K := by
  cases s; rw [vcExprR_lit_mk]; exact hK

theorem ib_seq1 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {hd : AnnStmt} {tl : List AnnStmt} (J : SymState → Prop)
    (hno1 : ∀ lbl, AnnStmt.annHasLabel lbl hd = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (h1 : vcStmtGen strict prog cfg contracts baseEnv retTy { k with normal := J } s hd)
    (h2 : ∀ s', J s' → vcStmtListGen strict prog cfg contracts baseEnv retTy k s' tl) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl) := by
  have hno1' : ∀ lbl, AnnStmt.annHasLabelList lbl [hd] = false := fun lbl => by
    simp [AnnStmt.annHasLabelList, hno1 lbl]
  have h1' : vcStmtListGen strict prog cfg contracts baseEnv retTy { k with normal := J } s [hd] := by
    cases s; rw [vcStmtListGen_singleton_mk]; exact h1
  exact vcStmtListGen_append (ss1 := [hd]) (ss2 := tl) hno1' hno2 h1' h2

/-- Obligation for the `case 1:` arm of the inner `TYPE` switch
(`inflate_fixed(state); state->mode = LEN; break;`). -/
def TypeFixedArmVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) (k : ContPost),
    IbCore ctx strict rv sf sv s →
    (∀ sf' s', IbCore ctx strict rv sf' sv s' → sf'.mode = MODE_LEN →
      IbLenTables ctx s'.mem sf' → s'.os = s.os → k.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) { k with onBreak := k.normal } s ibTypeFixedTgt

/-- Post-`TYPE` mode condition. -/
def TypeOutMode (ctx : IbCtx) (m : Mem) (sf : IbFields) : Prop :=
  sf.mode = MODE_STORED ∨ sf.mode = MODE_TABLE ∨ sf.mode = MODE_BAD ∨
    (sf.mode = MODE_LEN ∧ IbLenTables ctx m sf)

/-- The `TYPE` case: from `IbLoopInv` data with `mode = TYPE`, the case body (ending in `break`)
either reaches the loop `break` with `IbLoopInv` at a strictly smaller `ibMeas`, or reaches
`goto inf_leave` (`GotoLeavePost`, via `PULL`). The `inflate_fixed` arm is the hypothesis `hfix`. -/
theorem vc_type_case {ctx : IbCtx} {strict : Bool} {n : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hfix : TypeFixedArmVC ctx strict)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hc : IbCore ctx strict rv sf sv s) (hmode : sf.mode = MODE_TYPE) (hbits : rv.bits < 8)
    (hn : strict = true → n = ibMeas ctx s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s (ibTypeLastIf :: (ibTypeTail ctx strict ++ rest)) := by
  have hn_act : strict = true → n = 1 + infbackProgMeas s.os rv.have_ rv.bits := by
    intro hs
    have hact : isActiveMode sf.mode := by rw [hmode]; decide
    rw [hn hs, hc.ibMeas_eq]; simp only [hact, ↓reduceIte]
  -- final step: from a post-`TYPE` state to `k.onBreak`
  have hfinal : ∀ rv6 sf6 sv6 s6, IbCore ctx strict rv6 sf6 sv6 s6 → TypeOutMode ctx s6.mem sf6 →
      rv6.bits ≤ 7 →
      (strict = true → infbackProgMeas s6.os rv6.have_ (rv6.bits + 3) ≤
        infbackProgMeas s.os rv.have_ rv.bits) →
      k.onBreak s6 := by
    intro rv6 sf6 sv6 s6 hc6 hmode6 hb6 hpm6
    refine hbrk s6 (fun hs => ?_) ⟨rv6, sf6, sv6, hc6, fun _ => rfl, fun _ => by omega, ?_⟩
    · rw [hn_act hs, hc6.ibMeas_eq]
      have hpm := hpm6 hs
      unfold infbackProgMeas at hpm ⊢
      split <;> omega
    · intro hlen
      rcases hmode6 with h | h | h | ⟨_, ht⟩
      · rw [h] at hlen; cases hlen
      · rw [h] at hlen; cases hlen
      · rw [h] at hlen; cases hlen
      · exact ht
  unfold ibTypeTail
  refine ib_seq1 (fun s' => s' = s ∧ sf.last = 0) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_type_last_if hc (fun _ s1 hc1 _ => ?_) (fun hl0 => ⟨rfl, hl0⟩)) ?_
  · -- `last` set: `BYTEBITS(); state->mode = DONE; break;`
    have hna : ¬ isActiveMode MODE_DONE := by decide
    exact hbrk s1 (fun hs => by
        rw [hn_act hs, hc1.ibMeas_eq]; simp only [hna, ↓reduceIte]; omega)
      ⟨_, _, _, hc1, fun _ => rfl, fun hact => absurd hact hna, fun h => by cases h⟩
  rintro s1 ⟨hs1, _⟩
  rw [hs1]
  -- `NEEDBITS(3);`
  refine ib_seq1 (fun s' => ∃ rv1 nx, IbCore ctx strict rv1 sf { sv with next := nx } s' ∧
      3 ≤ rv1.bits ∧ rv1.bits ≤ 10 ∧
      (strict = true → infbackProgMeas s'.os rv1.have_ rv1.bits ≤
        infbackProgMeas s.os rv.have_ rv.bits))
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · refine vc_needbits (e := .lit 3) (nValFn := fun _ => 3) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits 3) hc (Nat.le_of_ble_eq_true rfl) rfl
      (fun rv1 sv1 s1 K _ _ _ _ hK => ib_lit_vc hK) hg ?_
    intro rv' nx' s' hc' hlo hhi _ _ hpm
    exact ⟨rv', nx', hc', hlo, by omega, hpm⟩
  rintro s2 ⟨rv2, nx2, hc2, hlo2, hhi2, hpm2⟩
  -- `state->last = BITS(1);`
  refine ib_seq1 (fun s' => ∃ sv3, IbCore ctx strict rv2 { sf with last := rv2.hold % 2 } sv3 s' ∧
      s'.os = s2.os)
    (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_last hc2 (fun s' hc' hos _ => ⟨_, hc', hos⟩)) ?_
  rintro s3 ⟨sv3, hc3, hos3⟩
  -- `DROPBITS(1);`
  refine ib_seq1 (fun s' => IbCore ctx strict
        { rv2 with hold := rv2.hold / 2 ^ 1, bits := rv2.bits - 1 }
        { sf with last := rv2.hold % 2 } sv3 s' ∧ s'.os = s2.os)
    (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 1) hc3 (by omega)
      (by decide) (fun s0 K _ _ _ _ hK => ib_lit_vc hK)
      (fun s' hc' _ hos => ⟨hc', hos.trans hos3⟩)) ?_
  rintro s4 ⟨hc4, hos4⟩
  -- inner `switch (BITS(2))`
  let rv4 : IbRegs := { rv2 with hold := rv2.hold / 2 ^ 1, bits := rv2.bits - 1 }
  let sf4 : IbFields := { sf with last := rv2.hold % 2 }
  refine ib_seq1 (fun s' => ∃ sf5, IbCore ctx strict rv4 sf5 sv3 s' ∧ TypeOutMode ctx s'.mem sf5 ∧
      s'.os = s2.os)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · refine vc_type_inner_switch hc4
      (fun _ => hfix rv4 sf4 sv3 s4 _ hc4 (fun sf' s' hc' hm' ht' hos' =>
        ⟨sf', hc', Or.inr (Or.inr (Or.inr ⟨hm', ht'⟩)), hos'.trans hos4⟩))
      (fun mv s' hmv hc' hos' => ⟨_, hc', ?_, hos'.trans hos4⟩)
    rcases hmv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  rintro s5 ⟨sf5, hc5, hmode5, hos5⟩
  -- `DROPBITS(2); break;`
  refine ib_seq1 (fun s' => IbCore ctx strict
        { rv4 with hold := rv4.hold / 2 ^ 2, bits := rv4.bits - 2 } sf5 sv3 s' ∧
        s'.os = s2.os ∧ s'.mem = s5.mem)
    (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 2) hc5
      (by dsimp only [rv4]; omega)
      (by decide) (fun s0 K _ _ _ _ hK => ib_lit_vc hK)
      (fun s' hc' hm hos => ⟨hc', hos.trans hos5, hm⟩)) ?_
  rintro s6 ⟨hc6, hos6, hm6⟩
  refine ib_seq1 (fun _ => False) (fun _ => rfl) hrest ?_ (fun _ h => h.elim)
  rcases s6 with ⟨regs6, stk6, m6, os6⟩
  rw [vcStmtGen_breakStmt_mk]
  · refine hfinal _ _ _ _ hc6 (by rw [hm6]; exact hmode5) (by dsimp only [rv4]; omega) ?_
    intro hs
    have := hpm2 hs
    dsimp only at hos6 ⊢
    rw [hos6]
    dsimp only [rv4]
    unfold infbackProgMeas at this ⊢
    omega

/-! ## 7. `inflate_fixed(state)` Post ⇒ `IbCore` -/

theorem ib_u32_of_readNat {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (hn : n < 2 ^ 32)
    (h : (Sem.readVal tags m b off (.int .u32) >>= fun v => match v with
        | .int k bv => if !k.signed then some bv.toNat else if 0 ≤ bv.toInt then some bv.toInt.toNat else none
        | _ => none) = some n) :
    Sem.readVal tags m b off (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)) := by
  cases hr : Sem.readVal tags m b off (.int .u32) with
  | none => rw [hr] at h; cases h
  | some v =>
    rw [hr] at h
    rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _
    all_goals try (simp [bind, Option.bind] at h; done)
    have hik : ik = .u32 := by
      unfold Sem.readVal at hr
      cases hb : m.blocks b with
      | none => simp [hb, bind, Option.bind, CTy.unqual, CTy.intKind?] at hr
      | some blk =>
        dsimp only [CTy.unqual, CTy.intKind?] at hr
        rw [hb] at hr
        cases hal : Mem.isAligned blk off IntKind.u32.align
        · simp [hal, guard, bind, Option.bind] at hr
        · cases hrb : m.readBytes b off IntKind.u32.bytes with
          | none => simp [hal, hrb, guard, bind, Option.bind] at hr
          | some bs =>
            cases hdec : Mem.decodeInt .u32 bs with
            | none => simp [hal, hrb, hdec, guard, bind, Option.bind] at hr
            | some _ =>
              simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, bind, Option.bind, Option.some.injEq] at hr
              injection hr with hik _; exact hik.symm
    subst hik
    simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    congr 2; apply BitVec.eq_of_toNat_eq
    rw [h]; dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Re-establish `IbCore` after `inflate_fixed(state)` from `FrozenInflateFixedPost` facts. -/
theorem IbCore.step_fixed {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {m' : Mem} {lfb dfb : BlockId}
    (hc : IbCore ctx strict rv sf sv s)
    (hlib' : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m' s.os)
    (heff : LocalEffect s.mem m' s.os s.os [] (fun b => b = ctx.ibw.stBid) (fun _ => False) (fun _ => False))
    (hfld : ∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" fld)
    (hlc : readField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" "lencode" = some (.ptr lfb 0))
    (hdc : readField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" "distcode" = some (.ptr dfb 0))
    (hlb : readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" "lenbits" = some 9)
    (hdb : readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" "distbits" = some 5) :
    IbCore ctx strict rv
      { sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := 9, distbits := 5 }
      sv { s with mem := m' } := by
  have hpres : ∀ b, b ≠ ctx.ibw.stBid → (s.mem.blocks b).isSome = true → m'.blocks b = s.mem.blocks b :=
    fun b hne hs => heff.2.2.1 b hs (fun ⟨_, hr, _⟩ => by cases hr) hne id
  obtain ⟨hne_st, hne_win, hwin_ne_st⟩ := ctx.blocks_disj
  obtain ⟨hn_stk, hh_stk, hl_stk⟩ := IbFrame.st_ne_stk ctx
  have hsome_of : ∀ {b} {blk : Block}, s.mem.blocks b = some blk → (s.mem.blocks b).isSome = true :=
    fun hb => by rw [hb]; rfl
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, _⟩; cases hinj
  have hsb_eq : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hpres _ hne_st (hsome_of hsb)
  rcases hc.ibw_inv with ⟨⟨stblk, hstb, hsk, hsp, hssz, hsal⟩, hptr, hwst, hw8, hw15, hwr, hst, hza, hzf, hop,
    hwin, hwb, hws, hwn, hwh, hsane, hdmax⟩
  rcases hwr with ⟨_, _, wblk, hinj, hwb0, hwp, hwin0⟩; cases hinj
  have hwin_eq : m'.blocks ctx.ibw.winBid = s.mem.blocks ctx.ibw.winBid :=
    hpres _ hwin_ne_st (hsome_of hwb0)
  obtain ⟨stblk', hstb', hmeta, _⟩ := heff.2.2.2.1 _ _ hstb (Or.inr rfl) id
  have hrf : ∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readNatField? ctx.prog.tags m' (.ptr ctx.ibw.stBid 0) "inflate_state" fld =
        readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hfld fld hn]
  have hibw' : InflateBackInv ctx.prog.tags m' (.ptr ctx.sb 0) ctx.ibw := by
    refine ⟨⟨stblk', hstb', by rw [hmeta.2.2.2.1]; exact hsk, by rw [hmeta.2.2.1]; exact hsp,
      by rw [hmeta.1]; exact hssz, by rw [hmeta.2.1]; exact hsal⟩, hptr, hwst, hw8, hw15,
      ⟨_, _, wblk, rfl, hwin_eq.trans hwb0, hwp, hwin0⟩,
      (readField?_congr_block _ hsb_eq).trans hst, (readField?_congr_block _ hsb_eq).trans hza,
      (readField?_congr_block _ hsb_eq).trans hzf, ?_, ?_⟩
    · obtain ⟨op, hop1, hop2⟩ := hop
      exact ⟨op, (readField?_congr_block _ hsb_eq).trans hop1, hop2⟩
    · dsimp only at hwin hwb hws hwn hwh hsane hdmax ⊢
      obtain ⟨wh, hwh1, hwh2⟩ := hwh
      exact ⟨(hfld "window" (by decide)).trans hwin, (hrf "wbits" (by decide)).trans hwb,
        (hrf "wsize" (by decide)).trans hws, (hrf "wnext" (by decide)).trans hwn,
        ⟨wh, (hrf "whave" (by decide)).trans hwh1, hwh2⟩,
        (hrf "sane" (by decide)).trans hsane, (hrf "dmax" (by decide)).trans hdmax⟩
  have hfe : ∀ fld (fd : FieldDesc), inflateStateSchema.field? fld = some fd →
      fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat fd.off) fd.ty =
        Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat fd.off) fd.ty := fun fld fd hf hn => by
    have e := hfld fld hn
    rwa [readField?_inflate_state_eq hf, readField?_inflate_state_eq hf] at e
  have hsf' : IbStateAt ctx m'
      { sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := 9, distbits := 5 } := by
    rcases hc.state_at with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have e_mode := hfe "mode" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _) (by decide)
    have e_last := hfe "last" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _) (by decide)
    have e_whave := hfe "whave" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "whave" = some _) (by decide)
    have e_length := hfe "length" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _) (by decide)
    have e_offset := hfe "offset" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "offset" = some _) (by decide)
    have e_extra := hfe "extra" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "extra" = some _) (by decide)
    have e_ncode := hfe "ncode" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "ncode" = some _) (by decide)
    have e_nlen := hfe "nlen" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "nlen" = some _) (by decide)
    have e_ndist := hfe "ndist" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "ndist" = some _) (by decide)
    have e_have := hfe "have" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "have" = some _) (by decide)
    have e_next := hfe "next" _
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _) (by decide)
    have hlc' := hlc
    rw [readField?_inflate_state_eq] at hlc'
    have hdc' := hdc
    rw [readField?_inflate_state_eq] at hdc'
    have hlb' := hlb
    unfold readNatField? at hlb'
    rw [readField?_inflate_state_eq] at hlb'
    have hdb' := hdb
    unfold readNatField? at hdb'
    rw [readField?_inflate_state_eq] at hdb'
    dsimp only at hlc' hdc' hlb' hdb' e_mode e_last e_whave e_length e_offset e_extra e_ncode e_nlen e_ndist e_have e_next
    have e_mode' : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid 8 (.int .u32) =
        Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid 8 (.int .u32) := by
      first
        | exact e_mode
        | simpa [Sem.readVal, CTy.unqual] using e_mode
    have hv1 : ValScalarTyped (.ptr codeConstTy) (.ptr lfb 0) := Or.inr ⟨_, _, rfl⟩
    have hv2 : ValScalarTyped (.ptr codeConstTy) (.ptr dfb 0) := Or.inr ⟨_, _, rfl⟩
    have h9 : (9 : Nat) < 2 ^ 32 := by decide
    have h5 : (5 : Nat) < 2 ^ 32 := by decide
    exact ⟨b1, b2, b3, b4, b5, b6, Nat.le_of_lt h9, Nat.le_of_lt h5, b9, b10, b11, b12, Or.inl hv1,
      Or.inl hv2, t3,
      e_mode'.trans r1, e_last.trans r2, e_whave.trans r3,
      IbRdK.congr e_length r4, IbRdK.congr e_offset r5, IbRdK.congr e_extra r6, fun _ => hlc',
      fun _ => hdc', fun _ => ib_u32_of_readNat h9 hlb', fun _ => ib_u32_of_readNat h5 hdb',
      IbRdK.congr e_ncode r11, IbRdK.congr e_nlen r12, IbRdK.congr e_ndist r13, IbRdK.congr e_have r14, IbRdK.congr e_next r15⟩
  exact {
    regs_eq := hc.regs_eq
    stack_eq := hc.stack_eq
    bud_ok := hc.bud_ok
    frame := hc.frame.step_localEffect hlib' heff (fun b hb => by
      rcases hb with ⟨_, hr, _⟩ | hb
      · cases hr
      · exact Or.inr (Or.inl hb))
    sb_tc := TypedCell.congr_block hsb_eq hc.sb_tc
    ibw_inv := hibw'
    ret_ty := hc.ret_ty
    len_ty := hc.len_ty
    from_ty := hc.from_ty
    copy_ty := hc.copy_ty
    bits_le := hc.bits_le
    hold_lt := hc.hold_lt
    have_lt := hc.have_lt
    state_at := hsf'
    stk_at := hc.stk_at.congr_stk
      (hpres _ (fun h => hn_stk h.symm) (by obtain ⟨⟨nb, hnb, _⟩, _⟩ := hc.stk_at; rw [hnb]; rfl))
      (hpres _ (fun h => hh_stk h.symm) (by obtain ⟨_, _, ⟨⟨hb, hhb, _⟩, _⟩, _⟩ := hc.stk_at; rw [hhb]; rfl))
      (hpres _ (fun h => hl_stk h.symm) (by obtain ⟨_, _, _, ⟨⟨lb, hlb, _⟩, _⟩⟩ := hc.stk_at; rw [hlb]; rfl))
    in_buf := hc.in_buf.congr_blocks (fun ib _ _ hn3 _ _ hs => hpres ib hn3 hs)
    win_ok := hc.win_ok.congr_win hwin_eq }

/-- After `inflate_fixed`: `IbLenTables` for `lencode = lenfix`, `distcode = distfix`. -/
theorem ib_lenTables_fixed {ctx : IbCtx} {m : Mem} {os : OSState} {sf : IbFields}
    {lfb dfb : BlockId} {lfty dfty : CTy}
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os)
    (hwinw : Writable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits))
    (hlf : ctx.gEnv.lookup "lenfix" = some (lfb, lfty))
    (hdf : ctx.gEnv.lookup "distfix" = some (dfb, dfty)) :
    IbLenTables ctx m
      { sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := 9, distbits := 5 } := by
  rcases ctx.h.lenfix_prop with ⟨b1, blk1, hlu1, hm01, hp1, _, hsz1, _⟩
  rcases ctx.h.distfix_prop with ⟨b2, blk2, hlu2, hm02, hp2, _, hsz2, _⟩
  rw [hlf] at hlu1; cases hlu1
  rw [hdf] at hlu2; cases hlu2
  have hmb1 : m.blocks lfb = some blk1 :=
    BaseInv.global_block_eq_of_m0_size_ne ctx.h.base hlib.2.2 hm01 (by omega)
  have hmb2 : m.blocks dfb = some blk2 :=
    BaseInv.global_block_eq_of_m0_size_ne ctx.h.base hlib.2.2 hm02 (by omega)
  rcases hwinw with ⟨_, _, wblk, hinj, hwb, hwp, _⟩; cases hinj
  have hne1 : lfb ≠ ctx.ibw.winBid := fun h => by
    rw [h, hwb] at hmb1; cases hmb1; rw [hp1] at hwp; cases hwp
  have hne2 : dfb ≠ ctx.ibw.winBid := fun h => by
    rw [h, hwb] at hmb2; cases hmb2; rw [hp2] at hwp; cases hwp
  refine ⟨(by decide : (1 : Nat) ≤ 9), (by decide : (9 : Nat) ≤ 10), (by decide : (1 : Nat) ≤ 5),
    (by decide : (5 : Nat) ≤ 8),
    ⟨512, by decide, fun b hb => ?_, Or.inr ⟨lfb, hlf, rfl, rfl⟩,
      prefixCodeTable_of_lenfix ctx.h hlib.2.2 hlf⟩,
    ⟨32, by decide, fun b hb => ?_, Or.inr ⟨dfb, hdf, rfl, rfl⟩,
      prefixCodeTable_of_distfix ctx.h hlib.2.2 hdf⟩⟩
  · simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hne1
  · simp only [PtrBlock, Option.some.injEq] at hb; subst hb; exact hne2

/-! ## 8. `inflate_fixed(state);` Call VC -/

theorem ib_var_fnProto {ctx : IbCtx} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none) (hstk : s.stack.lookup x = none)
    (hng : x ∉ allGlobalVarNames) (hne : x ∉ allEnumConstNames) (hord : x ≠ "order")
    (hproto : ctx.prog.fnProtos x = some (rt, ptys, va))
    (hk : K (.fnPtr x) (.fnPtr rt ptys va) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, ib_baseEnv_lookup_none ctx x hord (ctx.h.base.gEnv_lookup_none x hng),
    ctx.h.base.prog_tags_eq, enumConst_none_of_not_mem hne, hproto]
  exact hk

theorem vc_call_inflate_fixed {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ (lfb dfb : BlockId) (lfty dfty : CTy) s',
      ctx.gEnv.lookup "lenfix" = some (lfb, lfty) →
      ctx.gEnv.lookup "distfix" = some (dfb, dfty) →
      IbCore ctx strict rv
        { sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := 9, distbits := 5 } sv s' →
      LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 s'.mem s'.os →
      s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (.expr (.call (.var "inflate_fixed") [.var "state"])) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "inflate_fixed" =
      some (fnDefSig Zlib.Inftrees.inftreesTU_fn_inflate_fixed) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "inflate_fixed").trans prog0_fnProtos_inflate_fixed
  refine ib_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) ctx.inSpecs_inflate_fixed
  dsimp only [fnDefSig, CTy.unqual]
  rw [hc_lu]
  have hsym : c.sym = "inflate_fixed" := by
    rw [hc_sym]; change ctx.inflateFixed.spec.sym = _; rw [ctx.inflateFixed.sym_eq]; rfl
  have hpt : c.paramTys = Zlib.Inftrees.inftreesTU_fn_inflate_fixed.params.map (·.ty) := by
    rw [hc_ptys]; exact ctx.inflateFixed.paramTys_eq
  refine ⟨hsym, (hc_ret.trans ctx.inflateFixed.retTy_eq).symm, by rw [hpt],
    (hc_var.trans ctx.inflateFixed.variadic_eq).symm, ?_⟩
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  unfold vcCallArgs; rw [vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append]
  have hpt' : c.paramTys = [.ptr (.structTy "inflate_state")] := hpt
  have hvar' : c.variadic = false := hc_var.trans ctx.inflateFixed.variadic_eq
  rw [hpt', hvar']
  have hco : Sem.coerceCallArgs m [.ptr (.structTy "inflate_state")] false
      [(.ptr ctx.ibw.stBid 0, infStatePtrTy.decay)] = some [.ptr ctx.ibw.stBid 0] := by
    simp [CTy.decay, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind]
  rw [hco]
  obtain ⟨stblk, hstb, _, hsperm, hssz, hsal, hsba⟩ := st_block_meta_of_ibw hc.ibw_inv
  have htc : TypedCell ctx.prog.tags m (.ptr ctx.ibw.stBid 0) (.structTy "inflate_state") := by
    have hsz_s : sizeofTy ctx.prog.tags (.structTy "inflate_state") = 8328 :=
      (inflateStateLayoutOK_of_init ctx.h).sizeEq
    have hal_s : alignofTy ctx.prog.tags (.structTy "inflate_state") = 8 :=
      (inflateStateLayoutOK_of_init ctx.h).alignEq
    refine ⟨ctx.ibw.stBid, 0, stblk, rfl, hstb, hsperm, ?_, ?_⟩
    · rw [hsz_s, inBounds_iff]; refine ⟨by decide, ?_⟩
      have h0 : (0 : Int64).toInt.toNat = 0 := rfl
      rw [h0]; omega
    · rw [hal_s]; unfold Mem.isAligned
      have h0 : (0 : Int64).toInt = 0 := rfl
      rw [h0]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by decide, by decide⟩, by omega⟩
  refine ⟨hc_pre m os _ hc.bud_ok ?_, fun rv' m' os' hpo => ?_⟩
  · change ctx.inflateFixed.spec.pre m os [.ptr ctx.ibw.stBid 0]
    rw [ctx.inflateFixed.pre_eq]
    exact ⟨hc.frame.libOk, _, _, _, rfl, rfl, htc⟩
  · rw [hc_post] at hpo
    change ctx.inflateFixed.spec.post m os [.ptr ctx.ibw.stBid 0] rv' m' os' at hpo
    rw [ctx.inflateFixed.post_eq] at hpo
    obtain ⟨⟨_, hos, hlib', p1, b1, o1, hargs1, hp1, _, _, hfld, ⟨lfb, lfty, _, hlf, _, hlc⟩,
      ⟨dfb, dfty, _, hdf, _, hdc⟩, hlb, hdb⟩, p2, b2, o2, hargs2, hp2, heff⟩ := hpo
    simp only [List.cons.injEq, and_true] at hargs1 hargs2
    subst hargs1 hargs2 hos
    cases hp1; cases hp2
    have hc' := IbCore.step_fixed (s := { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os' })
      hc hlib' heff hfld hlc hdc hlb hdb
    exact hk lfb dfb lfty dfty _ hlf hdf hc' hlib' rfl

/-! ## 9. The `case 1:` Arm and the Complete `TYPE` Case -/

theorem vc_type_fixed_arm (ctx : IbCtx) (strict : Bool) : TypeFixedArmVC ctx strict := by
  intro rv sf sv s k hc hk
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibTypeFixedTgt
  simp only [ibInnerList, List.drop_succ_cons, List.drop_zero]
  rw [vcStmtGen_block_cons_mk]
  refine ib_seq1 (fun s' => s' = { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (fun _ => rfl) (fun _ => rfl) (by rw [vcStmtGen_nop_mk]) ?_
  rintro s1 hs1
  rw [hs1]
  refine ib_seq1 (fun s' => ∃ (lfb dfb : BlockId) (lfty dfty : CTy),
      ctx.gEnv.lookup "lenfix" = some (lfb, lfty) ∧ ctx.gEnv.lookup "distfix" = some (dfb, dfty) ∧
      IbCore ctx strict rv
        { sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := 9, distbits := 5 } sv s' ∧
      s'.os = os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_call_inflate_fixed hc (fun lfb dfb lfty dfty s' h1 h2 hc' _ hos =>
      ⟨lfb, dfb, lfty, dfty, h1, h2, hc', hos⟩)) ?_
  rintro s2 ⟨lfb, dfb, lfty, dfty, hlf, hdf, hc2, hos2⟩
  refine ib_seq1 (fun s' => IbCore ctx strict rv
        { ({ sf with lencode := .ptr lfb 0, distcode := .ptr dfb 0, lenbits := 9, distbits := 5 } : IbFields) with mode := MODE_LEN } sv s' ∧ s'.os = os)
    (fun _ => rfl) (fun _ => rfl)
    (vc_set_mode_named (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hc2
      (fun s' hc' hos _ => ⟨hc', hos.trans hos2⟩)) ?_
  rintro s3 ⟨hc3, hos3⟩
  refine ib_seq1 (fun _ => False) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ h => h.elim)
  rcases s3 with ⟨r3, st3, m3, o3⟩
  rw [vcStmtGen_breakStmt_mk]
  dsimp only
  rw [exitBlock_same_len (hc3.regs_len.trans (mkIbRegs_length ctx rv).symm)
    (hc3.stack_len.trans (ibStkEnv_length ctx).symm)]
  exact hk _ _ hc3 rfl
    (ib_lenTables_fixed (sf := { sf with mode := MODE_LEN }) hc3.frame.libOk
      hc3.ibw_inv.2.2.2.2.2.1 hlf hdf) hos3

/-- The complete `TYPE` case (all four inner-switch arms, including `inflate_fixed`). -/
theorem vc_type_case_full {ctx : IbCtx} {strict : Bool} {n : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hc : IbCore ctx strict rv sf sv s) (hmode : sf.mode = MODE_TYPE) (hbits : rv.bits < 8)
    (hn : strict = true → n = ibMeas ctx s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s (ibTypeLastIf :: (ibTypeTail ctx strict ++ rest)) :=
  vc_type_case (vc_type_fixed_arm ctx strict) hrest hc hmode hbits hn hg hbrk

/-- `IbLoopInv` form of the `TYPE` case. -/
theorem vc_type_case_inv {ctx : IbCtx} {strict : Bool} {n : Nat} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TYPE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s (ibTypeLastIf :: (ibTypeTail ctx strict ++ rest)) := by
  obtain ⟨rv, sf, sv, hc, hn, hact, _⟩ := hinv
  have hm : sf.mode = MODE_TYPE := by
    rw [hc.readNat_mode] at hmode; exact Option.some.inj hmode
  exact vc_type_case_full hrest hc hm (hact (by rw [hm]; decide)) hn hg hbrk

/-! ## 10. `STORED` Case: Annotated AST, Bridge, and Header (`BYTEBITS(); NEEDBITS(32);`) -/

def ibPullAnn : AnnStmt :=
  pullAnn .none .none .none .none .none .dec .dec .dec .dec .dec none none none none none

def ibRoomAnn : AnnStmt :=
  roomAnn .none .none .none .dec .dec .dec none none none

/-- `if ((hold & 0xffff) != ((hold >> 16) ^ 0xffff)) { strm->msg = ...; state->mode = BAD; break; }` -/
def ibStoredCheck : AnnStmt :=
  .ifStmt
    (.binary .ne (.paren (.binary .bitAnd (.var "hold") (.lit 65535 .i32 .none .hex)))
      (.paren (.binary .bitXor (.paren (.binary .shr (.var "hold") (.lit 16)))
        (.lit 65535 .i32 .none .hex))))
    (.block [.expr (ibMsg "invalid stored block lengths"), .expr (ibSetMode "BAD"), .breakStmt]) none

def ibStoredInitBitsAnn : AnnStmt :=
  .doWhileLoop
    (.block [.expr (.assign .eq (.var "hold") (.lit 0)), .expr (.assign .eq (.var "bits") (.lit 0))])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- Body of `while (state->length != 0) { ... }`. -/
def ibStoredCopyBody : List AnnStmt :=
  [ .expr (.assign .eq (.var "copy") (.arrow (.var "state") "length")),
    ibPullAnn,
    ibRoomAnn,
    .ifStmt (.binary .gt (.var "copy") (.var "have")) (.expr (.assign .eq (.var "copy") (.var "have"))) none,
    .ifStmt (.binary .gt (.var "copy") (.var "left")) (.expr (.assign .eq (.var "copy") (.var "left"))) none,
    .expr (.call (.var "memcpy") [.var "put", .var "next", .var "copy"]),
    .expr (.assign .subEq (.var "have") (.var "copy")),
    .expr (.assign .addEq (.var "next") (.var "copy")),
    .expr (.assign .subEq (.var "left") (.var "copy")),
    .expr (.assign .addEq (.var "put") (.var "copy")),
    .expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy")) ]

/-- Annotated `STORED` case body after `case STORED:` (ends in `break`); `inv`/`meas` annotate the
copy loop. -/
def ibStoredTail (ctx : IbCtx) (strict : Bool)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  [ ibByteBitsAnn,
    ibNeedAnn ctx strict (fun _ => 32) (.lit 32),
    ibStoredCheck,
    .expr (.assign .eq (.arrow (.var "state") "length")
      (.binary .bitAnd (.cast (.int .u32) (.var "hold")) (.lit 65535 .i32 .none .hex))),
    ibStoredInitBitsAnn,
    .whileLoop (.binary .ne (.arrow (.var "state") "length") (.lit 0)) (.block ibStoredCopyBody) inv meas,
    .expr (ibSetMode "TYPE"),
    .breakStmt ]

theorem ibSwitchList_stored (ctx : IbCtx) (strict : Bool)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (ibSwitchList.drop 8).take 9 =
      .caseStmt 16193 .nop :: AnnStmt.eraseList (ibStoredTail ctx strict inv meas) := rfl

/-- `STORED` header `BYTEBITS(); NEEDBITS(32);` from `IbLoopInv` data (`bits < 8`): afterwards
`32 ≤ bits ≤ 39`, `sf` unchanged, and `infbackProgMeas os' have' bits' ≤ infbackProgMeas os have 0`
(so after `INITBITS` the measure has dropped by at least 32 + the `BYTEBITS` bits). -/
theorem vc_stored_head {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {tl : List AnnStmt}
    (htl : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (hc : IbCore ctx strict rv sf sv s) (hbits : rv.bits < 8)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ rv' nx' s', IbCore ctx strict rv' sf { sv with next := nx' } s' →
      32 ≤ rv'.bits → rv'.bits ≤ 39 →
      rv'.ret = rv.ret ∧ rv'.len = rv.len ∧ rv'.from_ = rv.from_ ∧
        rv'.copy = rv.copy ∧ rv'.left = rv.left ∧ rv'.put = rv.put →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤
        infbackProgMeas s.os rv.have_ 0) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
        ctx.baseEnv (.int .i32) k s' tl) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s
      (ibByteBitsAnn :: ibNeedAnn ctx strict (fun _ => 32) (.lit 32) :: tl) := by
  let rv1 : IbRegs := { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
  refine ib_seq1 (fun s' => IbCore ctx strict rv1 sf sv s' ∧ s'.os = s.os)
    (fun _ => rfl) (fun lbl => htl lbl)
    (vc_bytebits hc (fun s' hc' _ hos => ⟨hc', hos⟩)) ?_
  rintro s1 ⟨hc1, hos1⟩
  have hb1 : rv1.bits = 0 := by dsimp only [rv1]; omega
  refine ib_seq1 (fun s' => ∃ rv' nx', IbCore ctx strict rv' sf { sv with next := nx' } s' ∧
      32 ≤ rv'.bits ∧ rv'.bits ≤ 39 ∧
      (rv'.ret = rv.ret ∧ rv'.len = rv.len ∧ rv'.from_ = rv.from_ ∧
        rv'.copy = rv.copy ∧ rv'.left = rv.left ∧ rv'.put = rv.put) ∧
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤
        infbackProgMeas s.os rv.have_ 0))
    (fun _ => rfl) (fun lbl => htl lbl) ?_ ?_
  · refine vc_needbits (e := .lit 32) (nValFn := fun _ => 32) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits 32) hc1 (Nat.le_of_ble_eq_true rfl) rfl
      (fun rv1 sv1 s1 K _ _ _ _ hK => ib_lit_vc hK) hg ?_
    intro rv' nx' s' hc' hlo hhi heqs _ hpm
    refine ⟨rv', nx', hc', hlo, by omega, heqs, fun hs => ?_⟩
    calc infbackProgMeas s'.os rv'.have_ rv'.bits
        ≤ infbackProgMeas s1.os rv1.have_ rv1.bits := hpm hs
      _ = infbackProgMeas s.os rv.have_ 0 := by rw [hos1, hb1]
  · rintro s2 ⟨rv', nx', hc', hlo, hhi, heqs, hpm⟩
    exact hk rv' nx' s2 hc' hlo hhi heqs hpm

end Zlib.Proof.Infback
