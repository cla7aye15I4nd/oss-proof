import Zlib.Proof.Infback.Modes.Basic

/-!
# `Zlib.Proof.InfbackModesStored` — The `STORED` Case of `inflateBack`

## Hand-off notes

* Mixed callbacks (`PULL` needs `ctx.inSpecs`, `ROOM` needs `ctx.outSpecs`): resolved at the
  semantic `ModeW` level, not by a combined `SafeSpecEnv` (that would need
  `ctx.inSym ≠ ctx.outSym`, which `IbCtx` does not provide). Combinators (§4):
  `wpMode_block_cons` (enter a block whose statements use different specs),
  `wpMode_stmt_cons` (first statement of a block), `wpMode_cons_while` (a `while` as a list head,
  wrapping InfbackCtx's `wpMode_while`), plus InfbackCtx's `wpMode_cons_stmt`. Each statement is a
  `vcStmtGen` VC under its own `contractsFor strict specs`. The same pattern serves `LEN`
  (literal `ROOM` + `*put++`, copy loop).
* `vc_stored_case_W` (§7): the whole `STORED` case body as the switch-target statement list
  `eraseList (ibStoredTail ..) ++ rest` at the `ModeW` level, from `IbLoopInv` + `mode = STORED`:
  `break` ⇒ `kp.onBreak` with `IbLoopInv` at smaller `ibMeas`; `goto inf_leave` ⇒ `GotoLeavePost`.
  Consumed inside `wpMode_forSwitch`'s `hstep` after entering the target block
  `.block (.nop :: ...)` with `wpMode_block_cons` (hd = `.nop`).
  Copy loop: invariant `StoredLoopInv` (`StoredSt`: `IbCore`, mode, `length = L`, `bits = 0`,
  `infbackProgMeas os have 0 ≤ M`), measure `ibLenMeas` (= `state->length`), body
  `stored_copy_body` (§6). Outer measure: after `NEEDBITS(32)`/`INITBITS` it is ≥ 32 below entry.
* `zmemcpy(put, next, copy)` (§8): `vc_stored_memcpy : StoredMemcpyVC ctx strict` (lookup via
  `ctx.inSpecs_memcpy` → `memcpySpec`, `ib_coerce_memcpy` for the `u32 → size_t` argument,
  `MemcpyPre` from `IbInBuf` / window `Writable` / `ib_put_bounds`, post via `BlockWrittenAt` →
  `MemMutRange` → `IbCore.step_win_mut`, window fill `ib_win_fill`). `vc_stored_case_inv` (§9) is
  the obligation-free `STORED` case. Raw bridge: `ibSwitchList_drop9` (target list =
  `eraseList (ibStoredTail ..) ++ ibSwitchList.drop 17`).
* `DONE` / `BAD` / `default` (§10): `vc_ret_goto_W` (`ret = e; goto inf_leave;` before label-free
  raw statements ⇒ `kp.onGoto "inf_leave"` with `GotoLeavePost`); right-hand sides via
  `ib_lit_any_vc` (`Z_STREAM_END`) and `ib_neg_lit_vc` (`Z_DATA_ERROR`, `Z_STREAM_ERROR`; its
  `vcIntUnOp .neg` range side condition should close by `decide` for the concrete literal). Not
  yet instantiated against `ibSwitchList` (the exact literal suffix/raw fields are left implicit).
* `TABLE` should start from the same `ModeW`-level shape: enter the target block with
  `wpMode_block_cons` (hd = `.nop`), then `wpMode_cons_stmt` per statement (`NEEDBITS(14)` via
  `vc_needbits`, field writes in the style of `ib_write_length` / `vc_set_length_hold`, the
  `while (have < ncode)` / zero-fill / code-length loops via `wpMode_cons_while`). Only
  `ctx.inSpecs` is needed until the fall-through into `LEN`, whose literal/copy paths reuse the
  `ROOM` + `memcpy`-free byte-store pattern with `ctx.outSpecs` per statement.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. Small Helpers -/

theorem ib_vcBranch_int {k : IntKind} {bv : BitVec k.bits} {Kt Kf : Prop} (ht : Kt) (hf : Kf) :
    vcBranch (.int k bv) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => ht, fun _ => hf⟩

theorem ib_vcBinary_int {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {K : Val → CTy → Prop}
    (h : (vcIntBinOp op k1 bv1 k2 bv2).1 ∧
      K (vcIntBinOp op k1 bv1 k2 bv2).2.1 (vcIntBinOp op k1 bv1 k2 bv2).2.2) :
    vcBinary cfg tags m op (.int k1 bv1) (.int k1) (.int k2 bv2) (.int k2) K := h

theorem ib_mask16 (h : Nat) :
    (BitVec.ofNat 32 h &&& BitVec.ofNat 32 65535) = BitVec.ofNat 32 (h % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (65535 : Nat) % 2 ^ 32 = 2 ^ 16 - 1 := by decide
  rw [e1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32)]
  have h1 : h % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have h2 : (2 : Nat) ^ 16 < 2 ^ 32 := by decide
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 h2)]

/-! ## 2. Stored-Length Check -/

/-- `if ((hold & 0xffff) != ((hold >> 16) ^ 0xffff)) { strm->msg = ...; state->mode = BAD; break; }`.
Safety does not depend on the outcome, so both arms are handled without computing it. -/
theorem vc_stored_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hbad : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os →
      k.onBreak s')
    (hok : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ibStoredCheck := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibStoredCheck
  have hlu_h : (mkIbRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine ib_vcBinary_int ⟨trivial, ?_⟩
  try dsimp only
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine ib_vcBinary_int ⟨⟨by decide, by decide⟩, ?_⟩
  try dsimp only
  rw [vcExprR_lit_mk]
  refine ib_vcBinary_int ⟨trivial, ?_⟩
  refine ib_vcBinary_int ⟨trivial, ?_⟩
  try dsimp only
  refine ib_vcBranch_int ?_ hok
  rw [vcStmtGen_block_cons_mk]
  refine vcStmtList_bad_msg (by decide) hc (fun s' hc' hos hr hs => ?_)
  try dsimp only
  rw [exitBlock_same_len (by rw [hr]) (by rw [hs])]
  exact hbad s' hc' hos

/-! ## 3. `state->length = (unsigned)hold & 0xffff;` and `INITBITS();` -/

theorem IbStateAt.set_length {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 108 112)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with length := L } := by
  rcases hsf with ⟨b1, b2, b3, _, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, _, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 108) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 112 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1, b2, b3, Nat.le_of_lt hL, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    fun _ => hrd,
    IbRdK.congr (hhi 112 _ (by decide) (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hhi 116 _ (by decide) (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hhi 120 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hhi 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hhi 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hhi 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

/-- Write a `u32` value `L` to `state->length` and rebuild `IbCore`. -/
theorem ib_write_length {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {regs : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {L : Nat}
    (hc : IbCore ctx strict rv sf sv ⟨regs, stk, m, os⟩) (hL : L < 2 ^ 32) :
    ∃ m3, Sem.writeVal m ctx.ibw.stBid 108 (.int .u32) (.int .u32 (BitVec.ofNat 32 L)) = some m3 ∧
      IbCore ctx strict rv { sf with length := L } sv ⟨regs, stk, m3, os⟩ ∧
      (∀ b, b ≠ ctx.ibw.stBid → m3.blocks b = m.blocks b) := by
  obtain ⟨m3, hwr, hrd, hmut⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 108 (.int .u32)
      (.int .u32 (BitVec.ofNat 32 L)) (by rw [sizeofTy_int]; decide)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut
  have hsf3 := IbStateAt.set_length hc.ibw_inv hc.state_at hmut hrd hL
  obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
  have hc3 := hc.step_st_mut hmut (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))) hsf3
    (hc.win_ok.congr_win (hmut.2.1 _ hwin_ne_st))
  exact ⟨m3, hwr, hc3, fun b hb => hmut.2.1 b hb⟩

/-- `(unsigned)hold & 0xffff` -/
theorem ib_hold_mask_expr {ctx : IbCtx} {contracts : ContractEnv}
    {rv : IbRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIbRegs ctx rv)
    (hh64 : rv.hold < 2 ^ 64)
    (hmv_hold : "hold" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ 16))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.binary .bitAnd (.cast (.int .u32) (.var "hold")) (.lit 65535 .i32 .none .hex)) K := by
  have hlu_h : s.regs.lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := by
    rw [hregs]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hlu_h
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, hmv_hold, Val.noConfusion, ?_⟩
  unfold vcCast vcPureCast?
  have hv_hold : valIntNum .u64 (BitVec.ofNat IntKind.u64.bits rv.hold) = (rv.hold : Int) := by
    change ((BitVec.ofNat 64 rv.hold).toNat : Int) = (rv.hold : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  rw [hv_hold]
  dsimp only [Sem.ofIntCast]
  rw [BitVec.ofInt_natCast]
  rw [vcExprR_lit_mk]
  have hL : Sem.ofIntCast .i32 65535 = .int .i32 (BitVec.ofInt IntKind.i32.bits 65535) := rfl
  rw [hL, vcBinary_bitAnd_u32_i32]
  refine ⟨trivial, ?_⟩
  have hc65 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 65535).toInt =
      BitVec.ofNat 32 65535 := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 65535).toInt = BitVec.ofNat 32 65535; decide
  rw [hc65]
  have hm := ib_mask16 rv.hold
  change K (.int .u32 (BitVec.ofNat 32 rv.hold &&& BitVec.ofNat 32 65535)) (.int .u32) _ mv mh
  rw [hm]
  exact hK

/-- `state->length = (unsigned)hold & 0xffff;` -/
theorem vc_set_length_hold {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict rv { sf with length := rv.hold % 2 ^ 16 } sv s' →
      s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "length")
        (.binary .bitAnd (.cast (.int .u32) (.var "hold")) (.lit 65535 .i32 .none .hex)))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hh64 : rv.hold < 2 ^ 64 := by
    have h1 := hc.hold_lt; have h2 := hc.bits_le
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  refine ib_hold_mask_expr rfl hh64 (by simp) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = 108 := rfl
  rw [h108]
  have hL : rv.hold % 2 ^ 16 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  obtain ⟨m3, hwr, hc3, _⟩ := ib_write_length hc hL
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk _ hc3 rfl

/-- `INITBITS();` in the `STORED` case. -/
theorem vc_stored_initbits {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict { rv with hold := 0, bits := 0 } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ibStoredInitBitsAnn :=
  vc_initbits hc hk

/-! ## 4. Mixed-Spec `ModeW` Combinators

`PULL` (`ctx.inSpecs`, `in` callback) and `ROOM` (`ctx.outSpecs`, `out` callback) cannot share one
`vcStmtGen` contract environment: no contract-monotonicity lemma exists, and a combined
`SafeSpecEnv` would need `ctx.inSym ≠ ctx.outSym`, which `IbCtx` does not provide (adding it would
strengthen the callback assumptions). Instead the `STORED` copy loop is assembled at the semantic
`ModeW` level: `wpMode_while` for the loop, `wpMode_block_cons` for its body block, and
`wpMode_stmt_cons` / `wpMode_cons_stmt` per statement, each with its own `SafeSpecEnv`. -/

/-- Enter `{ hd; t1; ts }` at the `ModeW` level (the inner statements may use different specs). -/
theorem wpMode_block_cons {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hd t1 : CStmt) (ts : List CStmt)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hin : ContOKGen prog cfg W baseEnv Q retTy (cur :: outer)
        { normal := fun s' => kp.normal (s'.exitBlock s.regs.length s.stack.length)
          onBreak := fun s' => kp.onBreak (s'.exitBlock s.regs.length s.stack.length)
          onContinue := fun s' => kp.onContinue (s'.exitBlock s.regs.length s.stack.length)
          onReturn := kp.onReturn
          onGoto := fun lbl s' => kp.onGoto lbl (s'.exitBlock s.regs.length s.stack.length) }
        (.blockEnd env blks k) →
      Refines prog.tags baseEnv [] (cur :: outer) s env [] m →
      W Q (.running (.stmt hd) env [] m s.os (.stmts (t1 :: ts) (.blockEnd env blks k)))) :
    W Q (.running (.stmt (.block (hd :: t1 :: ts))) env blks m s.os k) := by
  refine hm.rules.of_det_state
    (by unfold Sem.stepDet; simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
  exact hin (ContOKGen.blockEnd (hrules := hm.rules) hr hk) hr.enter_block

/-- Run one annotated statement `s1` (under its own `specs`) in front of raw statements `cs2`. -/
theorem wpMode_stmt_cons {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (s1 : AnnStmt) (cs2 : List CStmt) (P : SymState → Prop)
    (hnolbl : ∀ lbl e b rk, Sem.findInStmts lbl e b rk cs2 = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc1 : vcStmtGen strict prog cfg (contractsFor strict specs) baseEnv retTy
      { kp with normal := P } s s1)
    (hrest : ∀ cur1 s' env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer s' env1 blks1 m1 →
      P s' →
      W Q (.running (.stmt .nop) env1 blks1 m1 s'.os (.stmts cs2 k))) :
    W Q (.running (.stmt s1.erase) env blks m s.os (.stmts cs2 k)) := by
  have hkRest : ContOKGen prog cfg W baseEnv Q retTy outer
      { kp with normal := P } (.stmts cs2 k) :=
    hk.stmts_prepend cs2 P kp.onGoto hrest (fun lbl cur1 s' env1 blks1 m1 hr1 hg => by
      unfold Sem.gotoInCont
      rw [hnolbl lbl env1 blks1 k]
      exact hk.onGoto lbl cur1 s' env1 blks1 m1 hr1 hg)
  exact vcStmtGen_mode_sound hm specs hkRest hr hvc1

/-- `while (c) body` as the head of a statement list, with mixed specs inside `body`. -/
theorem wpMode_cons_while {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (c : CExpr) (body : CStmt) (cs2 : List CStmt) (P : SymState → Prop)
    (Inv : Nat → SymState → Prop) (BodyPre : Nat → SymState → Prop) (meas : SymState → Nat)
    (hnolbl_body : ∀ lbl e b rk, Sem.findInStmt lbl e b body rk = none)
    (hnolbl : ∀ lbl e b rk, Sem.findInStmts lbl e b rk cs2 = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hinit : if strict then Inv (meas s) s else Inv 0 s)
    (hcond : ∀ n s1, (if strict then Inv n s1 else n = 0 ∧ Inv 0 s1) →
      vcExprR prog cfg (fun _ => none) baseEnv s1 [] [] c fun vc _ s2 _ _ =>
        vcBranch vc (BodyPre n s2) (P s2))
    (hbody : ∀ {W' : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog cfg ext strict W' →
      ∀ n kpB cur2 s2 env2 blks2 m2,
        kpB.normal = (fun s3 => if strict then meas s3 < n ∧ Inv (meas s3) s3 else Inv 0 s3) →
        kpB.onBreak = P →
        kpB.onReturn = kp.onReturn →
        kpB.onGoto = kp.onGoto →
        ContOKGen prog cfg W' baseEnv Q retTy outer kpB
          (.loop (some c) none body false (.stmts cs2 k)) →
        Refines prog.tags baseEnv cur2 outer s2 env2 blks2 m2 →
        BodyPre n s2 →
        W' Q (.running (.stmt body) env2 blks2 m2 s2.os
          (.loop (some c) none body false (.stmts cs2 k))))
    (hrest : ∀ cur1 s' env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer s' env1 blks1 m1 →
      P s' →
      W Q (.running (.stmt .nop) env1 blks1 m1 s'.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (.whileStmt c body :: cs2) k)) := by
  refine hm.rules.of_det_state rfl ?_
  have hkRest : ContOKGen prog cfg W baseEnv Q retTy outer
      { kp with normal := P } (.stmts cs2 k) :=
    hk.stmts_prepend cs2 P kp.onGoto hrest (fun lbl cur1 s' env1 blks1 m1 hr1 hg => by
      unfold Sem.gotoInCont
      rw [hnolbl lbl env1 blks1 k]
      exact hk.onGoto lbl cur1 s' env1 blks1 m1 hr1 hg)
  exact wpMode_while hm c body Inv BodyPre meas hnolbl_body hkRest hr hinit hcond
    (fun hm' n kpB cur2 s2 env2 blks2 m2 h1 h2 h3 h4 hkB hr2 hpre =>
      hbody hm' n kpB cur2 s2 env2 blks2 m2 h1 h2 h3 h4 hkB hr2 hpre)

/-! ## 5. Copy-Loop Statements -/

theorem vcBinary_gt_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .gt (bv1.toNat : Int) (bv2.toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb1 : (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat = bv1.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat = bv2.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .gt ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb1, hb2]

theorem vcBinary_ne_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .ne (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .ne
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

/-- `state->length` read. -/
theorem ib_read_length {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.length < 2 ^ 32) (hmv : "state" ∉ mv) (hmh : mh = [])
    (hK : K (.int .u32 (BitVec.ofNat 32 sf.length)) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") "length") K := by
  subst hmh
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = 108 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 108 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hkn
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  rw [h108, hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK⟩

/-- `copy = state->length;` -/
theorem vc_copy_eq_length {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.length < 2 ^ 32)
    (hk : ∀ s',
      IbCore ctx strict { rv with copy := .int .u32 (BitVec.ofNat 32 sf.length) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") (.arrow (.var "state") "length"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine ib_read_length hc hkn (by simp) rfl ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat 32 sf.length)) (.int .u32) =
      mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 sf.length) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

/-- Loop condition `state->length != 0`. -/
theorem vc_length_ne0 {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {Kt Kf : SymState → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.length < 2 ^ 32)
    (hT : sf.length ≠ 0 → Kt s) (hF : sf.length = 0 → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.binary .ne (.arrow (.var "state") "length") (.lit 0)) fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  have hL : sf.length < 2 ^ 32 := hkn
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine ib_read_length hc hkn (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_ne_u32_i32]
  refine ⟨trivial, ?_⟩
  have h0_tn : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  have hL_tn : (BitVec.ofNat IntKind.u32.bits sf.length).toNat = sf.length := by
    change (BitVec.ofNat 32 sf.length).toNat = sf.length
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  erw [h0_tn, hL_tn]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · intro hz; revert hne; simp [Sem.cmpOrd, hz, IntKind.bits]
  · refine Classical.byContradiction fun hz => ?_
    apply heq; simp [Sem.cmpOrd, hz, IntKind.bits]

/-- `if (copy > x) copy = x;` for a `u32` register `x` (`have` or `left`). -/
theorem vc_copy_min {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {x : String} {xv c : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hlu : (mkIbRegs ctx rv).lookup x = some (.int .u32 (BitVec.ofNat IntKind.u32.bits xv), .int .u32))
    (hx32 : xv < 2 ^ 32)
    (hk : ∀ s',
      IbCore ctx strict { rv with copy := .int .u32 (BitVec.ofNat 32 (min c xv)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .gt (.var "copy") (.var x)) (.expr (.assign .eq (.var "copy") (.var x))) none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some]
  rw [hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits c).toNat = c := by
    change (BitVec.ofNat 32 c).toNat = c; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have e2 : (BitVec.ofNat IntKind.u32.bits xv).toNat = xv := by
    change (BitVec.ofNat 32 xv).toNat = xv; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hlt : xv < c := by
      refine Classical.byContradiction fun hcon => ?_
      have hng : ¬ ((c : Int) > (xv : Int)) := by omega
      apply hgt; simp [Sem.cmpOrd, hng]
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_cp, vcDiscardAssignVarCont_some,
      vcExprR_var_mk, hlu, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    refine ⟨by simp, rfl, ?_⟩
    rw [hlu_cp, vcDiscardAssignStepCont_some]
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    erw [vcCast_u32_id]
    refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
    subst hbv1
    have hmin : min c xv = xv := by omega
    have hset : (mkIbRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat IntKind.u32.bits xv)) (.int .u32) =
        mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min c xv)) } := by
      rw [hmin]; rfl
    rw [hset]
    exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
      hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl
  · have hle' : c ≤ xv := by
      refine Classical.byContradiction fun hcon => ?_
      have hg : ((c : Int) > (xv : Int)) := by omega
      apply hle; simp [Sem.cmpOrd, hg, IntKind.bits]
    have hmin : min c xv = c := by omega
    have hrv : ({ rv with copy := .int .u32 (BitVec.ofNat 32 (min c xv)) } : IbRegs) = rv := by
      rw [hmin, ← hcopy]
    exact hk _ (by rw [hrv]; exact hc) rfl rfl

theorem ib_bv_sub {x c : Nat} (hle : c ≤ x) (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x - BitVec.ofNat 32 c = BitVec.ofNat 32 (x - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hc : c < 2 ^ 32 := Nat.lt_of_le_of_lt hle hx
  have hxc : x - c < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxc]
  have he : 2 ^ 32 - c + x = (x - c) + 2 ^ 32 := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hxc]

/-- `copy` register read. -/
theorem ib_var_copy_expr {ctx : IbCtx} {contracts : ContractEnv}
    {rv : IbRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {c : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIbRegs ctx rv) (hmv : "copy" ∉ mv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hK : K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.var "copy") K := by
  have hlu : s.regs.lookup "copy" = some (.int .u32 (BitVec.ofNat 32 c), .int .u32) := by
    rw [hregs, ← hcopy]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  exact ⟨by decide, hmv, Val.noConfusion, hK⟩

/-- `x -= copy;` for a `u32` register `x` (`have` or `left`); the invariant is rebuilt by the
caller (it is temporarily broken until the matching pointer update). -/
theorem vc_reg_sub_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv rv' : IbRegs} {s : SymState} {k : ContPost} {x : String} {xv c : Nat}
    (hregs : s.regs = mkIbRegs ctx rv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ xv) (hx32 : xv < 2 ^ 32)

    (hlu : (mkIbRegs ctx rv).lookup x = some (.int .u32 (BitVec.ofNat IntKind.u32.bits xv), .int .u32))
    (hset : (mkIbRegs ctx rv).set x (.int .u32 (BitVec.ofNat 32 (xv - c))) (.int .u32) =
      mkIbRegs ctx rv')
    (hk : k.normal { s with regs := mkIbRegs ctx rv' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.var x) (.var "copy"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hk
  subst hregs
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu, vcDiscardAssignVarCont_some]
  refine ib_var_copy_expr rfl (by simp) hcopy ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hsub := ib_bv_sub hle hx32
  change k.normal ⟨(mkIbRegs ctx rv).set x (.int .u32 (BitVec.ofNat 32 xv - BitVec.ofNat 32 c))
    (.int .u32), stk, m, os⟩
  rw [hsub, hset]
  exact hk

/-- `state->length -= copy;` -/
theorem vc_length_sub_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.length < 2 ^ 32)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ sf.length)
    (hk : ∀ s',
      IbCore ctx strict rv { sf with length := sf.length - c } sv s' →
      s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy"))) := by
  have hL : sf.length < 2 ^ 32 := hkn
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine ib_var_copy_expr rfl (by simp) hcopy ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = 108 := rfl
  rw [h108]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 108 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hkn
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  erw [vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hsub := ib_bv_sub hle hL
  erw [hsub]
  have hL' : sf.length - c < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hL
  obtain ⟨m3, hwr, hc3, _⟩ := ib_write_length hc hL'
  rw [hwr]
  exact hk _ hc3 rfl

/-- `next += copy;` (stack cell `next`); `have` has already been decremented in the registers. -/
theorem vc_next_add_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hle : c ≤ rv.have_) (hpos : 0 < c)
    (hk : ∀ nx' s',
      IbCore ctx strict { rv with have_ := rv.have_ - c } sf { sv with next := nx' } s' →
      s'.os = s.os →
      (∀ b, b ≠ ctx.nextBid → s'.mem.blocks b = s.mem.blocks b) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { s with regs := mkIbRegs ctx { rv with have_ := rv.have_ - c } }
      (.expr (.assign .addEq (.var "next") (.var "copy"))) := by
  have hc32 : c < 2 ^ 32 := Nat.lt_of_le_of_lt hle hc.have_lt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  dsimp only
  let rv1 : IbRegs := { rv with have_ := rv.have_ - c }
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_nx : (mkIbRegs ctx rv1).lookup "next" = none := rfl
  have hlu_nx_s : ctx.stkEnv.lookup "next" = some (ctx.nextBid, u8ConstPtrTy) := rfl
  rw [hlu_nx, vcDiscardAssignVarCont_none, vcExprL_var_mk, hlu_nx]
  refine ⟨rfl, ?_⟩
  rw [hlu_nx_s]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hcopy1 : rv1.copy = .int .u32 (BitVec.ofNat 32 c) := hcopy
  refine ib_var_copy_expr (rv := rv1) rfl (by simp) hcopy1 ?_
  rcases hc.in_buf.2 with hbad0 | ⟨_, ib, io, hnx_eq,
    ⟨_, _, iblk, hinj_i, hiblk, hin_i, hcon_i⟩, hne_win, hne_sb, hne_st, hnot_stk, hnot_uw⟩
  · omega
  cases hinj_i
  obtain ⟨⟨nblk1, hnb1, hnsz1, hnal1, hnperm1, hnkind1, hnba1⟩, hrd_nx1, hhere1, hlast1⟩ := hc.stk_at
  dsimp only at hrd_nx1 hnx_eq
  rw [hnx_eq] at hrd_nx1
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨nblk1, hnb1⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrd_nx1]
  try dsimp only
  have hbs_i : BufSlice m ib io rv.have_ := ⟨iblk, hiblk, hin_i, hcon_i⟩
  have hadv := BufSlice.advance (cfg := zlibPointerConfig) (tags := ctx.prog.tags) hbs_i hle
    (el := .const_ (.int .u8)) rfl
  obtain ⟨h0, hbnd⟩ := inBounds_iff.mp hin_i
  erw [vcBinary_ptr_add_u32 (el := .const_ (.int .u8)) rfl rfl rfl hiblk h0 (by omega) hc32]
  let nx' : Val := .ptr ib (Int64.ofInt (io.toInt + c))
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  have hsz_nx : sizeofTy ctx.prog.tags u8ConstPtrTy = 8 := sizeofTy_ptr _ _
  have hal_nx : alignofTy ctx.prog.tags u8ConstPtrTy = 8 := by unfold alignofTy alignofAux; rfl
  have hin_nb : Mem.inBounds nblk1 0 (sizeofTy ctx.prog.tags u8ConstPtrTy) = true := by
    rw [inBounds_iff, hsz_nx, hnsz1]; decide
  have hal_nb : Mem.isAligned nblk1 0 (alignofTy ctx.prog.tags u8ConstPtrTy) = true := by
    unfold Mem.isAligned; rw [hal_nx]
    have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  obtain ⟨m2, hwr_nx2, hrd_nx2, hmut_nx2⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m) (off := 0) (ty := u8ConstPtrTy)
      (v := nx') hnb1 hnperm1 hin_nb hal_nb rfl (Or.inr ⟨_, _, rfl⟩)
  have hwr_nx2' : Sem.writeVal m ctx.nextBid 0 u8ConstPtrTy nx' = some m2 := hwr_nx2
  rw [hwr_nx2']
  have hib_ne_nx : ctx.nextBid ≠ ib := fun h => hnot_stk (h ▸ by simp [IbCtx.stkBlks])
  have hiblk2 : m2.blocks ib = some iblk := (hmut_nx2.2.1 ib hib_ne_nx.symm).trans hiblk
  obtain ⟨hn_ne_h, hn_ne_l, _⟩ := ctx.hstk_nd
  obtain ⟨nblk2, hnb2, hmeta2, _⟩ := hmut_nx2.2.2 nblk1 hnb1
  have hsv2 : IbStkAt ctx m2 { sv with next := nx' } :=
    ⟨⟨nblk2, hnb2, hmeta2.1.trans hnsz1, hmeta2.2.1.trans hnal1,
      hmeta2.2.2.1.trans hnperm1, hmeta2.2.2.2.1.trans hnkind1,
      by rw [hmeta2.2.2.2.2]; exact hnba1⟩,
     hrd_nx2,
     hhere1.congr_block (hmut_nx2.2.1 _ hn_ne_h.symm),
     hlast1.congr_block (hmut_nx2.2.1 _ hn_ne_l.symm)⟩
  have hin2 : IbInBuf ctx m2 rv1.have_ nx' := by
    refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
    by_cases hz : rv.have_ - c = 0
    · exact Or.inl hz
    · refine Or.inr ⟨Nat.pos_of_ne_zero hz, ib, Int64.ofInt (io.toInt + c), rfl, ?_,
        hne_win, hne_sb, hne_st, hnot_stk, hnot_uw⟩
      rcases hadv.2 with ⟨_, hib1, hin_adv, hcon_adv⟩
      rw [hiblk] at hib1; cases hib1
      exact ⟨ib, Int64.ofInt (io.toInt + c), iblk, rfl, hiblk2, hin_adv, hcon_adv⟩
  have hc4 := hc.step_stk_mut rv1 (by simp [IbCtx.stkBlks]) hmut_nx2 hsv2 hin2
      hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le hc.hold_lt
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc.have_lt) hc.win_ok
  exact hk _ _ hc4 rfl (fun b hb => hmut_nx2.2.1 b hb)

/-- `put += copy;` (register `put`). -/
theorem vc_put_add_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {s : SymState} {k : ContPost} {c : Nat} {b : BlockId} {off : Int64} {blk : Block}
    (hregs : s.regs = mkIbRegs ctx rv)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hput : rv.put = .ptr b off) (hb : s.mem.blocks b = some blk) (h0 : 0 ≤ off.toInt)
    (hkb : off.toInt.toNat + c ≤ blk.size)
    (hk : k.normal { s with regs := mkIbRegs ctx { rv with put := .ptr b (Int64.ofInt (off.toInt + c)) } }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.var "put") (.var "copy"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hb hk
  subst hregs
  have hlu_put : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_put, vcDiscardAssignVarCont_some]
  refine ib_var_copy_expr rfl (by simp) hcopy ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_put, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  rw [hput]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  erw [vcBinary_ptr_add_u32 (el := .int .u8) rfl rfl rfl hb h0 hkb hc32]
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off2 hoff2 => ?_⟩
  subst hoff2
  exact hk

/-- Window cursor advance for `left -= copy; put += copy;` after the window bytes were filled. -/
theorem IbWin.advance {ctx : IbCtx} {m : Mem} {whave left c : Nat} {put : Val}
    (hwin : IbWin ctx m whave left put)
    (hwinw : Writable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits))
    (hle : c ≤ left)
    (hrd' : Readable m (.ptr ctx.ibw.winBid ctx.ibw.winOff)
      (if whave = 0 then 2 ^ ctx.ibw.wbits - left + c else 2 ^ ctx.ibw.wbits)) :
    IbWin ctx m whave (left - c)
      (.ptr ctx.ibw.winBid
        (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt + c))) := by
  obtain ⟨hwh, hl, _, _⟩ := hwin
  rcases hwinw with ⟨_, _, wblk, hinj, _, _, hin⟩
  cases hinj
  obtain ⟨h0, hbnd⟩ := inBounds_iff.mp hin
  have hsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  refine ⟨hwh, by omega, ?_, ?_⟩
  · have hti : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt =
        ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [hti]
    congr 2
    omega
  · by_cases hw : whave = 0
    · simp only [hw, ↓reduceIte] at hrd' ⊢
      have he : 2 ^ ctx.ibw.wbits - (left - c) = 2 ^ ctx.ibw.wbits - left + c := by omega
      rw [he]; exact hrd'
    · simp only [hw, ↓reduceIte] at hrd' ⊢
      exact hrd'

/-! ## 6. The Copy-Loop Body at the `ModeW` Level -/

/-- Common `STORED` loop facts: core invariant, mode, `length = L`, `bits = 0`, outer measure. -/
def StoredSt (ctx : IbCtx) (strict : Bool) (M L : Nat)
    (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) : Prop :=
  IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_STORED ∧ sf.length = L ∧ L < 2 ^ 32 ∧ rv.bits = 0 ∧
    (strict = true → infbackProgMeas s.os rv.have_ 0 ≤ M)

/-- Obligation for `zmemcpy(put, next, copy);` (left open; see the hand-off notes). -/
def StoredMemcpyVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) (k : ContPost) (c : Nat),
    IbCore ctx strict rv sf sv s → rv.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c →
    c ≤ rv.have_ → c ≤ rv.left →
    (∀ s', IbCore ctx strict rv sf sv s' → s'.os = s.os →
      Readable s'.mem (.ptr ctx.ibw.winBid ctx.ibw.winOff)
        (if sf.whave = 0 then 2 ^ ctx.ibw.wbits - rv.left + c else 2 ^ ctx.ibw.wbits) →
      k.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (.expr (.call (.var "memcpy") [.var "put", .var "next", .var "copy"]))

theorem ib_readable_congr {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : Readable m1 (.ptr b off) len) (heq : m2.blocks b = m1.blocks b) :
    Readable m2 (.ptr b off) len := by
  rcases h with ⟨b', off', blk, hp, hb, hin, hby⟩
  cases hp
  exact ⟨b, off, blk, rfl, heq.trans hb, hin, hby⟩

theorem ib_put_bounds {ctx : IbCtx} {m : Mem} {whave left c : Nat} {put : Val}
    (hwin : IbWin ctx m whave left put)
    (hwinw : Writable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits))
    (hle : c ≤ left) :
    ∃ wblk, put = .ptr ctx.ibw.winBid
        (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))) ∧
      m.blocks ctx.ibw.winBid = some wblk ∧
      0 ≤ (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt ∧
      (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt.toNat + c ≤
        wblk.size := by
  obtain ⟨_, hl, hput, _⟩ := hwin
  rcases hwinw with ⟨_, _, wblk, hinj, hwb, _, hin⟩
  cases hinj
  obtain ⟨h0, hbnd⟩ := inBounds_iff.mp hin
  have hsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hti : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt =
      ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat) :=
    int64_ofInt_toInt (by omega) (by omega)
  refine ⟨wblk, hput, hwb, by rw [hti]; omega, by rw [hti]; omega⟩

theorem stored_copy_body {ctx : IbCtx} {strict : Bool} (hmc : StoredMemcpyVC ctx strict)
    {W' : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm' : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W')
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kpB : ContPost} {K : Cont}
    {cur2 : FrameScope} {s2 : SymState} {env2 : Env} {blks2 : List BlockId} {m2 : Mem}
    {M L : Nat} {rv0 : IbRegs} {sf0 : IbFields} {sv0 : IbStkVals}
    (hkB : ContOKGen ctx.prog zlibPointerConfig W' ctx.baseEnv Q (.int .i32) outer kpB K)
    (hr2 : Refines ctx.prog.tags ctx.baseEnv cur2 outer s2 env2 blks2 m2)
    (hst : StoredSt ctx strict M L rv0 sf0 sv0 s2) (hL0 : L ≠ 0)
    (hnorm : ∀ rv sf sv s3 L', StoredSt ctx strict M L' rv sf sv s3 → L' < L → kpB.normal s3)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kpB.onGoto "inf_leave" s_g) :
    W' Q (.running (.stmt (AnnStmt.block ibStoredCopyBody).erase) env2 blks2 m2 s2.os K) := by
  obtain ⟨hc0, hmode0, hlen0, hkn0, hbits0, hmeas0⟩ := hst
  have hrl : s2.regs.length = 15 := hc0.regs_len
  have hsl : s2.stack.length = 3 := hc0.stack_len
  have hex : ∀ s' : SymState, s'.regs.length = 15 → s'.stack.length = 3 →
      s'.exitBlock s2.regs.length s2.stack.length = s' := fun s' h1 h2 =>
    exitBlock_same_len (h1.trans hrl.symm) (h2.trans hsl.symm)
  have hgB : ∀ s_g, GotoLeavePost ctx strict s_g →
      kpB.onGoto "inf_leave" (s_g.exitBlock s2.regs.length s2.stack.length) := by
    rintro s_g ⟨rv, sf, sv, r, hr, hcg⟩
    rw [hex _ hcg.regs_len hcg.stack_len]
    exact hg _ ⟨rv, sf, sv, r, hr, hcg⟩
  have hL32 : sf0.length < 2 ^ 32 := hlen0 ▸ hkn0
  change W' Q (.running (.stmt (.block (AnnStmt.eraseList ibStoredCopyBody))) env2 blks2 m2 s2.os K)
  refine wpMode_block_cons hm' _ _ _ hkB hr2 (fun hkBlk hrE => ?_)
  -- 1. `copy = state->length;`
  let rv1 : IbRegs := { rv0 with copy := .int .u32 (BitVec.ofNat 32 sf0.length) }
  refine wpMode_stmt_cons hm' ctx.inSpecs
    (.expr (.assign .eq (.var "copy") (.arrow (.var "state") "length"))) _
    (fun s' => IbCore ctx strict rv1 sf0 sv0 s' ∧ s'.os = s2.os)
    (fun _ _ _ _ => rfl) hkBlk hrE
    (vc_copy_eq_length hc0 hL32 (fun s' hc' _ hos => ⟨hc', hos⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hc1, hos1⟩
  -- 2. `PULL();`
  refine wpMode_cons_stmt hm' ctx.inSpecs ibPullAnn _
    (fun s' => ∃ hv nx, 0 < hv ∧ IbCore ctx strict { rv1 with have_ := hv } sf0 { sv0 with next := nx } s' ∧
      (strict = true → infbackProgMeas s'.os hv 0 ≤ M))
    (fun _ _ _ _ => rfl) hkBlk hr1
    (vc_pull hc1 hgB (fun hv' nx' s' hpos hc' _ hmeas => ⟨hv', nx', hpos, hc', fun hs => by
      have h1 := hmeas hs
      have h2 := hmeas0 hs
      have hb1 : rv1.bits = 0 := hbits0
      have hh1 : rv1.have_ = rv0.have_ := rfl
      rw [hb1, hh1, hos1] at h1
      omega⟩)) ?_
  rintro cur3 s3 env3 blks3 m3 hr3 ⟨hv, nx, hpos, hc3, hmeas3⟩
  -- 3. `ROOM();`
  let rv2 : IbRegs := { rv1 with have_ := hv }
  refine wpMode_cons_stmt hm' ctx.outSpecs ibRoomAnn _
    (fun s' => ∃ lf pt wh, 1 ≤ lf ∧
      IbCore ctx strict { rv2 with left := lf, put := pt } { sf0 with whave := wh } { sv0 with next := nx } s' ∧
      (strict = true → infbackProgMeas s'.os hv 0 ≤ M))
    (fun _ _ _ _ => rfl) hkBlk hr3
    (vc_room hc3 hgB (fun lf pt wh s' hl1 _ hc' hbud _ => ⟨lf, pt, wh, hl1, hc', fun hs => by
      have h1 := hmeas3 hs
      unfold infbackProgMeas at h1 ⊢
      rw [hbud]; exact h1⟩)) ?_
  rintro cur4 s4 env4 blks4 m4 hr4 ⟨lf, pt, wh, hlf, hc4, hmeas4⟩
  -- 4. `if (copy > have) copy = have;`
  let rv3 : IbRegs := { rv2 with left := lf, put := pt }
  let sf3 : IbFields := { sf0 with whave := wh }
  let sv3 : IbStkVals := { sv0 with next := nx }
  have hhv32 : hv < 2 ^ 32 := hc4.have_lt
  refine wpMode_cons_stmt hm' ctx.inSpecs
    (.ifStmt (.binary .gt (.var "copy") (.var "have")) (.expr (.assign .eq (.var "copy") (.var "have"))) none) _
    (fun s' => IbCore ctx strict { rv3 with copy := .int .u32 (BitVec.ofNat 32 (min sf0.length hv)) } sf3 sv3 s' ∧
      s'.os = s4.os)
    (fun _ _ _ _ => rfl) hkBlk hr4
    (vc_copy_min (x := "have") (xv := hv) (c := sf0.length) hc4 rfl hL32 rfl hhv32
      (fun s' hc' _ hos => ⟨hc', hos⟩)) ?_
  rintro cur5 s5 env5 blks5 m5 hr5 ⟨hc5, hos5⟩
  -- 5. `if (copy > left) copy = left;`
  let c1 := min sf0.length hv
  let rv4 : IbRegs := { rv3 with copy := .int .u32 (BitVec.ofNat 32 c1) }
  have hlf32 : lf < 2 ^ 32 := by
    have h1 := hc5.win_ok.2.1
    have h2 := hc5.ibw_inv.2.2.2.2.1
    have : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) h2
    have h3 : (2 : Nat) ^ 15 < 2 ^ 32 := by decide
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt this h3)
  have hc1_32 : c1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hL32
  refine wpMode_cons_stmt hm' ctx.inSpecs
    (.ifStmt (.binary .gt (.var "copy") (.var "left")) (.expr (.assign .eq (.var "copy") (.var "left"))) none) _
    (fun s' => IbCore ctx strict { rv4 with copy := .int .u32 (BitVec.ofNat 32 (min c1 lf)) } sf3 sv3 s' ∧
      s'.os = s4.os)
    (fun _ _ _ _ => rfl) hkBlk hr5
    (vc_copy_min (x := "left") (xv := lf) (c := c1) hc5 rfl hc1_32 rfl hlf32
      (fun s' hc' _ hos => ⟨hc', hos.trans hos5⟩)) ?_
  rintro cur6 s6 env6 blks6 m6 hr6 ⟨hc6, hos6⟩
  -- 6. `zmemcpy(put, next, copy);`
  let c2 := min c1 lf
  let rv5 : IbRegs := { rv4 with copy := .int .u32 (BitVec.ofNat 32 c2) }
  have hc2_pos : 0 < c2 := by
    have : 0 < sf0.length := Nat.pos_of_ne_zero (by rw [hlen0]; exact hL0)
    simp only [c2, c1]; omega
  have hc2_hv : c2 ≤ hv := by simp only [c2, c1]; omega
  have hc2_lf : c2 ≤ lf := by simp only [c2]; omega
  have hc2_L : c2 ≤ sf0.length := by simp only [c2, c1]; omega
  have hc2_32 : c2 < 2 ^ 32 := Nat.lt_of_le_of_lt hc2_hv hhv32
  refine wpMode_cons_stmt hm' ctx.inSpecs
    (.expr (.call (.var "memcpy") [.var "put", .var "next", .var "copy"])) _
    (fun s' => IbCore ctx strict rv5 sf3 sv3 s' ∧ s'.os = s4.os ∧
      Readable s'.mem (.ptr ctx.ibw.winBid ctx.ibw.winOff)
        (if wh = 0 then 2 ^ ctx.ibw.wbits - lf + c2 else 2 ^ ctx.ibw.wbits))
    (fun _ _ _ _ => rfl) hkBlk hr6
    (hmc rv5 sf3 sv3 s6 _ c2 hc6 rfl hc2_pos hc2_hv hc2_lf
      (fun s' hc' hos hrd => ⟨hc', hos.trans hos6, hrd⟩)) ?_
  rintro cur7 s7 env7 blks7 m7 hr7 ⟨hc7, hos7, hrd7⟩
  -- 7. `have -= copy;`
  let rv6 : IbRegs := { rv5 with have_ := hv - c2 }
  refine wpMode_cons_stmt hm' ctx.inSpecs (.expr (.assign .subEq (.var "have") (.var "copy"))) _
    (fun s' => s' = { s7 with regs := mkIbRegs ctx rv6 })
    (fun _ _ _ _ => rfl) hkBlk hr7
    (vc_reg_sub_copy (rv := rv5) (rv' := rv6) (xv := hv) (c := c2) hc7.regs_eq rfl hc2_hv hhv32
      rfl rfl rfl) ?_
  rintro cur8 s8 env8 blks8 m8 hr8 hs8
  subst hs8
  -- 8. `next += copy;`
  refine wpMode_cons_stmt hm' ctx.inSpecs (.expr (.assign .addEq (.var "next") (.var "copy"))) _
    (fun s' => ∃ nx', IbCore ctx strict rv6 sf3 { sv3 with next := nx' } s' ∧ s'.os = s4.os ∧
      Readable s'.mem (.ptr ctx.ibw.winBid ctx.ibw.winOff)
        (if wh = 0 then 2 ^ ctx.ibw.wbits - lf + c2 else 2 ^ ctx.ibw.wbits))
    (fun _ _ _ _ => rfl) hkBlk hr8
    (vc_next_add_copy (c := c2) hc7 rfl hc2_hv hc2_pos (fun nx' s' hc' hos hpres =>
      ⟨nx', hc', hos.trans hos7, ib_readable_congr hrd7
        (hpres _ (IbFrame.win_ne_stk ctx).1)⟩)) ?_
  rintro cur9 s9 env9 blks9 m9 hr9 ⟨nx', hc9, hos9, hrd9⟩
  -- 9. `left -= copy;`
  let rv7 : IbRegs := { rv6 with left := lf - c2 }
  refine wpMode_cons_stmt hm' ctx.inSpecs (.expr (.assign .subEq (.var "left") (.var "copy"))) _
    (fun s' => s' = { s9 with regs := mkIbRegs ctx rv7 })
    (fun _ _ _ _ => rfl) hkBlk hr9
    (vc_reg_sub_copy (rv := rv6) (rv' := rv7) (xv := lf) (c := c2) hc9.regs_eq rfl hc2_lf hlf32
      rfl rfl rfl) ?_
  rintro cur10 s10 env10 blks10 m10 hr10 hs10
  subst hs10
  -- 10. `put += copy;`
  have hwinw := hc9.ibw_inv.2.2.2.2.2.1
  obtain ⟨wblk, hpt, hwb, h0w, hkbw⟩ := ib_put_bounds (c := c2) hc9.win_ok hwinw hc2_lf
  let pt' : Val := .ptr ctx.ibw.winBid
    (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - lf : Nat))).toInt + c2))
  let rv8 : IbRegs := { rv7 with put := pt' }
  have hwin8 : IbWin ctx s9.mem sf3.whave rv8.left rv8.put :=
    IbWin.advance hc9.win_ok hwinw hc2_lf hrd9
  have hc10 : IbCore ctx strict rv8 sf3 { sv3 with next := nx' } { s9 with regs := mkIbRegs ctx rv8 } :=
    hc9.with_regs rv8 hc9.ret_ty hc9.len_ty hc9.from_ty hc9.copy_ty hc9.bits_le hc9.hold_lt
      hc9.have_lt hc9.in_buf hwin8
  refine wpMode_cons_stmt hm' ctx.inSpecs (.expr (.assign .addEq (.var "put") (.var "copy"))) _
    (fun s' => s' = { s9 with regs := mkIbRegs ctx rv8 })
    (fun _ _ _ _ => rfl) hkBlk hr10
    (vc_put_add_copy (rv := rv7) (c := c2) rfl rfl hc2_32 hpt hwb h0w hkbw rfl) ?_
  rintro cur11 s11 env11 blks11 m11 hr11 hs11
  subst hs11
  -- 11. `state->length -= copy;`
  refine wpMode_cons_stmt hm' ctx.inSpecs (.expr (.assign .subEq (.arrow (.var "state") "length") (.var "copy"))) []
    (fun s' => IbCore ctx strict rv8 { sf3 with length := sf3.length - c2 } { sv3 with next := nx' } s' ∧
      s'.os = s4.os)
    (fun _ _ _ _ => rfl) hkBlk hr11
    (vc_length_sub_copy (c := c2) hc10 hL32 rfl hc2_L (fun s' hc' hos => ⟨hc', hos.trans hos9⟩)) ?_
  rintro cur12 s12 env12 blks12 m12 hr12 ⟨hc12, hos12⟩
  refine (ContOKGen.stmts_nil (hrules := hm'.rules) hkBlk).normal cur12 s12 env12 blks12 m12 hr12 ?_
  show kpB.normal (s12.exitBlock s2.regs.length s2.stack.length)
  rw [hex _ hc12.regs_len hc12.stack_len]
  refine hnorm _ _ _ _ (L - c2) ⟨hc12, hmode0, ?_, by omega, hbits0, fun hs => ?_⟩ (by omega)
  · show sf0.length - c2 = L - c2
    rw [hlen0]
  · have h4 := hmeas4 hs
    rw [hos12]
    show infbackProgMeas s4.os (hv - c2) 0 ≤ M
    unfold infbackProgMeas at h4 ⊢
    omega

/-! ## 7. The Complete `STORED` Case at the `ModeW` Level -/

theorem IbCore.readNat_length {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.length < 2 ^ 32) :
    readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "length" =
      some sf.length := by
  unfold readNatField?
  rw [readField?_inflate_state_eq]
  dsimp only
  have h108 : Int64.ofNat 108 = (108 : Int64) := rfl
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid 108 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hkn
  rw [h108, hrd]
  simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
  dsimp only [IntKind.bits]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkn]

theorem ib_meas_bits (os : OSState) (h b : Nat) :
    infbackProgMeas os h b = infbackProgMeas os h 0 + b := by
  unfold infbackProgMeas; omega

/-- Copy-loop measure: the current `state->length`. -/
noncomputable def ibLenMeas (ctx : IbCtx) (s : SymState) : Nat :=
  (readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "length").getD 0

/-- Copy-loop invariant. -/
def StoredLoopInv (ctx : IbCtx) (strict : Bool) (M : Nat) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv L, StoredSt ctx strict M L rv sf sv s ∧ (strict = true → n = L)

theorem ib_nolbl_append {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none) :
    ∀ (ys : List AnnStmt), (∀ lbl, AnnStmt.annHasLabelList lbl ys = false) →
      ∀ lbl e b rk, Sem.findInStmts lbl e b rk (AnnStmt.eraseList ys ++ rest) = none
  | [], _ => hrest
  | y :: ys, h => fun lbl e b rk => by
      have h1 := h lbl
      simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h1
      have ih := ib_nolbl_append hrest ys (fun l => by
        have h2 := h l
        simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h2
        exact h2.2) lbl e b rk
      show Sem.findInStmts lbl e b rk (y.erase :: (AnnStmt.eraseList ys ++ rest)) = none
      simp only [Sem.findInStmts, AnnStmt.annHasLabel_erase_none h1.1, ih]

/-- The `STORED` case body (after the `case STORED:` label), as the statement list of the switch
target block: from `IbLoopInv` with `mode = STORED`, every `break` reaches `kp.onBreak` with
`IbLoopInv` at a strictly smaller `ibMeas`, and every `goto inf_leave` carries `GotoLeavePost`.
The `memcpy` call is the hypothesis `hmc`. -/
theorem vc_stored_case_W {ctx : IbCtx} {strict : Bool} (hmc : StoredMemcpyVC ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_STORED)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (AnnStmt.eraseList (ibStoredTail ctx strict inv meas) ++ rest) k)) := by
  obtain ⟨rv, sf, sv, hc, hn, hact, _⟩ := hinv
  have hm0 : sf.mode = MODE_STORED := by
    rw [hc.readNat_mode] at hmode; exact Option.some.inj hmode
  have hbits : rv.bits < 8 := hact (by rw [hm0]; decide)
  have hn_act : strict = true → n = 1 + infbackProgMeas s.os rv.have_ rv.bits := by
    intro hs
    have ha : isActiveMode sf.mode := by rw [hm0]; decide
    rw [hn hs, hc.ibMeas_eq]; simp only [ha, ↓reduceIte]
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  -- `BYTEBITS();`
  let rv1 : IbRegs := { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
  refine wpMode_cons_stmt hm ctx.inSpecs ibByteBitsAnn _
    (fun s' => IbCore ctx strict rv1 sf sv s' ∧ s'.os = s.os)
    (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 1) (fun _ => rfl)) hk hr (vc_bytebits hc (fun s' hc' _ hos => ⟨hc', hos⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hc1, hos1⟩
  have hb1 : rv1.bits = 0 := by dsimp only [rv1]; omega
  -- `NEEDBITS(32);`
  refine wpMode_cons_stmt hm ctx.inSpecs (ibNeedAnn ctx strict (fun _ => 32) (.lit 32)) _
    (fun s' => ∃ rv' nx', IbCore ctx strict rv' sf { sv with next := nx' } s' ∧
      32 ≤ rv'.bits ∧
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ infbackProgMeas s.os rv.have_ 0))
    (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 2) (fun _ => rfl)) hk hr1
    (vc_needbits (e := .lit 32) (nValFn := fun _ => 32) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits 32) hc1 (Nat.le_of_ble_eq_true rfl) rfl
      (fun rv1 sv1 s1 K _ _ _ _ hK => ib_lit_vc hK) hg
      (fun rv' nx' s' hc' hlo _ _ _ hpm => ⟨rv', nx', hc', hlo, fun hs => by
        have h := hpm hs
        rw [hos1, hb1] at h
        exact h⟩)) ?_
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨rv2, nx2, hc2, hlo2, hpm2⟩
  -- stored-length check
  refine wpMode_cons_stmt hm ctx.inSpecs ibStoredCheck _ (fun s' => s' = s2)
    (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 3) (fun _ => rfl)) hk hr2 (vc_stored_check hc2 (fun s' hc' _ => hbrk s'
      (fun hs => by
        have hna : ¬ isActiveMode MODE_BAD := by decide
        rw [hn_act hs, hc'.ibMeas_eq]; simp only [hna, ↓reduceIte]; omega)
      ⟨_, _, _, hc', fun _ => rfl, fun hact => absurd hact hnaB, fun h => by cases h⟩) rfl) ?_
  rintro cur3 s3 env3 blks3 m3 hr3 hs3
  subst hs3
  -- `state->length = (unsigned)hold & 0xffff;`
  let sf4 : IbFields := { sf with length := rv2.hold % 2 ^ 16 }
  refine wpMode_cons_stmt hm ctx.inSpecs
    (.expr (.assign .eq (.arrow (.var "state") "length")
      (.binary .bitAnd (.cast (.int .u32) (.var "hold")) (.lit 65535 .i32 .none .hex)))) _
    (fun s' => IbCore ctx strict rv2 sf4 { sv with next := nx2 } s' ∧ s'.os = s3.os)
    (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 4) (fun _ => rfl)) hk hr3 (vc_set_length_hold hc2 (fun s' hc' hos => ⟨hc', hos⟩)) ?_
  rintro cur4 s4 env4 blks4 m4 hr4 ⟨hc4, hos4⟩
  -- `INITBITS();`
  let rv5 : IbRegs := { rv2 with hold := 0, bits := 0 }
  refine wpMode_cons_stmt hm ctx.inSpecs ibStoredInitBitsAnn _
    (fun s' => IbCore ctx strict rv5 sf4 { sv with next := nx2 } s' ∧ s'.os = s3.os)
    (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 5) (fun _ => rfl)) hk hr4 (vc_stored_initbits hc4 (fun s' hc' _ hos => ⟨hc', hos.trans hos4⟩)) ?_
  rintro cur5 s5 env5 blks5 m5 hr5 ⟨hc5, hos5⟩
  -- copy loop
  let M := infbackProgMeas s5.os rv2.have_ 0
  have hst5 : StoredSt ctx strict M sf4.length rv5 sf4 { sv with next := nx2 } s5 :=
    ⟨hc5, hm0, rfl, Nat.lt_trans (Nat.mod_lt rv2.hold (by decide : 2 ^ 16 > 0)) (by decide : 2 ^ 16 < 2 ^ 32), rfl, fun _ => Nat.le_refl _⟩
  have hM : strict = true → 1 + M < n := by
    intro hs
    have h1 := hpm2 hs
    have e1 := ib_meas_bits s3.os rv2.have_ rv2.bits
    have e2 := ib_meas_bits s.os rv.have_ rv.bits
    have hMe : M = infbackProgMeas s3.os rv2.have_ 0 := by
      show infbackProgMeas s5.os rv2.have_ 0 = _
      rw [hos5]
    rw [hn_act hs, hMe]
    omega
  let Pexit : SymState → Prop := fun s' => ∃ rv' sf' sv', StoredSt ctx strict M 0 rv' sf' sv' s'
  refine wpMode_cons_while hm (.binary .ne (.arrow (.var "state") "length") (.lit 0))
    (AnnStmt.block ibStoredCopyBody).erase _ Pexit
    (StoredLoopInv ctx strict M)
    (fun n' s' => ∃ rv' sf' sv' L, StoredSt ctx strict M L rv' sf' sv' s' ∧ L ≠ 0 ∧
      (strict = true → n' = L))
    (ibLenMeas ctx)
    (fun lbl e b rk => AnnStmt.annHasLabel_erase_none rfl e b rk)
    (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 6) (fun _ => rfl)) hk hr5 ?_ ?_ ?_ ?_
  · -- init
    have hmeas5 : ibLenMeas ctx s5 = sf4.length := by
      unfold ibLenMeas; rw [hc5.readNat_length hst5.2.2.2.1]; rfl
    cases strict
    · exact ⟨_, _, _, _, hst5, fun h => Bool.noConfusion h⟩
    · exact ⟨_, _, _, _, hst5, fun _ => hmeas5⟩
  · -- condition
    intro n' s' hinv'
    have hinv'' : StoredLoopInv ctx strict M n' s' := by
      cases strict
      · rw [hinv'.1]; exact hinv'.2
      · exact hinv'
    obtain ⟨rv', sf', sv', L, ⟨hc', hmo', hlen', hkn', hb', hme'⟩, hnL⟩ := hinv''
    refine vc_length_ne0 hc' (hlen' ▸ hkn') (fun hne => ⟨rv', sf', sv', L, ⟨hc', hmo', hlen', hkn', hb', hme'⟩,
      by rw [← hlen']; exact hne, hnL⟩) (fun heq => ⟨rv', sf', sv', ⟨hc', hmo', heq, by decide, hb', hme'⟩⟩)
  · -- body
    intro W' hm' n' kpB cur6 s6 env6 blks6 m6 hnorm _ _ hgB hkB hr6 hpre
    obtain ⟨rv6, sf6, sv6, L, hst6, hL0, hnL⟩ := hpre
    refine stored_copy_body hmc hm' hkB hr6 hst6 hL0 ?_ ?_
    · intro rv7 sf7 sv7 s7 L' hst7 hlt
      rw [hnorm]
      have hmeas7 : ibLenMeas ctx s7 = L' := by
        unfold ibLenMeas; rw [hst7.1.readNat_length (hst7.2.2.1 ▸ hst7.2.2.2.1), hst7.2.2.1]; rfl
      cases strict
      · exact ⟨_, _, _, _, hst7, fun h => Bool.noConfusion h⟩
      · refine ⟨by rw [hmeas7, hnL rfl]; exact hlt, ⟨_, _, _, _, hst7, fun _ => hmeas7⟩⟩
    · intro s_g hgl
      rw [hgB]
      exact hg s_g hgl
  · -- after the loop: `state->mode = TYPE; break;`
    rintro cur7 s7 env7 blks7 m7 hr7 ⟨rv7, sf7, sv7, hc7, hmo7, hlen7, _, hb7, hme7⟩
    refine wpMode_cons_stmt hm ctx.inSpecs (.expr (ibSetMode "TYPE")) _
      (fun s' => IbCore ctx strict rv7 { sf7 with mode := MODE_TYPE } sv7 s' ∧ s'.os = s7.os)
      (ib_nolbl_append hrest ((ibStoredTail ctx strict inv meas).drop 7) (fun _ => rfl)) hk hr7
      (vc_set_mode_named (Or.inl ⟨rfl, rfl⟩) hc7 (fun s' hc' hos _ => ⟨hc', hos⟩)) ?_
    rintro cur8 s8 env8 blks8 m8 hr8 ⟨hc8, hos8⟩
    refine wpMode_cons_stmt hm ctx.inSpecs .breakStmt _ (fun _ => False)
      hrest hk hr8 ?_ (fun _ _ _ _ _ _ h => h.elim)
    rcases s8 with ⟨r8, st8, mm8, o8⟩
    rw [vcStmtGen_breakStmt_mk]
    have hact8 : isActiveMode MODE_TYPE := by decide
    refine hbrk _ (fun hs => ?_) ⟨rv7, _, sv7, hc8, fun _ => rfl, fun _ => by rw [hb7]; decide,
      fun h => by cases h⟩
    rw [hc8.ibMeas_eq]
    simp only [hact8, ↓reduceIte]
    have h1 := hme7 hs
    have h2 := hM hs
    dsimp only at hos8
    rw [hos8, hb7]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 1) h2

/-! ## 8. The `zmemcpy(put, next, copy)` VC -/

/-- Window bytes after `memcpy` of `c` initialized input bytes at the window cursor. -/
theorem ib_win_fill {ctx : IbCtx} {m m' : Mem} {whave left c : Nat} {put : Val}
    {wblk wblk' iblk : Block} {io : Int64} {bytes : List MemByte}
    (hwin : IbWin ctx m whave left put)
    (hwinw : Writable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) (2 ^ ctx.ibw.wbits))
    (hwb : m.blocks ctx.ibw.winBid = some wblk) (hwb' : m'.blocks ctx.ibw.winBid = some wblk')
    (hwa : BlockWrittenAt wblk wblk'
      (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))) bytes)
    (hbytes : bytes = (List.range c).map fun i => iblk.bytes (io.toInt.toNat + i))
    (hcon : ∀ i < c, ∃ byte, iblk.bytes (io.toInt.toNat + i) = .byte byte)
    (hle : c ≤ left) :
    Readable m' (.ptr ctx.ibw.winBid ctx.ibw.winOff)
      (if whave = 0 then 2 ^ ctx.ibw.wbits - left + c else 2 ^ ctx.ibw.wbits) := by
  obtain ⟨_, hl, _, hrd⟩ := hwin
  rcases hwinw with ⟨_, _, wblk0, hinj, hwb0, _, hin⟩
  cases hinj
  rw [hwb] at hwb0; cases hwb0
  obtain ⟨h0, hbnd⟩ := inBounds_iff.mp hin
  have hsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hoff : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - left : Nat))).toInt.toNat =
      ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left) := by
    rw [int64_ofInt_toInt (by omega) (by omega)]; omega
  rcases hrd with ⟨_, _, wblk1, hinj1, hwb1, _, hby1⟩
  cases hinj1
  rw [hwb] at hwb1; cases hwb1
  have hlen : bytes.length = c := by rw [hbytes]; simp
  refine ⟨_, _, wblk', rfl, hwb', ?_, ?_⟩
  · rw [hwa.inBounds]
    refine inBounds_mono hin ?_
    by_cases hw : whave = 0 <;> simp only [hw, ↓reduceIte] <;> omega
  · intro i hi
    have hi2 := hwa.2 (ctx.ibw.winOff.toInt.toNat + i)
    rw [hoff, hlen] at hi2
    by_cases hin_w : 2 ^ ctx.ibw.wbits - left ≤ i ∧ i < 2 ^ ctx.ibw.wbits - left + c
    · have hc1 : ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left) ≤ ctx.ibw.winOff.toInt.toNat + i ∧
          ctx.ibw.winOff.toInt.toNat + i < ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left) + c := by
        omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)] at hi2
      have hidx : ctx.ibw.winOff.toInt.toNat + i - (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left)) =
          i - (2 ^ ctx.ibw.wbits - left) := by omega
      rw [hidx, hbytes] at hi2
      have hj : i - (2 ^ ctx.ibw.wbits - left) < c := by omega
      obtain ⟨byte, hbyte⟩ := hcon _ hj
      refine ⟨byte, ?_⟩
      rw [hi2]
      simp [hj]
      exact hbyte
    · have hc1 : ¬ (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left) ≤ ctx.ibw.winOff.toInt.toNat + i ∧
          ctx.ibw.winOff.toInt.toNat + i < ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - left) + c) := by
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)] at hi2
      rw [hi2]
      apply hby1
      by_cases hw : whave = 0 <;> simp only [hw, ↓reduceIte] at hi ⊢ <;> omega

theorem ib_readable_mono {m : Mem} {p : Val} {len len' : Nat}
    (h : Readable m p len) (hle : len' ≤ len) : Readable m p len' := by
  rcases h with ⟨b, off, blk, hp, hb, hin, hby⟩
  exact ⟨b, off, blk, hp, hb, inBounds_mono hin hle, fun i hi => hby i (by omega)⟩

theorem ib_coerce_memcpy {m : Mem} {bd bs : BlockId} {od os_ : Int64} {c : Nat} (hc32 : c < 2 ^ 32) :
    Sem.coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [(.ptr bd od, CTy.decay (.ptr (.int .u8))), (.ptr bs os_, CTy.decay u8ConstPtrTy),
        (.int .u32 (BitVec.ofNat 32 c), CTy.decay (.int .u32))] =
      some [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 c)] := by
  have hn : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, CTy.decay, bind,
    Option.bind, Sem.ofIntCast, IntKind.signed]
  change Val.int IntKind.u64 (BitVec.ofNat 64 (BitVec.ofNat 32 c).toNat) = Val.int IntKind.u64 (BitVec.ofNat 64 c)
  rw [hn]

/-- `zmemcpy(put, next, copy);` -/
theorem vc_stored_memcpy (ctx : IbCtx) (strict : Bool) : StoredMemcpyVC ctx strict := by
  intro rv sf sv s k c hc hcopy hpos hle_h hle_l hk
  have hc32 : c < 2 ^ 32 := Nat.lt_of_le_of_lt hle_h hc.have_lt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rcases hc.in_buf.2 with hbad0 | ⟨_, ib, io, hnx_eq,
    ⟨_, _, iblk, hinj_i, hiblk, hin_i, hcon_i⟩, hne_win, _, _, _⟩
  · omega
  cases hinj_i
  obtain ⟨⟨nblk1, hnb1, _, _, _, _, _⟩, hrd_nx1, _, _⟩ := hc.stk_at
  dsimp only at hrd_nx1 hnx_eq
  rw [hnx_eq] at hrd_nx1
  have hwinw := hc.ibw_inv.2.2.2.2.2.1
  obtain ⟨wblk, hpt, hwb, h0w, hkbw⟩ := ib_put_bounds (c := c) hc.win_ok hwinw hle_l
  have hwperm : wblk.perm = .rw := by
    rcases hwinw with ⟨_, _, wblk0, hinj, hwb0, hp, _⟩
    cases hinj; rw [hwb] at hwb0; cases hwb0; exact hp
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "memcpy" =
      some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .int .u64], false) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "memcpy").trans prog0_fnProtos_memcpy
  refine ib_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  have hext_mc : ∀ args m os out, zlibExt ctx.userExt "memcpy" args m os out ↔
      Libc.ExtStep "memcpy" args m os out := by
    intro args m os out
    dsimp [zlibExt]
    have h2 : isStdLibcSym "memcpy" = true := by decide
    simp [h2]
  have hsp : ctx.inSpecs "memcpy" = some (memcpySpec (cfg := zlibPointerConfig)
      ctx.h.prog_fns_memcpy hext_mc).toSafeSpec := by
    rw [ctx.inSpecs_memcpy, zlibLibcSafeSpecEnv_ne_LSEEK _ _ (by decide)]
    rfl
  obtain ⟨cm, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) hsp
  dsimp only [CTy.unqual]
  rw [hc_lu]
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys]; rfl, hc_var.symm, ?_⟩
  have hlu_put : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  have hlu_nx : (mkIbRegs ctx rv).lookup "next" = none := rfl
  have hlu_nx_s : ctx.stkEnv.lookup "next" = some (ctx.nextBid, u8ConstPtrTy) := rfl
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_put, vcVarCont_some, hpt]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_nx, vcVarCont_none]
  try dsimp only
  rw [hlu_nx_s]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd_nx1]
  refine ⟨rfl, ⟨nblk1, hnb1⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hc_ptys, hc_var]
  dsimp only [memcpySpec, CallSpec.of_ext]
  erw [ib_coerce_memcpy hc32]
  try dsimp only
  have hin_c : Mem.inBounds iblk io c = true := inBounds_mono hin_i hle_h
  have hn64 : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdb := readBytes_of_bounds hiblk hin_c
  refine ⟨hc_pre m os _ hc.bud_ok ?_, fun rv' m' os' hpo => ?_⟩
  · refine ⟨_, _, _, _, BitVec.ofNat 64 c, _, rfl, ?_, by rw [hn64]; exact hrdb, ?_⟩
    · simp [Libc.ptrDisjointOrEq, hne_win.symm, hn64]
    · rw [hn64]
      exact validWritableRange_iff.mpr ⟨wblk, hwb, hwperm, inBounds_iff.mpr ⟨h0w, hkbw⟩⟩
  · rw [hc_post] at hpo
    obtain ⟨bd, bs', od, os_, n, hargs, _, hos, hnext, hother, hwr⟩ := hpo
    injection hargs with h1 h2
    injection h2 with h2 h3
    injection h3 with h3 _
    injection h1 with hb1 ho1
    injection h2 with hb2 ho2
    injection h3 with _ hn3
    subst hb1 ho1 hb2 ho2 hn3 hos
    rw [hn64] at hwr
    obtain ⟨wblk', hwb', hwa⟩ := hwr wblk _ hwb hrdb
    have hlenb : ((List.range c).map fun i => iblk.bytes (io.toInt.toNat + i)).length = c := by simp
    have hmut : MemMutRange m m' ctx.ibw.winBid
        (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat
        ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat + c) := by
      refine ⟨hnext, hother, fun blk hb => ?_⟩
      rw [hwb] at hb; cases hb
      refine ⟨wblk', hwb', hwa.1, fun i hi => ?_⟩
      have h := hwa.2 i
      rw [hlenb] at h
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h
      exact h
    have hrd' := ib_win_fill (whave := sf.whave) hc.win_ok hwinw hwb hwb' hwa rfl
      (fun i hi => hcon_i i (by omega)) hle_l
    obtain ⟨hwh, hl, hput, _⟩ := hc.win_ok
    have hwin' : IbWin ctx m' sf.whave rv.left rv.put :=
      ⟨hwh, hl, hput, ib_readable_mono hrd' (by by_cases hw : sf.whave = 0 <;> simp only [hw, ↓reduceIte] <;> omega)⟩
    have hc' := hc.step_win_mut rv hmut hwin' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le
      hc.hold_lt hc.have_lt hc.in_buf
    exact hk _ hc' rfl hrd'

/-! ## 9. The `STORED` Case (No Open Obligations) -/

/-- The complete `STORED` case (`vc_stored_case_W` with the `memcpy` VC discharged). -/
theorem vc_stored_case_inv {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_STORED)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (AnnStmt.eraseList (ibStoredTail ctx strict inv meas) ++ rest) k)) :=
  vc_stored_case_W (vc_stored_memcpy ctx strict) hm hrest hk hr hinv hmode hg hbrk

/-- Raw bridge: the `STORED` switch target is `eraseList ibStoredTail ++ ibSwitchList.drop 17`. -/
theorem ibSwitchList_drop9 (ctx : IbCtx) (strict : Bool)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    ibSwitchList.drop 9 =
      AnnStmt.eraseList (ibStoredTail ctx strict inv meas) ++ ibSwitchList.drop 17 := rfl

/-! ## 10. `DONE` / `BAD` / `default`: `ret = c; goto inf_leave;` -/

/-- `ret = e;` for an `int`-valued right-hand side `e`. -/
theorem vc_ret_assign {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {e : CExpr}
    (hc : IbCore ctx strict rv sf sv s)
    (he : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ r : BitVec IntKind.i32.bits, K (.int .i32 r) (.int .i32) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ (r : BitVec IntKind.i32.bits) s',
      IbCore ctx strict { rv with ret := .int .i32 r } sf sv s' → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "ret") e)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_ret : (mkIbRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  rw [hlu_ret, vcDiscardAssignVarCont_some]
  refine he _ ?_
  intro r
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_ret, vcDiscardAssignStepCont_some]
  simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    BitVec.ofInt_toInt, ValScalarTyped]
  refine ⟨by trivial, ⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst bv
  have hset : (mkIbRegs ctx rv).set "ret" (.int .i32 r) (.int .i32) =
      mkIbRegs ctx { rv with ret := .int .i32 r } := rfl
  rw [hset]
  exact hk r _ (hc.with_regs _ (Or.inl ⟨_, rfl⟩) hc.len_ty hc.from_ty hc.copy_ty hc.bits_le
    hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl

/-- Integer literal right-hand side (`Z_STREAM_END`). -/
theorem ib_lit_any_vc {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {v : Int}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : ∀ r : BitVec IntKind.i32.bits, K (.int .i32 r) (.int .i32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.lit v .i32 sfx lb raw) K := by
  cases s; rw [vcExprR_lit_mk]; exact hK _

/-- Negated literal right-hand side (`Z_DATA_ERROR`, `Z_STREAM_ERROR`); the range side condition
is closed by `decide` at the use site. -/
theorem ib_neg_lit_vc {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {v : Int}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hside : (vcIntUnOp .neg .i32 (BitVec.ofInt IntKind.i32.bits v)).1)
    (hK : ∀ r : BitVec IntKind.i32.bits, K (.int .i32 r) (.int .i32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.paren (.unary .neg (.lit v .i32 sfx lb raw))) K := by
  cases s
  rw [vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  exact ⟨hside, hK _⟩

/-- `ret = e; goto inf_leave;` followed by label-free raw statements: reaches `goto inf_leave`
with `GotoLeavePost` (shared by `DONE`, `BAD`, and `default`). -/
theorem vc_ret_goto_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {e : CExpr} {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s)
    (he : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ r : BitVec IntKind.i32.bits, K (.int .i32 r) (.int .i32) s [] []) →
      vcExprR ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv s [] [] e K)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (.expr (.assign .eq (.var "ret") e) :: .gotoStmt "inf_leave" :: rest) k)) := by
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr (.assign .eq (.var "ret") e)) _
    (fun s' => ∃ r : BitVec IntKind.i32.bits, IbCore ctx strict { rv with ret := .int .i32 r } sf sv s')
    (ib_nolbl_append hrest [AnnStmt.gotoStmt "inf_leave"] (fun _ => rfl)) hk hr
    (vc_ret_assign hc he (fun r s' hc' _ => ⟨r, hc'⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨r, hc1⟩
  refine wpMode_cons_stmt hm ctx.inSpecs (.gotoStmt "inf_leave") rest (fun _ => False)
    hrest hk hr1 ?_ (fun _ _ _ _ _ _ h => h.elim)
  rcases s1 with ⟨r1, st1, mm1, o1⟩
  rw [vcStmtGen_gotoStmt_mk]
  exact hg _ ⟨_, sf, sv, r, rfl, hc1⟩

end Zlib.Proof.Infback
