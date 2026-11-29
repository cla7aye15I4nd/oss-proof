import Zlib.Proof.InfbackModesTable30

/-!
# `Zlib.Proof.InfbackModesLen` — the `LEN` case: part obligations and assembly

The `LEN` body is `ibSwitchList.drop 49` (`[48]` is `case LEN:`):
`[49]` fast path, `[50]` root decode `for (;;)`, `[51]` second-level lookup, `[52]` `DROPBITS`,
`[53]` `state->length = here.val`, `[54]` literal, `[55]` end-of-block, `[56]` invalid code,
`[57..]` lengths / distances / copy (ends in `break`).
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Entry to `case LEN:` (`n` is the outer loop measure). -/
def LenEntry (ctx : IbCtx) (strict : Bool) (n : Nat) (rv : IbRegs) (sf : IbFields) (sv : IbStkVals)
    (s : SymState) : Prop :=
  IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ IbLenTables ctx s.mem sf ∧ rv.bits ≤ 7 ∧
  (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n)

/-- After `[49]` when the fast path is not taken. -/
def LenFall (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv, LenEntry ctx strict n rv sf sv s ∧ (rv.have_ < 6 ∨ rv.left < 258)

/-- After `[50..53]`: `here` decoded (root or second level), `DROPBITS` done,
`state->length = here.val`. -/
def LenDec (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ IbLenTables ctx s.mem sf ∧
    rv.bits ≤ 7 ∧ sv.here = some cv ∧ sf.length = cv.val.toNat ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n)

/-- After `[54..56]`: neither literal, end-of-block nor invalid. -/
def LenDec3 (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ IbLenTables ctx s.mem sf ∧
    rv.bits ≤ 7 ∧ sv.here = some cv ∧ sf.length = cv.val.toNat ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n) ∧
    cv.op.toNat ≠ 0 ∧ cv.op.toNat &&& 32 = 0 ∧ cv.op.toNat &&& 64 = 0

/-- Shape of every `LEN` part obligation: from `Pre` at the head of `ibSwitchList.drop i`, either
continue with `Post` at `ibSwitchList.drop j`, or `break` / `goto inf_leave`. -/
def LenPartW (ctx : IbCtx) (strict : Bool) (i j : Nat)
    (Pre Post : Nat → SymState → Prop) : Prop :=
  ∀ {W : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W →
  ∀ {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat},
    ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k →
    Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m →
    Pre n s →
    (∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) →
    (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') →
    (∀ s' cur' env' blks' m', Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      Post n s' → W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts (ibSwitchList.drop j) k))) →
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop i) k))

/-- OPEN (part 1): `[49]`, the `inflate_fast` fast path. -/
def LenFastW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 49 50 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
    (LenFall ctx strict)

/-- OPEN (part 2): `[50..53]`, root / second-level decode, `DROPBITS`, `state->length`. -/
def LenDecodeW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 50 54 (LenFall ctx strict) (LenDec ctx strict)

/-- OPEN (part 3): `[54..56]`, literal, end-of-block and invalid-code arms. -/
def LenLitW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 54 57 (LenDec ctx strict) (LenDec3 ctx strict)

/-- OPEN (part 4): `[57..]`, length extra bits, distance decode, distance extra bits, the
"too far back" check and the window copy loop (ends with `break`). -/
def LenTailW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 57 57 (LenDec3 ctx strict) (fun _ _ => False)

/-- The `LEN` case body (`ibSwitchList.drop 49`). -/
theorem vc_len_W {ctx : IbCtx} {strict : Bool}
    (h1 : LenFastW ctx strict) (h2 : LenDecodeW ctx strict) (h3 : LenLitW ctx strict)
    (h4 : LenTailW ctx strict) :
    LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False) := by
  intro W hm Q outer kp k cur s env blks m n hk hr hent hg hbrk _
  refine h1 hm hk hr hent hg hbrk (fun s1 cur1 env1 blks1 m1 hr1 hf => ?_)
  refine h2 hm hk hr1 hf hg hbrk (fun s2 cur2 env2 blks2 m2 hr2 hd => ?_)
  refine h3 hm hk hr2 hd hg hbrk (fun s3 cur3 env3 blks3 m3 hr3 hd3 => ?_)
  exact h4 hm hk hr3 hd3 hg hbrk (fun _ _ _ _ _ _ h => h.elim)

/-- `case LEN:` reached by fall-through from `TABLE` (`ibSwitchList.drop 48`). -/
theorem vc_len_fallthrough {ctx : IbCtx} {strict : Bool}
    (hL : LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False))
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    (hent : LenEntry ctx strict n rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 48) k)) := by
  have hsplit : ibSwitchList.drop 48 = (AnnStmt.caseStmt 16200 .nop).erase :: ibSwitchList.drop 49 := rfl
  rw [hsplit]
  refine wpMode_cons_stmt hm ctx.inSpecs (.caseStmt 16200 .nop) _ (fun s' => s' = s)
    (fun _ _ _ _ => rfl) hk hr ?_ ?_
  · rcases s with ⟨regs, stk, mm, os⟩
    rw [vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  · rintro cur1 s1 env1 blks1 m1 hr1 rfl
    exact hL hm hk hr1 ⟨rv, sf, sv, hent⟩ hg hbrk (fun _ _ _ _ _ _ h => h.elim)

/-- `TABLE` followed by its fall-through into `LEN`, from the `LEN` body obligation. -/
theorem vc_table_len {ctx : IbCtx} {strict : Bool}
    (hL : LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False))
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 18) k)) :=
  vc_table_case_closed hm hk hr hinv hmode hg hbrk
    (fun rv' sf' sv' s' cur' env' blks' m' hr' hc' hmo' hlt' hb' hme' =>
      vc_len_fallthrough hL hm hk hr' ⟨hc', hmo', hlt', hb', fun hs => by have := hme' hs; omega⟩
        hg hbrk)

end Zlib.Proof.Infback
