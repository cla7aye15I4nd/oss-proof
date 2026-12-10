import Logic.WP.Ext
import Logic.WP.Field
import Logic.Interface.Auto

/-!
# Symbolic execution on the Iris proof mode (`Logic.Auto`)

A proof of a function body is a walk through its statements. This file makes the walk
mechanical for the statements whose expressions do not read memory, and for loads and stores of
a struct field through a pointer (`&base->field`):

* rules in the form the executor applies: the value of an expression is a Lean hypothesis
  (`PureEval.evalExpr env e = some v`), not a proposition of the logic;
* `wp_start` — begins the proof of `⊢ fnHolds prog ext fn S`: introduces the arguments and the
  return context, unfolds `S`, and puts the declared types and the entry environment of the
  function in normal form;
* `wp_step` — one step: reads the statement at the head of the goal (and, for `skip`, `break`
  and `continue`, the head of the known continuation), evaluates the expressions and casts the
  rule needs with the side-condition simp set, and applies the rule; a branch on a condition
  that is not decided gives one goal per case; a field access finds the `fieldPt` hypothesis of
  the field and the `lift (c99LivePtr p)` hypothesis of the pointer by their statements;
* `wp_run` — steps in every open goal until no rule applies: at a call, a memory access that
  is not a field access, a loop whose condition is not decided (it needs an invariant:
  `wpA_loeb`), or the end of the body of a function that returns a value;
* `wp_call fn H` — a call of a function with a proved specification; `wp_bind` — the result
  into the destination.

The side-condition simp set is the `@[c_vc]` set of `Logic.Interface` with `omega` for the
arithmetic conditions and the hypotheses in scope. The executor is not trusted: it only builds
applications of the rules.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal)

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-! ## Rules for expressions that do not read memory -/

/-- `x = rhs` for a right-hand side that does not read memory. -/
theorem wpA_setLocal_pure {x : String} {rhs : Expr} {av av' : AbsVal}
    (hnv : (match rhs with | .vaArg _ _ => false | _ => true) = true)
    (he : Interface.PureEval.evalExpr env rhs = some av) (hc : castLocal tysL x av = some av') :
    iprop(▷ wpA prog ext K c .skip k tysL (env.update x av') blks Q)
    ⊢ wpA prog ext K c (.setLocal x rhs) k tysL env blks Q := by
  iintro H
  iapply wpA_setLocal (fun a t h => by subst h; cases hnv) hc
  isplit
  · iapply evalA_pure he
  · iexact H

/-- `if` on a condition that does not read memory. -/
theorem wpA_if_pure {cond : Expr} {t e : Stmt} {av : AbsVal} {b : Bool}
    (he : Interface.PureEval.evalExpr env cond = some av)
    (ht : Interface.PureEval.isTruthy av = some b) :
    iprop(▷ wpA prog ext K c (if b then t else e) k tysL env blks Q)
    ⊢ wpA prog ext K c (.ifElse cond t e) k tysL env blks Q := by
  iintro H
  iapply wpA_if ht
  isplit
  · iapply evalA_pure he
  · iexact H

/-- One unfolding of a loop whose condition does not read memory. -/
theorem wpA_while_pure {cond : Expr} {body : Stmt} {av : AbsVal} {b : Bool}
    (he : Interface.PureEval.evalExpr env cond = some av)
    (ht : Interface.PureEval.isTruthy av = some b) :
    iprop(▷ wpA prog ext K c (if b then body else .skip)
      (if b then .loop cond body :: k else k) tysL env blks Q)
    ⊢ wpA prog ext K c (.whileLoop cond body) k tysL env blks Q := by
  iintro H
  iapply wpA_while ht
  isplit
  · iapply evalA_pure he
  · iexact H

/-- `return e` for a value that does not read memory. -/
theorem wpA_ret_pure {e : Expr} {av av' : AbsVal} {R : AbsVal → IProp GF}
    (he : Interface.PureEval.evalExpr env e = some av)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(stackRes blks ∗ R av')
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks (fnPost prog c R) := by
  iintro H
  iapply wpA_ret hcast
  isplit
  · iapply evalA_pure he
  · iexact H

/-- A call whose callee and arguments do not read memory. -/
theorem wpA_call_pure {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    (S : FnSpec GF)
    (hcal : Interface.PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (hargsE : Interface.PureEval.evalExprList env args = some argVals)
    (hfind : prog.findFn? sym = some fn)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop(stackFuel 1 ∗ ▷ (fnHolds prog ext fn S ∗ S.pre argVals ∗
      ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
        (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_call S hfind hna hsig hargs hvoid
  isplit
  · isplit
    · iapply evalA_pure hcal
    · iapply evalListA_pure hargsE
  · iexact H

/-- A call of a function whose specification is proved. -/
theorem wpA_call_spec {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    {S : FnSpec GF} (Hfn : ⊢ fnHolds prog ext fn S)
    (hcal : Interface.PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (hargsE : Interface.PureEval.evalExprList env args = some argVals)
    (hfind : prog.findFn? sym = some fn)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop(stackFuel 1 ∗ ▷ (S.pre argVals ∗
      ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
        (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro ⟨Hf, H⟩
  iapply wpA_call_pure S hcal hargsE hfind hna hsig hargs hvoid
  isplitl [Hf]
  · iexact Hf
  · iintro !>
    isplitr
    · iapply Hfn
    · iexact H

end

/-- Lookup in an environment built from a list. -/
theorem envOfList_vals (l : List (String × AbsVal)) (x : String) :
    (envOfList l).vals x = l.lookup x := rfl

/-- Every value of the list is unchanged by the cast to the type it is paired with. -/
def CastsOk : List (CTy × AbsVal) → Prop
  | [] => True
  | p :: l => Interface.PureEval.evalCast p.1 p.2 = some p.2 ∧ CastsOk l

/-- `ArgsOk`, one argument at a time. -/
theorem argsOk_of_casts {fn : FnDef} {args : List AbsVal}
    (hlen : if fn.variadic then fn.params.length ≤ args.length
      else args.length = fn.params.length)
    (h : CastsOk ((fn.params.map (·.2)).zip (args.take fn.params.length))) : ArgsOk fn args := by
  refine ⟨hlen, fun t v hm => ?_⟩
  generalize (fn.params.map (·.2)).zip (args.take fn.params.length) = l at h hm
  induction l with
  | nil => cases hm
  | cons p l ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

/-- The arguments of a function of two parameters, such as `main`. -/
theorem argsOk_two {fn : FnDef} {args : List AbsVal} {t0 t1 : CTy} (h : ArgsOk fn args)
    (hv : fn.variadic = false) (hp : fn.params.map (·.2) = [t0, t1]) :
    ∃ a0 a1, args = [a0, a1] ∧ Interface.PureEval.evalCast t0 a0 = some a0 ∧
      Interface.PureEval.evalCast t1 a1 = some a1 := by
  obtain ⟨hlen, hc⟩ := h
  have hpl : fn.params.length = 2 := by simpa using congrArg List.length hp
  rw [hv, hpl] at hlen
  rw [hp, hpl] at hc
  match args, hlen with
  | [a0, a1], _ => exact ⟨a0, a1, rfl, hc _ _ (.head _), hc _ _ (.tail _ (.head _))⟩

end Logic

namespace Logic.Auto

open Lean Elab Tactic Meta Iris.ProofMode

/-- Evaluate `t` with the side-condition simp set (the `@[c_vc]` lemmas, the definitions of the
abstract evaluator and environment, and the hypotheses in scope; arithmetic conditions by
`omega`) and add `h : t = value` to the goal. Returns the value. -/
private def evalTo (h : Name) (t : Expr) : TacticM Expr := withMainContext do
  let stx ← `(tactic| simp (disch := omega) [Logic.Interface.PureEval.evalExpr,
    Logic.Interface.PureEval.evalExprList, Logic.Interface.AbsEnv.update, Logic.envOfList_vals,
    Logic.Interface.castLocal, Logic.bindRet, List.lookup_cons, List.lookup_nil, c_vc, *])
  let r ← mkSimpContext stx (eraseLocal := false)
  let (res, _) ← r.dischargeWrapper.with fun discharge? =>
    Lean.Meta.simp t r.ctx r.simprocs discharge?
  let pf ← res.getProof
  let g ← getMainGoal
  let g ← g.assert h (← mkEq t res.expr) pf
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  return res.expr

/-- The argument of `some`, or an error that shows what the evaluation got stuck on. -/
private def expectSome (what : String) (e : Expr) : TacticM Expr := do
  let e ← whnfR e
  if e.isAppOfArity ``Option.some 2 then return e.appArg!
  throwError "wp_step: {what} did not evaluate to a value; it is{indentExpr e}"

/-- The `wpA` goal of the proof mode: the goal, its parsed form and the arguments of `wpA`. -/
private def getWpA : TacticM (MVarId × IrisGoal × Expr × Array Expr) := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some ig := parseIrisGoal? ty
    | throwError "wp_step: the goal is not a goal of the Iris proof mode"
  let goal := (ig.goal : Expr).consumeMData
  unless goal.isAppOfArity ``Logic.wpA 13 do
    throwError "wp_step: the goal is not a `wpA`:{indentExpr goal}"
  return (g, ig, goal.getAppFn, goal.getAppArgs)

/-- Replace the arguments of the `wpA` goal by definitionally equal ones. -/
private def setWpA (g : MVarId) (ig : IrisGoal) (f : Expr) (args : Array Expr) : TacticM Unit := do
  let g ← g.replaceTargetDefEq ({ ig with goal := mkAppN f args }).toExpr
  replaceMainGoal [g]

/-- Unfold the specification `S` (a definition, possibly applied) in the goal, so that its
precondition and postcondition show. -/
private def unfoldSpec (S : Expr) : TacticM Unit := do
  if let some n := S.getAppFn.constName? then
    let n := mkIdent n
    evalTactic (← `(tactic| try dsimp only [$n:ident]))

/-- `wp_start`: begin the proof of `⊢ fnHolds prog ext fn S`. Introduces the arguments `args`,
the return context `c` and the facts `hsym : c.fnSym = fn.sym`, `hrty : c.retTy = …`,
`hargs : ArgsOk fn args`; unfolds `S`; puts the declared types and the entry environment in
normal form, so that lookups in them compute. The goal left is `S.pre args ⊢ wpA …`. -/
elab "wp_start" : tactic => do
  let ns := #[`args, `c, `hsym, `hrty, `hargs].map mkIdent
  evalTactic (← `(tactic| refine Logic.fnHolds_intro fun $ns* => ?_))
  withMainContext do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let wp := ty.appArg!
    unless wp.isAppOfArity ``Logic.wpA 13 do
      throwError "wp_start: the goal is not `⊢ fnHolds prog ext fn S`"
    let args := wp.getAppArgs
    let tysL ← reduce args[9]!
    let some env ← unfoldDefinition? args[10]! | throwError "wp_start: cannot unfold `entryEnv`"
    let env := mkApp env.appFn! (← reduce env.appArg!)
    let g ← g.replaceTargetDefEq
      (mkApp ty.appFn! (mkAppN wp.getAppFn ((args.set! 9 tysL).set! 10 env)))
    -- The return type, as a value.
    let hrty ← getLocalDeclFromUserName `hrty
    let rty ← instantiateMVars hrty.type
    let g ← g.replaceLocalDeclDefEq hrty.fvarId
      (mkApp rty.appFn! (← reduce rty.appArg!))
    replaceMainGoal [g]
    let pre := ty.appFn!.appArg!
    if pre.isAppOfArity ``Logic.FnSpec.pre 3 then
      unfoldSpec (pre.getArg! 1)

/-- The constructor at the head of a continuation, if it is not empty. -/
private def contHead (k : Expr) : TacticM (Option Name) := do
  if k.isAppOfArity ``List.cons 3 then
    return (← whnf (k.getArg! 1)).getAppFn.constName?
  return none

/-- `e` in head normal form if that is a constructor application; a conditional that does not
reduce stays a conditional. -/
private def headNorm (e : Expr) : MetaM Expr := do
  let w ← whnf e
  let lenv ← getEnv
  let isCtor := match w.getAppFn.constName? with
    | some n => lenv.isConstructor n
    | none => false
  if isCtor then pure w else whnfR e

/-- The hypotheses of the proof mode, with their names. -/
private partial def hypList {u prop bi} : ∀ {s}, @Hyps u prop bi s → List (Name × Expr)
  | _, .emp _ => []
  | _, .hyp _ name _ _ ty _ => [(name, ty)]
  | _, .sep _ _ _ _ lhs rhs => hypList lhs ++ hypList rhs

/-- The hypothesis `fieldPt tags b off lo hi tag fld fty v?` for the field `tag.fld` of the
struct the pointer `p` points to: its name and its statement. -/
private def findField (ig : IrisGoal) (p tag fld : Expr) : TacticM (Name × Expr) := do
  unless p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
    throwError "wp_step: the base of the field address is not a pointer:{indentExpr p}"
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.fieldPt then
      let a := ty.getAppArgs
      let n := a.size
      if (← isDefEq a[n - 8]! (p.getArg! 0)) && (← isDefEq a[n - 7]! (p.getArg! 1)) &&
          (← isDefEq a[n - 4]! tag) && (← isDefEq a[n - 3]! fld) then
        return (name, ty)
  throwError "wp_step: no hypothesis `fieldPt` for field {fld} of the struct at{indentExpr p}"

/-- The hypothesis `lift (c99LivePtr p)`: its name. -/
private def findLive (ig : IrisGoal) (p : Expr) : TacticM Name := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99LivePtr 1 then
        if ← isDefEq P.appArg! p then return name
  throwError "wp_step: no hypothesis `lift (c99LivePtr p)` for the pointer{indentExpr p}"

/-- One step of symbolic execution. With `auto`, a loop whose condition is not decided is left
alone: it needs an invariant. -/
private def stepCore (auto : Bool) : TacticM Unit := withMainContext do
  let (g, ig, f, args) ← getWpA
  let s ← headNorm args[7]!
  let k ← headNorm args[8]!
  let c := args[6]!
  let tysL := args[9]!
  let env := args[10]!
  setWpA g ig f ((args.set! 7 s).set! 8 k)
  let evalExpr (e : Expr) : TacticM Expr := do
    expectSome "the expression"
      (← evalTo `wp_he (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, e]))
  let truthy (v : Expr) : TacticM Expr := do
    expectSome "the condition"
      (← evalTo `wp_ht (← mkAppM ``Logic.Interface.PureEval.isTruthy #[v]))
  let kHead ← contHead k
  let he := mkIdent `wp_he
  let hc := mkIdent `wp_hc
  let ht := mkIdent `wp_ht
  match s.getAppFn.constName?, kHead with
  | some ``Core.Stmt.seq, _ => evalTactic (← `(tactic| (iapply Logic.wpA_seq; iintro !>)))
  | some ``Core.Stmt.labelStmt, _ => evalTactic (← `(tactic| (iapply Logic.wpA_label; iintro !>)))
  | some ``Core.Stmt.skip, some ``Semantics.ContItem.stmt =>
    evalTactic (← `(tactic| (iapply Logic.wpA_skip_stmt; iintro !>)))
  | some ``Core.Stmt.skip, some ``Semantics.ContItem.loop =>
    evalTactic (← `(tactic| (iapply Logic.wpA_skip_loop; iintro !>)))
  | some ``Core.Stmt.skip, some ``Semantics.ContItem.switchBreak =>
    evalTactic (← `(tactic| (iapply Logic.wpA_skip_switch; iintro !>)))
  | some ``Core.Stmt.breakStmt, some ``Semantics.ContItem.stmt =>
    evalTactic (← `(tactic| iapply Logic.wpA_break_stmt))
  | some ``Core.Stmt.breakStmt, some ``Semantics.ContItem.loop =>
    evalTactic (← `(tactic| (iapply Logic.wpA_break_loop; iintro !>)))
  | some ``Core.Stmt.breakStmt, some ``Semantics.ContItem.switchBreak =>
    evalTactic (← `(tactic| (iapply Logic.wpA_break_switch; iintro !>)))
  | some ``Core.Stmt.continueStmt, some ``Semantics.ContItem.stmt =>
    evalTactic (← `(tactic| iapply Logic.wpA_continue_stmt))
  | some ``Core.Stmt.continueStmt, some ``Semantics.ContItem.switchBreak =>
    evalTactic (← `(tactic| iapply Logic.wpA_continue_switch))
  | some ``Core.Stmt.continueStmt, some ``Semantics.ContItem.loop =>
    evalTactic (← `(tactic| (iapply Logic.wpA_continue_loop; iintro !>)))
  | some ``Core.Stmt.setLocal, _ =>
    let v ← evalExpr (s.getArg! 1)
    discard <| expectSome "the cast to the type of the local"
      (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
    evalTactic (← `(tactic| iapply Logic.wpA_setLocal_pure rfl $he $hc))
    evalTactic (← `(tactic| (iintro !>; clear $he $hc)))
  | some ``Core.Stmt.ifElse, _ =>
    discard <| truthy (← evalExpr (s.getArg! 0))
    evalTactic (← `(tactic| (iapply Logic.wpA_if_pure $he $ht; iintro !>; clear $he $ht)))
  | some ``Core.Stmt.whileLoop, _ =>
    let b ← truthy (← evalExpr (s.getArg! 0))
    if auto && !(b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
      throwError "wp_run: the loop condition is not decided; the loop needs an invariant"
    evalTactic (← `(tactic| iapply Logic.wpA_while_pure $he $ht))
    evalTactic (← `(tactic| (iintro !>; clear $he $ht)))
  | some ``Core.Stmt.load, _ =>
    let addr ← whnf (s.getArg! 1)
    unless addr.isAppOfArity ``Core.Expr.fieldAddr 3 do
      throwError "wp_step: a load through an address that is not `&base->field`: apply `wpA_load`"
    let p ← whnfR (← evalExpr (addr.getArg! 0))
    let (hp, fp) ← findField ig p (addr.getArg! 1) (addr.getArg! 2)
    let some v := (← whnfR fp.appArg!).getAppArgs[1]?
      | throwError "wp_step: the field `{hp}` is not initialised"
    let hl ← findLive ig p
    discard <| expectSome "the cast to the type of the local"
      (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
    let hp := mkIdent hp
    let hl := mkIdent hl
    let fty ← Lean.Elab.Term.exprToSyntax fp.appFn!.appArg!
    let ty ← Lean.Elab.Term.exprToSyntax (s.getArg! 2)
    evalTactic (← `(tactic|
      (iapply Logic.wpA_load_field (ty := $ty) (fty := $fty) $he rfl $hc; isplit; isplit)))
    evalTactic (← `(tactic| (iexact $hl; iexact $hp; iintro !>; clear $he $hc)))
  | some ``Core.Stmt.store, _ =>
    let addr ← whnf (s.getArg! 0)
    unless addr.isAppOfArity ``Core.Expr.fieldAddr 3 do
      throwError "wp_step: a store through an address that is not `&base->field`: apply `wpA_store`"
    let p ← whnfR (← evalExpr (addr.getArg! 0))
    let (hp, fp) ← findField ig p (addr.getArg! 1) (addr.getArg! 2)
    let hl ← findLive ig p
    let v ← expectSome "the stored value"
      (← evalTo `wp_hv (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 2]))
    discard <| expectSome "the cast to the type of the field"
      (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast #[fp.appFn!.appArg!, v]))
    let hp := mkIdent hp
    let hl := mkIdent hl
    let hv := mkIdent `wp_hv
    evalTactic (← `(tactic|
      iapply Logic.wpA_store_field $he $hv $hc (by intro _ h; cases h) rfl))
    evalTactic (← `(tactic| (isplit; iexact $hl; isplitl [$hp:ident]; iexact $hp)))
    evalTactic (← `(tactic| (iintro !> $hp:ident; clear $he $hv $hc)))
  | some ``Core.Stmt.skip, none =>
    unless k.isAppOfArity ``List.nil 1 do
      throwError "wp_step: the continuation is not decided:{indentExpr k}"
    -- The end of the body of a `void` function.
    evalTactic (← `(tactic| iapply Logic.wpA_ret_end (by simp [Core.CTy.isVoid, Core.CTy.unqual, *])))
  | some ``Core.Stmt.returnStmt, _ =>
    let e? ← whnf (s.getArg! 0)
    unless e?.isAppOfArity ``Option.some 2 do
      evalTactic (← `(tactic| iapply Logic.wpA_ret_void (by simp [Core.CTy.isVoid, Core.CTy.unqual, *])))
      return
    let v ← evalExpr e?.appArg!
    discard <| expectSome "the cast to the return type"
      (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast
        #[← mkAppM ``Semantics.Frame.retTy #[c], v]))
    evalTactic (← `(tactic| (iapply Logic.wpA_ret_pure $he $hc; clear $he $hc)))
  | some ``ite, _ =>
    -- A branch on a condition that is not decided: both cases, with the condition as `wp_hb`.
    let cond ← Lean.Elab.Term.exprToSyntax (s.getArg! 1)
    let hb := mkIdent `wp_hb
    evalTactic (← `(tactic| by_cases $hb:ident : $cond <;>
      (simp only [$hb:ident, Bool.false_eq_true, ↓reduceIte];
       try simp only [decide_eq_true_eq] at $hb:ident)))
  | some n, _ =>
    throwError "wp_step: no rule applies to `{n}` here (continuation head: {kHead})"
  | none, _ =>
    throwError "wp_step: the statement is not in head normal form:{indentExpr s}"

/-- `wp_step`: one step of symbolic execution. A branch on a condition that is not decided gives
one goal per case, with the condition as `wp_hb`. -/
elab "wp_step" : tactic => stepCore false

/-- `wp_step_auto`: as `wp_step`, but a loop whose condition is not decided is left alone. -/
elab "wp_step_auto" : tactic => stepCore true

/-- `wp_run`: symbolic execution of every open goal until no rule applies: at a call, a memory
access, a loop whose condition is not decided, or the end of the body. -/
macro "wp_run" : tactic => `(tactic| repeat (any_goals wp_step_auto))

/-- The pairs of a list in head normal form, with their first components evaluated. -/
private partial def normPairs (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let p ← whnf (e.getArg! 1)
    let p ← if p.isAppOfArity ``Prod.mk 4 then
        pure (mkAppN p.getAppFn #[p.getArg! 0, p.getArg! 1, ← reduce (p.getArg! 2), p.getArg! 3])
      else pure p
    return mkAppN e.getAppFn #[e.getArg! 0, p, ← normPairs (e.getArg! 2)]
  return e

/-- `wp_casts`: a goal `CastsOk l`, by the side-condition simp set. -/
elab "wp_casts" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Logic.CastsOk 1 do
    throwError "wp_casts: the goal is not a `CastsOk`"
  let g ← g.replaceTargetDefEq (mkApp ty.appFn! (← normPairs ty.appArg!))
  replaceMainGoal [g]
  evalTactic (← `(tactic| simp (disch := omega) [Logic.CastsOk, c_vc, *]))

/-- `wp_call fn H`: a call of the function `fn`, proved to satisfy a specification by
`H : ⊢ fnHolds prog ext fn S`. The callee and the arguments are evaluated and checked against
the parameters; what is left is the stack budget of one frame, the precondition, and the rest of
the body after the call. -/
elab "wp_call " fn:term:max H:term:max : tactic => withMainContext do
  let (g, ig, f, args) ← getWpA
  let s ← whnf args[7]!
  unless s.isAppOfArity ``Core.Stmt.call 3 do
    throwError "wp_call: the statement is not a call:{indentExpr s}"
  setWpA g ig f (args.set! 7 s)
  let env := args[10]!
  discard <| expectSome "the callee"
    (← evalTo `wp_he (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 1]))
  let vs ← expectSome "the argument list"
    (← evalTo `wp_ha (← mkAppM ``Logic.Interface.PureEval.evalExprList #[env, s.getArg! 2]))
  let vs ← Lean.Elab.Term.exprToSyntax vs
  let dst ← Lean.Elab.Term.exprToSyntax (s.getArg! 0)
  let he := mkIdent `wp_he
  let ha := mkIdent `wp_ha
  let hargs := mkIdent `wp_hargs
  let hv := mkIdent `wp_hv
  evalTactic (← `(tactic| have $hargs : Logic.ArgsOk $fn $vs :=
    Logic.argsOk_of_casts
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      (by wp_casts)))
  evalTactic (← `(tactic|
    have $hv : Core.CTy.isVoid (Core.FnDef.retTy $fn) = true → $dst = none := by
      first | decide | simp))
  evalTactic (← `(tactic|
    iapply Logic.wpA_call_spec (fn := $fn) $H $he $ha rfl rfl rfl $hargs $hv))
  evalTactic (← `(tactic| clear $he $ha $hargs $hv))
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  if let some p := ty.find? (·.isAppOfArity ``Logic.FnSpec.pre 3) then
    unfoldSpec (p.getArg! 1)

/-- `wp_bind`: after a call, bind the result to the destination: computes the environment of
`∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗ G` and leaves `G`. -/
elab "wp_bind" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some t := ty.find? (·.isAppOfArity ``Logic.bindRet 4)
    | throwError "wp_bind: no `bindRet` in the goal"
  discard <| expectSome "the cast of the result to the type of the destination"
    (← evalTo `wp_hr t)
  let hr := mkIdent `wp_hr
  evalTactic (← `(tactic| (iexists _; isplitr; · (ipureintro; exact $hr)); clear $hr))

end Logic.Auto
