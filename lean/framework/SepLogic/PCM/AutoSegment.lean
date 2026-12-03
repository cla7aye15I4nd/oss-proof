import SepLogic.PCM.AutoPCM
import SepLogic.PCM.AutoCall
import SepLogic.PCM.AutoStepExt
import SepLogic.PCM.AutoBitField
import SepLogic.PCM.AutoIndex
import SepLogic.PCM.AutoLoop
import SepLogic.PCM.AutoBoolParam
import SepLogic.PCM.Segment

/-!
# Automation for Large Function Bodies (`SepLogic.PCM.AutoSegment`)

`pcm_steps` executes a body path by path: `k` consecutive `if`s cost `2^k` paths, and every
step leaves the previous assertion in the context. `pcm_big` drives the same single-step
engine (`pcm_step`) so that the work grows with the size of the body, not with the number of
its paths:

- **Joins.** An `if` or `switch` statement is a segment whose end is known in advance: the
  state `.stmt .nop` at the continuation the statement was entered with. All paths that reach
  that end are merged into one goal, and the code after the statement is verified once. The
  merged assertion is the anti-unification of the paths' assertions: where they agree it is
  kept, where they differ a fresh variable (a *join variable*) stands for the value. Paths
  that leave the statement another way (`return`, `goto`, `break` to an enclosing loop) are
  not merged; a statement with a single surviving path is not generalised at all, so guards
  such as `if (p == NULL) return ERR;` keep every fact. Paths that cannot be merged (they own
  different atoms, or a pointer names different blocks) are kept apart and reported.
  Statements nest (`if … else if … else …`): the inner statement is merged first, and the
  variables every path still has keep their identity across a join, so the outer statement
  merges a path that came through the inner join with one that did not. An integer the paths
  write differently (initialised on one, computed on another) stays an integer of a known
  kind after the merge; only its bits become a join variable.
- **One proof of the rest.** The merged goal is proved once and bound by `JoinCut`; each
  path refers to that one proof. The proof term is linear in the number of joins.
- **Join facts.** What a merge forgets is recorded as a hypothesis `_hjoin : JoinFact n (… ∨ …)`:
  one alternative per merged path, giving the value of each join variable on that path and
  the facts of that path. `pcm_unjoin` case-splits on the newest join fact; `pcm_big` does so
  by itself when a goal is stuck and the split lets every case take a step.
- **Context hygiene.** After each step the assertions about memories that are no longer
  current are cleared, and the layout fact of the field about to be accessed is made the
  newest hypothesis.
- **`pcm_run`.** `pcm_big` for a proof written from scratch: it also closes the paths whose
  hypotheses are contradictory (`Val.null = Val.ptr b o` after a NULL test), proves that a
  signed `*`, `/`, `<<` is defined when that follows from a branch guard or from the
  precondition (`AutoArith.lean`), steps over a call when the context holds the callee's
  theorem (`AutoCall.lean`), steps members of struct lvalues and `_Bool` objects
  (`AutoStepExt.lean`), bit-field members (`AutoBitField.lean`) and elements of an array owned
  as a whole at an index that is not a literal (`AutoIndex.lean`), and closes the side goals
  of a postcondition that keeps nothing or hands a written cell back without its value. A
  body with `_Bool` parameters is entered with `pcm_enter_ext` (`AutoBoolParam.lean`). `pcm_explore` is `pcm_run` that goes on past an
  arithmetic operation it cannot show defined and reports the condition it needs.
- **Same goals as `pcm_steps`.** The goals a run leaves open come in the order a path-by-path
  execution leaves them, with the assertion under the same name (`_hSt`), so `pcm_big` can
  stand where `pcm_steps` stands in an existing proof.
- **Assistance.** `pcm_big with tac` tries `tac` where the stepper cannot go on (a call that
  needs its callee's specification, a loop that needs its invariant) and resumes from what
  `tac` leaves, inside the same joins.
- **Reports.** A goal that stays open is left to the user and reported as a `PCM_STUCK` line;
  with `set_option pcm.big.trace true` every run reports its statistics (`PCM_STATS`).

For segments stated on their own (`SegValid`, in `SepLogic.PCM.Segment`):

- `pcm_seg` proves one: it runs the statements and closes every path that reaches the end of
  the segment or one of its declared abnormal exits;
- `pcm_upto_branch` runs straight-line code up to the next `if`, `switch` or loop;
- `pcm_cut h` uses the segment `h` there: its precondition is carved out of the current
  assertion, the rest is framed, and `pcm_exit_cases` splits its abnormal exits;
- `pcm_unify` instantiates ghost variables by matching atoms against the current assertion,
  and `pcm_flatten` unfolds the reducible definitions that name groups of atoms.

A segment that is not proved yet is an ordinary hypothesis `h : SegValid …` of the function's
theorem; `SepLogic.PCM.SegmentTests` has an example of each of the above.
-/

namespace SepLogic.PCM

/-- The record of a join of `n` paths; `p` is a disjunction with one alternative per path.

Not reducible on purpose: `omega` and `grind` split on every disjunction among the hypotheses,
so `k` visible join facts would cost `2^k` cases in each arithmetic side goal. Behind this
name they are inert until `pcm_unjoin` opens one. -/
def JoinFact (_n : Nat) (p : Prop) : Prop := p

/-- One alternative of a `JoinFact`: a conjunction of `k` facts about one merged path. -/
@[reducible] def JoinAlt (_k : Nat) (p : Prop) : Prop := p

/-- Print the statistics of every `pcm_big` run (steps, joins, joins that were skipped and
why), not only of the runs that leave a goal open. -/
register_option pcm.big.trace : Bool := { defValue := false, descr := "report every pcm_big run" }

/-- The mark `pcm_big` puts on the continuation an `if` or `switch` was entered with: reaching
`.stmt .nop` at a marked continuation is reaching the end of that statement. -/
@[reducible] def JoinExit (k : C99.Sem.Cont) : C99.Sem.Cont := k

/-- The proof shape of a join. The merged goal `T` is proved once (`hc`) and every path that
reaches the end of the statement uses that one proof (`h`): the proof term is linear in the
number of joins instead of doubling at each of them. -/
theorem JoinCut {T G : Prop} (hc : T) (h : T → G) : G := h hc

namespace Seg

open Lean Meta Elab Tactic

/-- The name of the hidden hypothesis that stands for the merged goal of an enclosing `if` or
`switch` while its branches are executed. -/
def joinHypName : Name := `_pcm_join

/-! ## 1. Reading goals -/

/-- The parts of a goal `WP prog cfg ext n (.running ctrl env blks m os k) Φ`. -/
structure WPView where
  wpFn : Expr
  runFn : Expr
  prog : Expr
  cfg : Expr
  ext : Expr
  n : Expr
  ctrl : Expr
  env : Expr
  blks : Expr
  m : Expr
  os : Expr
  k : Expr
  post : Expr
  deriving Inhabited

def viewWP? (target : Expr) : MetaM (Option WPView) := do
  let t := (← instantiateMVars target).consumeMData
  unless t.isAppOfArity ``SepLogic.PCM.WP 6 do return none
  let a := t.getAppArgs
  let rs := a[4]!.consumeMData
  unless rs.isAppOfArity ``C99.Sem.RunState.running 6 do return none
  let r := rs.getAppArgs
  -- the statement of an `if` without `else` is `Option.getD none .nop`: read it as `.nop`
  let mut ctrl := r[0]!.consumeMData
  if ctrl.isAppOfArity ``C99.Sem.Control.stmt 1 then
    let st := ctrl.appArg!.consumeMData
    unless st.getAppFn.isConst && (st.getAppFn.constName!.getPrefix == ``C99.CStmt) do
      ctrl := mkApp ctrl.appFn! (← whnf st)
  return some
    { wpFn := t.getAppFn, runFn := rs.getAppFn, prog := a[0]!, cfg := a[1]!, ext := a[2]!,
      n := a[3]!, ctrl := ctrl, env := r[1]!, blks := r[2]!, m := r[3]!,
      os := r[4]!, k := r[5]!, post := a[5]! }

/-- The same goal with another continuation. -/
def WPView.withK (v : WPView) (k : Expr) : Expr :=
  mkAppN v.wpFn #[v.prog, v.cfg, v.ext, v.n,
    mkAppN v.runFn #[v.ctrl, v.env, v.blks, v.m, v.os, k], v.post]

/-- The statement under `Control.stmt`, if the control is a statement. -/
def stmtOf? (ctrl : Expr) : Option Expr :=
  if ctrl.isAppOfArity ``C99.Sem.Control.stmt 1 then some ctrl.appArg!.consumeMData else none

def isNopCtrl (ctrl : Expr) : Bool :=
  match stmtOf? ctrl with
  | some st => st.isConstOf ``C99.CStmt.nop
  | none => false

/-- Statements that fork or repeat: where a proof is naturally cut. -/
def isBranchStmt (ctrl : Expr) : Bool :=
  match stmtOf? ctrl with
  | some st => st.isAppOf ``C99.CStmt.ifStmt || st.isAppOf ``C99.CStmt.switchStmt ||
      st.isAppOf ``C99.CStmt.whileStmt || st.isAppOf ``C99.CStmt.doWhileStmt ||
      st.isAppOf ``C99.CStmt.forStmt
  | none => false

/-- Statements whose end is a join point. -/
def isJoinStmt (ctrl : Expr) : Bool :=
  match stmtOf? ctrl with
  | some st => st.isAppOf ``C99.CStmt.ifStmt || st.isAppOf ``C99.CStmt.switchStmt
  | none => false

/-- A short name for where a goal stands, for reports. -/
def describeCtrl (ctrl : Expr) : String :=
  match stmtOf? ctrl with
  | some st => s!"stmt {st.getAppFn.constName?.getD `unknown |>.getString!}"
  | none =>
    if ctrl.isAppOfArity ``C99.Sem.Control.expr 3 then
      let es := ctrl.getAppArgs[0]!.consumeMData
      let ctx := ctrl.getAppArgs[1]!.consumeMData
      let esName := es.getAppFn.constName?.getD `unknown |>.getString!
      let head :=
        if es.isAppOfArity ``C99.Sem.ExprState.eval 3 then
          let e := es.getAppArgs[1]!.consumeMData
          s!" {e.getAppFn.constName?.getD `unknown |>.getString!}"
        else ""
      let fs := es.getAppArgs.back!.consumeMData
      let frame :=
        if fs.isAppOfArity ``List.cons 3 then
          s!" under {fs.getAppArgs[1]!.consumeMData.getAppFn.constName?.getD `unknown |>.getString!}"
        else s!" in {ctx.getAppFn.constName?.getD `unknown |>.getString!}"
      s!"expr {esName}{head}{frame}"
    else "unknown control"

/-- The current assertion, a hypothesis `PCMSt m A F` about the memory `m`, as
`(hypothesis, A, F)`: the newest one called `_hSt` (the name the single-step engine gives it),
otherwise the newest one. -/
def findState? (g : MVarId) (m : Expr) : MetaM (Option (FVarId × Expr × Expr)) :=
  g.withContext do
    let mut named := none
    let mut any := none
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``SepLogic.PCM.PCMSt 3 then
        let a := ty.getAppArgs
        if a[0]! == m then
          any := some (d.fvarId, a[1]!, a[2]!)
          if d.userName == `_hSt then named := any
    return named <|> any

/-- Clear the assertions that are of no further use: those about a memory that is no longer the
current one, and those about the current memory that can no longer be named (shadowed by a
later hypothesis of the same name). An assertion about the current memory under a name of its
own is kept, since the proof around the run may refer to it. -/
def cleanStale (g : MVarId) : MetaM MVarId := do
  let some v ← viewWP? (← g.getType) | return g
  let some (cur, _, _) ← findState? g v.m | return g
  let stale ← g.withContext do
    let lctx ← getLCtx
    let mut acc : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail || d.fvarId == cur then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``SepLogic.PCM.PCMSt 3 then
        let reachable := !d.userName.hasMacroScopes &&
          (lctx.findFromUserName? d.userName).any (·.fvarId == d.fvarId)
        unless ty.getAppArgs[0]! == v.m && reachable do acc := acc.push d.fvarId
    return acc
  let mut g := g
  for f in stale.reverse do
    g ← g.tryClear f
  return g

/-- The string literals among the direct arguments of `e`. -/
def strArgs (e : Expr) : Array String :=
  e.getAppArgs.filterMap fun a =>
    match a.consumeMData with
    | .lit (.strVal s) => some s
    | _ => none

/-- The field names the next step is about: those of the expression being evaluated and of
the innermost pending expression frame (`p->f`, `s.f`). -/
def fieldNamesAt (ctrl : Expr) : Array String :=
  if ctrl.isAppOfArity ``C99.Sem.Control.expr 3 then
    let es := ctrl.getAppArgs[0]!.consumeMData
    let fs := es.getAppArgs.back!.consumeMData
    let fromFrame :=
      if fs.isAppOfArity ``List.cons 3 then strArgs fs.getAppArgs[1]!.consumeMData else #[]
    let fromExpr :=
      if es.isAppOfArity ``C99.Sem.ExprState.eval 3 then strArgs es.getAppArgs[1]!.consumeMData
      else #[]
    fromFrame ++ fromExpr
  else #[]

/-- Make the layout fact of the field about to be accessed the newest hypothesis.

The stepper discharges `fieldLayout? tags ty "f" = some (?off, ?ty)` by `assumption`, which
tries the hypotheses newest first, and refuting a layout fact about *another* field means
computing both layouts by unfolding. With the facts of a large struct in the context that
dominates everything else; with the right fact first it never happens. -/
def promoteFieldFacts (g : MVarId) : MetaM MVarId := do
  let some v ← viewWP? (← g.getType) | return g
  let names := fieldNamesAt v.ctrl
  if names.isEmpty then return g
  let (hits, newest) ← g.withContext do
    let mut hits : Array LocalDecl := #[]
    let mut newest : Option FVarId := none
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Eq 3 then
        let lhs := ty.getAppArgs[1]!.consumeMData
        if lhs.isAppOfArity ``C99.fieldLayout? 3 then
          newest := some d.fvarId
          if (strArgs lhs).any names.contains then hits := hits.push (d.setType ty)
    return (hits, newest)
  let mut g := g
  for d in hits do
    if hits.size == 1 && newest == some d.fvarId then continue
    let (_, g') ← (← g.assert d.userName d.type d.toExpr).intro1P
    g ← g'.tryClear d.fvarId
  return g

/-- The atoms of a separating conjunction, left to right, without `pemp`. -/
partial def sepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``SepLogic.PCM.psep 2 then
    sepAtoms e.appArg! (sepAtoms e.appFn!.appArg! acc)
  else if e.isConstOf ``SepLogic.PCM.pemp then acc
  else acc.push e

def mkSep (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then mkConst ``SepLogic.PCM.pemp
  else
    atoms.pop.foldr (fun a acc => mkApp2 (mkConst ``SepLogic.PCM.psep) a acc) atoms.back!

/-! ## 2. Ghost instantiation by unification -/

/-- The atoms of an assertion, seeing through reducible definitions (an `abbrev` that names a
group of atoms). -/
partial def sepAtomsR (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``SepLogic.PCM.psep 2 then
    sepAtomsR e.appArg! (← sepAtomsR e.appFn!.appArg! acc)
  else if e.isConstOf ``SepLogic.PCM.pemp then return acc
  else if e.getAppFn.isMVar then return acc.push e
  else
    let e' ← whnfR e
    if e'.isAppOfArity ``SepLogic.PCM.psep 2 || e'.isConstOf ``SepLogic.PCM.pemp then
      sepAtomsR e' acc
    else return acc.push e

/-- An assertion with the reducible definitions that name groups of atoms unfolded and
`(fun b => …) b` reduced; the tree of `∗` is kept, so the result is definitionally the same. -/
partial def flattenAssertion (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``SepLogic.PCM.psep 2 then
    return mkApp2 e.getAppFn (← flattenAssertion e.appFn!.appArg!) (← flattenAssertion e.appArg!)
  else if e.getAppFn.isMVar then return e
  else
    let e' ← whnfR e
    if e'.isAppOfArity ``SepLogic.PCM.psep 2 then flattenAssertion e' else return e

/-- Flatten the assertion of the goal `PCMSt m A F` and of every hypothesis of that form. -/
def flattenStates (g : MVarId) : MetaM MVarId := g.withContext do
  let flat (t : Expr) : MetaM (Option Expr) := do
    let t := (← instantiateMVars t).consumeMData
    unless t.isAppOfArity ``SepLogic.PCM.PCMSt 3 do return none
    let a := t.getAppArgs
    let a1 ← flattenAssertion a[1]!
    return if a1 == a[1]! then none else some (mkAppN t.getAppFn #[a[0]!, a1, a[2]!])
  let mut g := g
  if let some t ← flat (← g.getType) then g ← g.replaceTargetDefEq t
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if let some t ← flat d.type then g ← g.replaceLocalDeclDefEq d.fvarId t
  return g

/-- Unify every atom of `rhs` that still contains a metavariable with the first atom of `lhs`
it matches.

An atom is compared argument by argument: arguments without metavariables must agree up to
reducible unfolding (cheap, and never unfolds the atoms themselves, which is what makes a
failed comparison of two atoms expensive); the others are unified. -/
def unifyAtoms (lhs rhs : Array Expr) : MetaM Unit := do
  for r in rhs do
    let r ← instantiateMVars r
    unless r.hasExprMVar do continue
    if r.getAppFn.isMVar then continue
    for l in lhs do
      unless l.getAppFn == r.getAppFn && l.getAppNumArgs == r.getAppNumArgs do continue
      let pairs := r.getAppArgs.zip l.getAppArgs
      let st ← saveState
      let mut ok := true
      for (a, b) in pairs do
        unless a.hasExprMVar do
          unless ← withReducible (isDefEq a b) do
            ok := false
            break
      if ok then
        for (a, b) in pairs do
          if (← instantiateMVars a).hasExprMVar then
            unless ← isDefEq a b do
              ok := false
              break
      if ok then break else st.restore

/-- `pcm_unify` instantiates ghost variables. On `L ⊢ R` it unifies the atoms of `R` that
contain metavariables with atoms of `L`; on `PCMSt m R F` it takes `L` from the current
assertion about `m`. It never closes the goal: follow it with `pcm_cancel` or `pcm_frame`. -/
elab "pcm_unify" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``SepLogic.PCM.Entails 2 then
    unifyAtoms (← sepAtomsR t.appFn!.appArg!) (← sepAtomsR t.appArg!)
  else if t.isAppOfArity ``SepLogic.PCM.PCMSt 3 then
    let a := t.getAppArgs
    let some (_, lhs, _) ← findState? g a[0]! |
      throwError "pcm_unify: no assertion about this memory in the context"
    unifyAtoms (← sepAtomsR lhs) (← sepAtomsR a[1]!)
  else
    throwError "pcm_unify: expected `L ⊢ R` or `PCMSt m R F`"

/-- `pcm_flatten` unfolds, in the goal `PCMSt m A F` and in every such hypothesis, the
reducible definitions that name groups of atoms, so that the frame solver sees the atoms. -/
elab "pcm_flatten" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← flattenStates g]

/-! ## 3. Joining paths -/

/-- A path that reached the end of a join statement. -/
structure Leaf where
  goal : MVarId
  view : WPView
  hSt : FVarId
  atoms : Array Expr
  frame : Expr
  /-- The hypothesis standing for the merged goal, as this path sees it. -/
  jc : Expr
  deriving Inhabited

/-- A join variable: a placeholder free variable, its type, and its value on each path. -/
structure Ghost where
  fvar : Expr
  ty : Expr
  lvl : Level
  insts : Array Expr
  deriving Inhabited

structure JoinConfig where
  /-- Allow a join variable to stand for the identity of a memory block. Off by default: after
  such a join nothing is known to be owned at the pointer. -/
  joinBlocks : Bool := false
  /-- At most this many path facts are recorded per merged path. -/
  maxFacts : Nat := 12

/-- A term that means the same on every path: built from variables every path still has. -/
def closedIn (shared : FVarIdSet) (e : Expr) : Bool :=
  !e.hasExprMVar && !e.hasAnyFVar (fun f => !shared.contains f)

abbrev JoinM := ReaderT (FVarIdSet × JoinConfig) (StateT (Array Ghost) MetaM)

def isBlockIdTy (ty : Expr) : Bool :=
  ty.consumeMData.isConstOf ``Machine.BlockId

def mkGhost (es : Array Expr) (ty : Expr) : JoinM Expr := do
  let (shared, cfg) ← read
  let ty ← instantiateMVars ty
  unless closedIn shared ty do throwError "join: the type of a differing value is local to a path"
  if !cfg.joinBlocks && isBlockIdTy ty then
    throwError "join: the paths differ in the identity of a memory block"
  for e in es do
    if e.hasLooseBVars then throwError "join: the paths differ under a binder"
  for g in (← get) do
    if g.insts == es then return g.fvar
  let fv := mkFVar (← mkFreshFVarId)
  let lvl ← getLevel ty
  modify (·.push { fvar := fv, ty := ty, lvl := lvl, insts := es })
  return fv

/-- The terms are the same on every path: syntactically, or, for terms every path can state,
up to reducible unfolding (a type written `d.ty` on one path and `.int .u64` on another). -/
def sameOnAllPaths (es : Array Expr) : JoinM Bool := do
  let (shared, _) ← read
  let e0 := es[0]!
  if es.all (· == e0) then return true
  unless es.all (fun e => closedIn shared e && !e.hasLooseBVars) do return false
  -- an offset written `o + 0` on one path and `o` on another is the same number
  let isNat ← try pure ((← whnfR (← inferType e0)).isConstOf ``Nat) catch _ => pure false
  for e in es do
    let eq ← try (if isNat then isDefEq e e0 else withReducible (isDefEq e e0))
      catch _ => pure false
    unless eq do return false
  return true

/-- Anti-unification of one term per path: where the paths agree the term is kept, where they
differ a join variable is introduced (the same one for the same tuple of values). -/
partial def antiUnify (es : Array Expr) (ty? : Option Expr) : JoinM Expr := do
  let (shared, _) ← read
  let es := es.map (·.consumeMData)
  let e0 := es[0]!
  if ← sameOnAllPaths es then
    if closedIn shared e0 then return e0
    throwError "join: a term the paths agree on is local to a path"
  -- binders: the same binder on every path, differing only inside
  if e0.isForall && es.all (·.isForall) then
    let d ← antiUnify (es.map (·.bindingDomain!)) none
    let b ← antiUnify (es.map (·.bindingBody!)) none
    return .forallE e0.bindingName! d b e0.bindingInfo!
  if e0.isLambda && es.all (·.isLambda) then
    let d ← antiUnify (es.map (·.bindingDomain!)) none
    let b ← antiUnify (es.map (·.bindingBody!)) none
    return .lam e0.bindingName! d b e0.bindingInfo!
  let f0 := e0.getAppFn
  let n0 := e0.getAppNumArgs
  if n0 > 0 && f0.isConst && es.all (fun e => e.getAppFn == f0 && e.getAppNumArgs == n0) then
    let argss := es.map (·.getAppArgs)
    let info ← getFunInfoNArgs f0 n0
    let mut decomposable := info.paramInfo.size == n0
    -- An argument later arguments depend on (the kind of an integer value) must be the same on
    -- every path. Paths may write it differently (`IntKind.u32` on one, the result type of an
    -- operation, `IntKind.u32.usualArith IntKind.i32.promote`, on another): closed terms are
    -- compared by evaluation, and the evaluated form is the one the merged goal states.
    let mut evaluated : Array (Option Expr) := Array.replicate n0 none
    if decomposable then
      for i in [0:n0] do
        let col := argss.map (·[i]!)
        if info.paramInfo[i]!.hasFwdDeps && !(← sameOnAllPaths col) then
          let ground := col.all fun e => !e.hasFVar && !e.hasExprMVar && !e.hasLooseBVars
          let same ← if ground then
              (try col.allM (fun e => isDefEq e col[0]!) catch _ => pure false)
            else pure false
          if same then evaluated := evaluated.set! i (some (← reduce col[0]!))
          else decomposable := false
    if decomposable then
      let mut newArgs : Array Expr := #[]
      -- the arguments of the first path, with the evaluated form where one was computed
      let mut firstArgs : Array Expr := #[]
      for i in [0:n0] do
        let col := argss.map (·[i]!)
        if let some e := evaluated[i]! then
          newArgs := newArgs.push e
          firstArgs := firstArgs.push e
          continue
        firstArgs := firstArgs.push col[0]!
        if ← sameOnAllPaths col then
          unless closedIn shared col[0]! do
            throwError "join: a term the paths agree on is local to a path"
          newArgs := newArgs.push col[0]!
        else
          let dom ← try
              let prefixArgs := firstArgs.extract 0 i
              if prefixArgs.any (·.hasLooseBVars) then pure none
              else
                let fTy ← whnf (← inferType (mkAppN f0 prefixArgs))
                pure (if fTy.isForall && !fTy.bindingDomain!.hasLooseBVars
                  then some fTy.bindingDomain! else none)
            catch _ => pure none
          newArgs := newArgs.push (← antiUnify col dom)
      return mkAppN f0 newArgs
  -- an application of something other than a constant (a `fun`, a hypothesis): part by part
  if e0.isApp && !f0.isConst && es.all (fun e => e.isApp && e.getAppNumArgs == n0) then
    let f ← antiUnify (es.map (·.appFn!)) none
    let a ← antiUnify (es.map (·.appArg!)) none
    return mkApp f a
  if e0.hasLooseBVars then throwError "join: the paths differ under a binder"
  let ty ← match ty? with
    | some ty => pure ty
    | none => inferType e0
  -- A machine value written as a constructor on one path and as a function that computes one
  -- on another (`Val.int k v` and `ofIntCast k i`): expose the constructor on every path, so
  -- that the merged value is still an integer of a known kind.
  if ty.consumeMData.isConstOf ``Machine.Val && es.all (!·.hasLooseBVars) then
    let es' ← es.mapM fun e => (try whnfD e catch _ => pure e)
    let h0 := es'[0]!.getAppFn
    if es' != es && h0.isConst && (← isConstructorApp es'[0]!) &&
        es'.all (fun e => e.getAppFn == h0 && e.getAppNumArgs == es'[0]!.getAppNumArgs) then
      return ← antiUnify es' (some ty)
  mkGhost es ty

/-- Pair the atoms of every path with the atoms of the first path: same head, and among the
candidates the one that agrees in most arguments. Returns, per atom of the first path, one
atom of each path. -/
def matchAtoms (leaves : Array Leaf) : MetaM (Array (Array Expr)) := do
  let template := leaves[0]!.atoms
  for l in leaves do
    unless l.atoms.size == template.size do
      throwError "join: the paths own different numbers of atoms"
  let mut columns : Array (Array Expr) := template.map (fun a => #[a])
  for j in [1:leaves.size] do
    let mut pool := leaves[j]!.atoms.toList
    let mut picked : Array (Option Expr) := Array.replicate template.size none
    -- exact matches first, so that partial matches cannot steal them
    for t in [0:template.size] do
      if pool.contains template[t]! then
        picked := picked.set! t (some template[t]!)
        pool := pool.erase template[t]!
    for t in [0:template.size] do
      if picked[t]!.isSome then continue
      let a := template[t]!
      let mut best : Option (Expr × Nat) := none
      for b in pool do
        if b.getAppFn == a.getAppFn && b.getAppNumArgs == a.getAppNumArgs then
          let score := (a.getAppArgs.zip b.getAppArgs).foldl
            (fun acc (x, y) => if x == y then acc + 1 else acc) 0
          match best with
          | some (_, s) => if score > s then best := some (b, score)
          | none => best := some (b, score)
      match best with
      | some (b, _) =>
        picked := picked.set! t (some b)
        pool := pool.erase b
      | none => throwError "join: an atom of one path has no counterpart on another"
    columns := columns.mapIdx fun t col => col.push (picked[t]!.get!)
  return columns

def mkAnd (ps : Array Expr) : Expr :=
  if ps.isEmpty then mkConst ``True
  else ps.pop.foldr (fun p acc => mkApp2 (mkConst ``And) p acc) ps.back!

def mkAndIntro (ps pfs : Array Expr) : Expr :=
  if ps.isEmpty then mkConst ``True.intro
  else Id.run do
    let mut ty := ps.back!
    let mut pf := pfs.back!
    for i in [0:ps.size - 1] do
      let j := ps.size - 2 - i
      pf := mkApp4 (mkConst ``And.intro) ps[j]! ty pfs[j]! pf
      ty := mkApp2 (mkConst ``And) ps[j]! ty
    return pf

def mkOr (ps : List Expr) : Expr :=
  match ps with
  | [] => mkConst ``False
  | [p] => p
  | p :: rest => mkApp2 (mkConst ``Or) p (mkOr rest)

def mkOrInj (ps : List Expr) (j : Nat) (pf : Expr) : Expr :=
  match ps, j with
  | [_], _ => pf
  | p :: rest, 0 => mkApp3 (mkConst ``Or.inl) p (mkOr rest) pf
  | p :: rest, j + 1 => mkApp3 (mkConst ``Or.inr) p (mkOr rest) (mkOrInj rest j pf)
  | [], _ => pf

def natLit (n : Nat) : Expr := mkRawNatLit n

/-- The propositional hypotheses of a goal other than assertions about memory. -/
def propHyps (g : MVarId) : MetaM (Array LocalDecl) :=
  g.withContext do
    let mut acc : Array LocalDecl := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOf ``SepLogic.PCM.PCMSt then continue
      if ← isProp ty then acc := acc.push (d.setType ty)
    return acc

/-- The continuation written without its join mark. -/
def unmarkedK (k : Expr) : Expr :=
  let k := k.consumeMData
  if k.isAppOfArity ``SepLogic.PCM.JoinExit 1 then k.appArg! else k

/-- Write `e`, a term of path `j`, with join variables: every subterm that is the value of one
of the first `upTo` join variables on that path is replaced by the variable. -/
def viaGhosts (ghosts : Array Ghost) (upTo j : Nat) (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.hasLooseBVars then none
    else (ghosts.extract 0 upTo).findSome? fun h => if h.insts[j]! == sub then some h.fvar else none

/-- Merge the paths `leaves`, all at the end of the same `if` or `switch`, into one goal.

The merged goal is stated without reference to any one path: it quantifies over the variables
and hypotheses every path still has, over one join variable per value the paths disagree on,
and over the hypotheses that exist on every path but mention such values (their statements
are anti-unified with the same join variables, so that for instance the function's return
continuation talks about the merged heap). Each path then instantiates it.

Throws if the paths cannot be merged; the caller restores the proof state. -/
def joinLeaves (cfg : JoinConfig) (T hc : Expr) (leaves : Array Leaf) : TacticM MVarId := do
  let lctxs ← leaves.mapM fun l => do pure (← l.goal.getDecl).lctx
  -- what every path still has, unchanged
  let mut shared : FVarIdSet := {}
  let mut sharedDecls : Array LocalDecl := #[]
  for d in lctxs[0]! do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOf ``SepLogic.PCM.PCMSt then continue
    unless lctxs.all (fun lc => match lc.find? d.fvarId with
        | some d' => d'.type == d.type
        | none => false) do continue
    if closedIn shared ty then
      shared := shared.insert d.fvarId
      sharedDecls := sharedDecls.push (d.setType ty)
  -- hypotheses of the first path that are not shared, with a counterpart on every other path
  let hyps ← leaves.mapM fun l => propHyps l.goal
  let mut hypCols : Array (Array LocalDecl) := #[]
  let mut used : Array (Array FVarId) := leaves.map fun _ => #[]
  for d0 in hyps[0]! do
    if shared.contains d0.fvarId then continue
    let mut col : Array LocalDecl := #[d0]
    for j in [1:leaves.size] do
      let cands := (hyps[j]!.filter fun d =>
        !shared.contains d.fvarId && !used[j]!.contains d.fvarId).reverse
      let pick :=
        match cands.find? (fun d => d.type == d0.type) with
        | some d => some d
        | none => cands.find? fun d =>
            d.userName.eraseMacroScopes == d0.userName.eraseMacroScopes &&
            ((d.type.isForall && d0.type.isForall) ||
              (!d.type.isForall && !d0.type.isForall && d.type.getAppFn == d0.type.getAppFn))
      match pick with
      | some d => col := col.push d
      | none => break
    if col.size == leaves.size then
      hypCols := hypCols.push col
      used := used.mapIdx fun j u => u.push col[j]!.fvarId
    else if pcm.big.trace.get (← getOptions) && d0.type.isForall then
      logInfo m!"PCM_JOIN_DROPPED {d0.userName}: no counterpart on path {col.size}"
  let v0 := leaves[0]!.view
  let columns ← matchAtoms leaves
  -- anti-unify the goal, the heap, the frame and the hypotheses with one set of join variables
  let ((goalParts, template, frame, hypTys), ghosts) ← leaves[0]!.goal.withContext <|
    (do
      let part (f : WPView → Expr) : JoinM Expr := antiUnify (leaves.map fun l => f l.view) none
      let goalParts ← #[(·.prog), (·.cfg), (·.ext), (·.n), (·.env), (·.blks),
        (fun v => unmarkedK v.k), (·.post)].mapM part
      let template ← columns.mapM fun col => antiUnify col none
      let frame ← antiUnify (leaves.map (·.frame)) none
      let mut hypTys : Array (Option Expr) := #[]
      for col in hypCols do
        let saved ← get
        let r ← try (some <$> antiUnify (col.map (·.type)) none)
          catch e => (do
            set saved
            if pcm.big.trace.get (← getOptions) then
              logInfo m!"PCM_JOIN_DROPPED {col[0]!.userName}: {e.toMessageData}"
            pure none)
        hypTys := hypTys.push r
      return (goalParts, template, frame, hypTys)
      : JoinM _).run (shared, cfg) |>.run #[]
  let keptHyps := (hypCols.zip hypTys).filterMap fun (col, ty?) => ty?.map fun ty => (col, ty)
  let usedHyp (j : Nat) (f : FVarId) : Bool := keptHyps.any fun (col, _) => col[j]!.fvarId == f
  let ghostFVars := ghosts.map (·.fvar)
  let sharedG : FVarIdSet := ghosts.foldl (fun acc g => acc.insert g.fvar.fvarId!) shared
  -- what each path knows that the merged goal forgets: the value of each join variable
  -- (possibly in terms of earlier join variables) and its own hypotheses
  let eqRhs (gi j : Nat) : Option Expr :=
    let v := ghosts[gi]!.insts[j]!
    if closedIn shared v then some v
    else
      let v' := viaGhosts ghosts gi j v
      if closedIn sharedG v' then some v' else none
  let mut facts : Array (Array (Expr × Expr)) := #[]
  for j in [0:leaves.size] do
    let mut acc : Array (Expr × Expr) := #[]
    for d in hyps[j]! do
      if acc.size ≥ cfg.maxFacts then break
      if shared.contains d.fvarId || usedHyp j d.fvarId then continue
      if d.type.isForall || d.type.isAppOf ``SepLogic.PCM.JoinFact then continue
      let ty := if closedIn shared d.type then d.type else viaGhosts ghosts ghosts.size j d.type
      unless closedIn sharedG ty do continue
      if sharedDecls.any (·.type == ty) || acc.any (·.1 == ty) then continue
      acc := acc.push (ty, d.toExpr)
    facts := facts.push acc
  let altProps (inst : Expr → Expr) (j : Nat) : Array Expr :=
    ((List.range ghosts.size).toArray.filterMap fun gi =>
      (eqRhs gi j).map fun rhs =>
        let g := ghosts[gi]!
        mkApp3 (mkConst ``Eq [g.lvl]) g.ty (inst g.fvar) (inst rhs)) ++
      facts[j]!.map fun f => inst f.1
  let altsWith (inst : Expr → Expr) : List Expr := (List.range leaves.size).map fun j =>
    let ps := altProps inst j
    mkApp2 (mkConst ``SepLogic.PCM.JoinAlt) (natLit ps.size) (mkAnd ps)
  let hasFact := !(altsWith id).all fun a => a.appArg!.isConstOf ``True
  let sharedFVars := sharedDecls.map (·.toExpr)
  let contTy ← leaves[0]!.goal.withContext do
    let memTy ← inferType v0.m
    let osTy ← inferType v0.os
    let ghostDecls := ghosts.mapIdx fun i g =>
      (Name.mkSimple s!"_jv{i}", fun (_ : Array Expr) => (pure g.ty : TacticM Expr))
    withLocalDeclsD ghostDecls fun gvs => do
      let inst (e : Expr) := e.replaceFVars ghostFVars gvs
      let hypDecls := keptHyps.map fun (col, ty) =>
        (col[0]!.userName, fun (_ : Array Expr) => (pure (inst ty) : TacticM Expr))
      withLocalDeclsD hypDecls fun hs =>
        withLocalDeclD `_mJ memTy fun m' => withLocalDeclD `_osJ osTy fun os' => do
          let gp := goalParts.map inst
          let wp := mkAppN v0.wpFn #[gp[0]!, gp[1]!, gp[2]!, gp[3]!,
            mkAppN v0.runFn #[v0.ctrl, gp[4]!, gp[5]!, m', os', gp[6]!], gp[7]!]
          let stTy := mkApp3 (mkConst ``SepLogic.PCM.PCMSt) m' (mkSep (template.map inst))
            (inst frame)
          let body ←
            if hasFact then
              let factTy := mkApp2 (mkConst ``SepLogic.PCM.JoinFact) (natLit leaves.size)
                (mkOr (altsWith inst))
              mkArrow factTy (← mkArrow stTy wp)
            else mkArrow stTy wp
          mkForallFVars (sharedFVars ++ gvs ++ hs ++ #[m', os']) body
  if contTy.hasFVar || contTy.hasExprMVar then
    throwError "join: the merged goal mentions something local to a path"
  -- anti-unification rewrites inside types; make sure the statement still type-checks
  check contTy
  -- the merged goal keeps, hidden, the merged goals of the statements around this one
  let mut outer : LocalContext := {}
  for d in lctxs[0]! do
    if d.kind == .implDetail && d.userName == joinHypName && d.toExpr != leaves[0]!.jc &&
        lctxs.all (·.contains d.fvarId) then
      outer := outer.addDecl d
  T.mvarId!.assign contTy
  -- The merged goal is stated closed, but it is proved in a context that still has the shared
  -- variables themselves: a path that goes on from here and a path that never came through
  -- this join then agree on them where the statement around this one ends.
  let mut restCtx := outer
  for d in sharedDecls do restCtx := restCtx.addDecl d
  let restTy ← instantiateForall contTy sharedFVars
  let rest ← mkFreshExprMVarAt restCtx #[] restTy (kind := .syntheticOpaque) (userName := `join)
  let cont ← withLCtx restCtx #[] <| mkLambdaFVars sharedFVars rest
  hc.mvarId!.assign cont
  -- every path instantiates the merged goal
  for j in [0:leaves.size] do
    let leaf := leaves[j]!
    let pf ← leaf.goal.withContext do
      let insts := ghosts.map (·.insts[j]!)
      let inst (e : Expr) := e.replaceFVars ghostFVars insts
      let some (_, cur, _) ← findState? leaf.goal leaf.view.m |
        throwError "join: a path lost its assertion"
      let merged := mkSep (template.map inst)
      -- the usual case: the path owns the merged heap as written, atom for atom
      let stPf ←
        if ← withReducible (isDefEq cur merged) then pure (mkFVar leaf.hSt)
        else
          let ent ← mkFreshExprSyntheticOpaqueMVar
            (mkApp2 (mkConst ``SepLogic.PCM.Entails) cur merged)
          setGoals [ent.mvarId!]
          evalTactic (← `(tactic| pcm_cancel))
          unless (← getGoals).isEmpty do
            throwError "join: a path does not entail the merged heap"
          mkAppM ``SepLogic.PCM.PCMSt.conseq #[mkFVar leaf.hSt, ent]
      let mut args := sharedFVars ++ insts ++ keptHyps.map (fun (col, _) => col[j]!.toExpr) ++
        #[leaf.view.m, leaf.view.os]
      if hasFact then
        let ps := altProps inst j
        let eqPfs := (List.range ghosts.size).toArray.filterMap fun gi =>
          (eqRhs gi j).map fun _ =>
            let g := ghosts[gi]!
            mkApp2 (mkConst ``Eq.refl [g.lvl]) g.ty g.insts[j]!
        let pfs := eqPfs ++ facts[j]!.map (·.2)
        args := args.push (mkOrInj (altsWith inst) j (mkAndIntro ps pfs))
      let pf := mkAppN leaf.jc (args.push stPf)
      check pf
      unless ← isDefEq (← inferType pf) (← leaf.goal.getType) do
        throwError "join: the merged goal does not fit a path"
      pure pf
    leaf.goal.assign pf
  let names := (List.range ghosts.size).map (fun i => Name.mkSimple s!"_jv{i}") ++
    keptHyps.toList.map (fun (col, _) => col[0]!.userName) ++ [`_mJ, `_osJ] ++
    (if hasFact then [`_hjoin] else []) ++ [`_hSt]
  let (_, g) ← rest.mvarId!.introN names.length names
  return g

/-! ## 4. Un-joining -/

/-- The newest join fact of a goal: `(hypothesis name, number of alternatives, their sizes)`. -/
def newestJoinFact? (g : MVarId) : MetaM (Option (Name × Array (Array Bool))) :=
  g.withContext do
    let mut res := none
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``SepLogic.PCM.JoinFact 2 then
        let some n := ty.getAppArgs[0]!.rawNatLit? | continue
        -- alternatives: right-nested `Or` of `JoinAlt k (…∧…)`
        let mut alts : Array (Array Bool) := #[]
        let mut cur := ty.getAppArgs[1]!
        for i in [0:n] do
          let alt := if i + 1 < n then cur.appFn!.appArg! else cur
          if i + 1 < n then cur := cur.appArg!
          let alt := alt.consumeMData
          let some k := alt.getAppArgs[0]!.rawNatLit? | continue
          -- components: right-nested `And`; record which are equations `x = v` with `x` local
          let mut comps : Array Bool := #[]
          let mut c := alt.getAppArgs[1]!
          for q in [0:k] do
            let comp := if q + 1 < k then c.appFn!.appArg! else c
            if q + 1 < k then c := c.appArg!
            comps := comps.push (comp.isAppOfArity ``Eq 3 && comp.getAppArgs[1]!.isFVar)
          alts := alts.push comps
        res := some (d.userName, alts)
    return res

/-- Case-split on the newest join fact: one goal per merged path, with the join variables
replaced by that path's values where they were recorded. -/
def unjoin (g : MVarId) : TacticM (Option (List MVarId)) := do
  let some (name, alts) ← newestJoinFact? g | return none
  -- build `rcases name with ⟨rfl, h, …⟩ | …`
  let altPats := alts.toList.map fun comps =>
    let pats := comps.toList.map fun isEq => if isEq then "rfl" else "_hjf"
    match pats with
    | [] => "_"
    | [p] => p
    | ps => "⟨" ++ ", ".intercalate ps ++ "⟩"
  let src := s!"rcases {name} with " ++ " | ".intercalate altPats
  let stx ← match Parser.runParserCategory (← getEnv) `tactic src with
    | .ok stx => pure stx
    | .error e => throwError "pcm_unjoin: {e}"
  setGoals [g]
  evalTactic stx
  return some (← getGoals)

/-! ## 5. The driver -/

structure BigConfig extends JoinConfig where
  /-- Merge the paths at the end of every `if` and `switch`. -/
  join : Bool := true
  /-- When a goal is stuck, try the case split recorded by the newest join. -/
  unjoin : Bool := true
  /-- Stop in front of the next `if`, `switch` or loop instead of entering it. -/
  stopAtBranch : Bool := false
  /-- Close a path as soon as its hypotheses equate two different constructors of a value
  (`Val.null = Val.ptr b o` after a NULL test on a pointer known to be valid). `pcm_steps`
  leaves such paths to the proof around it, so this is off where `pcm_big` stands in for it. -/
  prune : Bool := false
  /-- Close the side goals `P ⊢ fun _ => True` a run leaves (a postcondition that keeps
  nothing). -/
  closeTrivial : Bool := false
  /-- Where `pcm_step` cannot show that an arithmetic operation is defined, try
  `pcm_arith_step`, which uses the branch guards and the precondition. -/
  arith : Bool := false
  /-- Where an arithmetic operation cannot be shown defined, split on its condition
  (`pcm_arith_split`): the run goes on under the condition, and the path on which it fails is
  left open and reported with the condition (`need=`). -/
  explore : Bool := false
  /-- Try `pcm_step_ext` (`AutoStepExt.lean`: a member of a struct lvalue, a `_Bool` object)
  before `pcm_step`, and after it `pcm_step_bits` (`AutoBitField.lean`: a bit-field member)
  and `pcm_step_index` (`AutoIndex.lean`: an array element at an index that is not a
  literal). -/
  ext : Bool := false
  /-- At a call whose arguments are evaluated, try `pcm_call_step`, which uses the callee's
  theorem `PCMFnValid … "f" S` when the context holds one. -/
  call : Bool := false
  /-- A tactic tried on a goal the stepper cannot advance (a call that needs its callee's
  specification, a loop that needs its invariant). If it changes the goal the run goes on
  from what it leaves, inside the same joins. -/
  assist : Option Syntax := none
  maxSteps : Nat := 1000000

structure BigStats where
  steps : Nat := 0
  /-- `if`/`switch` statements entered. -/
  branches : Nat := 0
  /-- Of those, the ones whose paths were merged. -/
  joins : Nat := 0
  /-- Of those, the ones that at most one path left through the end. -/
  single : Nat := 0
  unjoins : Nat := 0
  /-- Stuck goals advanced by the user's tactic (`pcm_big with …`). -/
  assists : Nat := 0
  failedJoins : Array String := #[]
  /-- Milliseconds spent in single steps and in merging paths. -/
  stepMs : Nat := 0
  joinMs : Nat := 0

abbrev BigM := StateRefT BigStats TacticM

/-- The goal has a hypothesis equating two different constructors: close it. -/
def closeAbsurd (g : MVarId) : MetaM Bool := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let a ← whnfR ty.appFn!.appArg!
    let b ← whnfR ty.appArg!
    let some ca ← isConstructorApp? a | continue
    let some cb ← isConstructorApp? b | continue
    if ca.name == cb.name then continue
    let st ← saveState
    try
      let subgoals ← g.cases d.fvarId
      if subgoals.isEmpty then return true
      st.restore
    catch _ => st.restore
  return false

def tryStep (g : MVarId) (prune : Bool := false) (arith : Bool := false)
    (call : Bool := false) (explore : Bool := false) (ext : Bool := false) :
    BigM (Option (List MVarId)) := do
  let st ← (Tactic.saveState : TacticM _)
  let t0 ← IO.monoMsNow
  try
    let g ← promoteFieldFacts g
    setGoals [g]
    let st1 ← (Tactic.saveState : TacticM _)
    let errors : TacticM Nat := do
      return ((← Core.getMessageLog).toList.filter (·.severity == .error)).length
    let errs0 ← errors
    -- a side goal the stepper cannot discharge must fail the step, not be logged and admitted;
    -- a tactic block nested in the step logs its error instead of throwing it
    let run (t : TacticM (TSyntax `tactic)) (what : String) : TacticM Unit := do
      (st1.restore : TacticM Unit)
      setGoals [g]
      -- where arithmetic is reasoned about, an abstracted value keeps its definition
      withOptions (fun o => if arith then o.setBool `pcm.step.keepDefs true else o) <|
        Tactic.withoutRecover <| Term.withoutErrToSorry <| evalTactic (← t)
      if (← errors) > errs0 then throwError "{what} logged an error"
    -- the alternatives, each from the state before the step. The extension goes first: it
    -- fails at once anywhere but at its own positions, where the stepper either has no rule
    -- and fails only after a frame search (a `_Bool` object), or has a generic rule that
    -- leaves an offset it cannot use afterwards (a member of a struct lvalue).
    let mut alts : List (TacticM (TSyntax `tactic) × String) := []
    if ext then alts := alts ++ [(`(tactic| pcm_step_ext), "pcm_step_ext")]
    alts := alts ++ [(`(tactic| pcm_step), "pcm_step")]
    -- a bit-field member: the stepper has no rule there; after it, so that the reads of
    -- other members do not pay for the test
    if ext then alts := alts ++ [(`(tactic| pcm_step_bits), "pcm_step_bits")]
    -- an element of an array owned as a whole, at an index that is not a literal
    if ext then alts := alts ++ [(`(tactic| pcm_step_index), "pcm_step_index")]
    if arith then alts := alts ++ [(`(tactic| pcm_arith_step), "pcm_arith_step")]
    if call then alts := alts ++ [(`(tactic| pcm_call_step), "pcm_call_step")]
    if explore then alts := alts ++ [(`(tactic| pcm_arith_split), "pcm_arith_split")]
    let mut done := false
    let mut err? : Option Exception := none
    for (t, what) in alts do
      try
        run t what
        done := true
        break
      catch e =>
        if what == "pcm_step" then err? := some e
    unless done do
      match err? with
      | some e => throw e
      | none => throwError "no step"
    let gs ← getGoals
    let gs ← if prune then gs.filterM (fun g => do pure !(← closeAbsurd g)) else pure gs
    let gs ← gs.mapM (fun g => cleanStale g)
    -- the kind of a result as a constructor, not as the computation that gave it
    let gs ← if arith then gs.mapM (fun g => Arith.normKinds g) else pure gs
    let t1 ← IO.monoMsNow
    modify fun s => { s with steps := s.steps + 1, stepMs := s.stepMs + (t1 - t0) }
    if t1 - t0 ≥ 500 && pcm.big.trace.get (← getOptions) then
      let at_ ← match ← viewWP? (← g.getType) with
        | some v => pure (describeCtrl v.ctrl)
        | none => pure "side goal"
      logInfo m!"PCM_SLOW ms={t1 - t0} at={at_}"
    return some gs
  catch _ =>
    (st.restore : TacticM Unit)
    let t1 ← IO.monoMsNow
    modify fun s => { s with stepMs := s.stepMs + (t1 - t0) }
    return none

/-- The goal stands at the end of the innermost `if` or `switch` being executed. -/
def atExit (v : WPView) : Bool :=
  isNopCtrl v.ctrl && v.k.consumeMData.isAppOfArity ``SepLogic.PCM.JoinExit 1

/-- Remove the join mark from a goal at the end of its statement. -/
def unmark (g : MVarId) : MetaM MVarId := do
  let some v ← viewWP? (← g.getType) | return g
  g.replaceTargetDefEq (v.withK (unmarkedK v.k))

/-- A continuation without the join marks at its head. -/
partial def stripMarks (e : Expr) : Expr :=
  if e.isAppOfArity ``SepLogic.PCM.JoinExit 1 then stripMarks e.appArg! else e

/-- Remove every join mark from a goal that is handed back to the user. -/
def unmarkAll (g : MVarId) : MetaM MVarId := do
  let t ← instantiateMVars (← g.getType)
  let t' := t.replace fun e =>
    if e.isAppOfArity ``SepLogic.PCM.JoinExit 1 then some (stripMarks e) else none
  if t' == t then return g else g.replaceTargetDefEq t'

/-- What a path ends as: a goal the stepper cannot advance, or a goal at the end of the
enclosing `if`/`switch` (`.stmt .nop` at a marked continuation). -/
inductive Item where
  | stuck (g : MVarId)
  | exit (g : MVarId)

/-- Before a merge: a cell that one path holds without a value (`PointsToAny`, written on no
path yet or handed to a callee) and another with one (`PointsToRW`) is held without a value on
all of them. -/
def weakenForJoin (ends : Array MVarId) : MetaM (Array MVarId) := do
  let infos ← ends.mapM fun g => g.withContext do
    let some v ← viewWP? (← g.getType) | return none
    let some (h, a, _) ← findState? g v.m | return none
    return some (h, ← instantiateMVars a)
  let mut cells : Array Expr := #[]
  for i in infos do
    if let some (_, a) := i then
      for x in sepAtoms a do
        if x.isAppOfArity ``SepLogic.PCM.PointsToAny 4 && !cells.contains x then
          cells := cells.push x
  if cells.isEmpty then return ends
  (ends.zip infos).mapM fun (g, info) => do
    let some (h, a) := info | return g
    g.withContext do
      let some (_, hw) ← Call.weakenLeaves a cells | return g
      let prf ← mkAppM ``SepLogic.PCM.PCMSt.conseq #[mkFVar h, hw]
      let g ← g.assert `_hSt (← inferType prf) prf
      let (_, g) ← g.intro1P
      g.tryClear h

/-- Merge the paths at the end of a join statement, or keep them apart if they do not merge.
Returns what each path goes on as: the merged goal for the first of the merged paths and
nothing for the others, or each path's own goal. -/
def joinOrKeep (cfg : BigConfig) (T hc : Expr) (ends : List MVarId) :
    BigM (List (MVarId × Option MVarId)) := do
  modify fun s => { s with branches := s.branches + 1 }
  -- without a merge the hidden hypothesis is `True` and each path goes on by itself
  let keep (ends : List MVarId) : BigM (List (MVarId × Option MVarId)) := do
    let res ← ends.mapM fun g0 => do
      let g ← unmark g0
      let jc? := (← g.getDecl).lctx.findDecl? fun d => if d.type == T then some d.fvarId else none
      let g ← match jc? with
        | some f => g.tryClear f
        | none => pure g
      pure (g0, some g)
    T.mvarId!.assign (mkConst ``True)
    hc.mvarId!.assign (mkConst ``True.intro)
    return res
  match ends with
  | [] =>
    modify fun s => { s with single := s.single + 1 }
    keep []
  | [g] =>
    modify fun s => { s with single := s.single + 1 }
    keep [g]
  | first :: others =>
    let st ← (Tactic.saveState : TacticM _)
    try
      let leaves ← (← weakenForJoin ends.toArray).mapM fun g => do
        let some v ← viewWP? (← g.getType) | throwError "join: not a `WP` goal"
        let some (h, a, f) ← findState? g v.m | throwError "join: a path has no assertion"
        let some jc := (← g.getDecl).lctx.findDecl? fun d =>
            if d.type == T then some d.toExpr else none
          | throwError "join: a path lost the merged goal"
        pure ({ goal := g, view := v, hSt := h, atoms := sepAtoms a, frame := f, jc := jc } : Leaf)
      let t0 ← IO.monoMsNow
      let g ← joinLeaves cfg.toJoinConfig T hc leaves
      let t1 ← IO.monoMsNow
      modify fun s => { s with joins := s.joins + 1, joinMs := s.joinMs + (t1 - t0) }
      return (first, some g) :: others.map fun o => (o, none)
    catch e =>
      (st.restore : TacticM Unit)
      let msg ← e.toMessageData.toString
      modify fun s => { s with failedJoins := s.failedJoins.push msg }
      keep ends

/-- Run the goals until every path has finished, got stuck, or reached the end of the
enclosing `if`/`switch`. The result lists what the paths end as in the order a depth-first,
path-by-path execution visits them (the order `pcm_steps` leaves its goals in). -/
partial def run (cfg : BigConfig) (goals : List MVarId) : BigM (List Item) := do
  let mut work := goals
  let mut out : Array Item := #[]
  repeat
    let g :: rest := work | break
    work := rest
    if ← g.isAssigned then continue
    if (← get).steps > cfg.maxSteps then
      out := out.push (.stuck g)
      continue
    let some v ← viewWP? (← g.getType) |
      out := out.push (.stuck g)
      continue
    if atExit v then
      out := out.push (.exit g)
      continue
    if cfg.stopAtBranch && isBranchStmt v.ctrl then
      out := out.push (.stuck g)
      continue
    if cfg.join && isJoinStmt v.ctrl then
      let st ← (Tactic.saveState : TacticM _)
      -- `g := JoinCut ?hc (fun _pcm_join : ?T => ?body)`; `?T` is decided where the paths meet
      let (T, hc, body) ← g.withContext do
        -- declared in the empty context: the merged goal is a closed statement, and no
        -- variable of this goal may be taken to occur in the hidden hypothesis
        let T ← mkFreshExprMVarAt {} #[] (mkSort .zero) (kind := .syntheticOpaque)
        let hc ← mkFreshExprMVar T (kind := .syntheticOpaque)
        let G := v.withK (mkApp (mkConst ``SepLogic.PCM.JoinExit) v.k)
        let tag ← g.getTag
        withLocalDecl joinHypName .default T (kind := .implDetail) fun c => do
          let body ← mkFreshExprSyntheticOpaqueMVar G (tag := tag)
          g.assign (mkApp4 (mkConst ``SepLogic.PCM.JoinCut) T G hc (← mkLambdaFVars #[c] body))
          pure (T, hc, body.mvarId!)
      match ← tryStep body cfg.prune cfg.arith cfg.call cfg.explore cfg.ext with
      | none =>
        (st.restore : TacticM Unit)
        out := out.push (.stuck g)
      | some gs =>
        let inner ← run cfg gs
        let ends := inner.filterMap fun
          | .exit e => some e
          | .stuck _ => none
        let next ← joinOrKeep cfg T hc ends
        -- each path that goes on does so where a path-by-path execution would have it
        for item in inner do
          match item with
          | .stuck s => out := out.push (.stuck s)
          | .exit e =>
            match next.find? (·.1 == e) with
            | some (_, some g') => out := out ++ (← run cfg [g']).toArray
            | _ => pure ()
      continue
    match ← tryStep g cfg.prune cfg.arith cfg.call cfg.explore cfg.ext with
    | some gs => work := gs ++ work
    | none =>
      -- a stuck goal may be stuck only because a join forgot a fact
      let mut recovered := false
      if cfg.unjoin then
        let st ← (Tactic.saveState : TacticM _)
        match ← (try unjoin g catch _ => pure none) with
        | some cases =>
          let mut next : List MVarId := []
          let mut ok := !cases.isEmpty
          for c in cases do
            let c ← cleanStale c
            match ← tryStep c cfg.prune cfg.arith cfg.call cfg.explore cfg.ext with
            | some gs => next := next ++ gs
            | none => ok := false
          if ok then
            modify fun s => { s with unjoins := s.unjoins + 1 }
            work := next ++ work
            recovered := true
          else
            (st.restore : TacticM Unit)
        | none => (st.restore : TacticM Unit)
      -- or because it needs something only the user knows
      if !recovered then
        if let some tac := cfg.assist then
          let st ← (Tactic.saveState : TacticM _)
          let gs? ← (try
              setGoals [g]
              Tactic.withoutRecover <| evalTactic tac
              pure (some (← getGoals))
            catch _ => pure none : TacticM _)
          match gs? with
          | some gs =>
            if gs == [g] then (st.restore : TacticM Unit)
            else
              modify fun s => { s with assists := s.assists + 1 }
              work := (← gs.mapM fun g' => cleanStale g') ++ work
              recovered := true
          | none => (st.restore : TacticM Unit)
      unless recovered do out := out.push (.stuck g)
  return out.toList

/-- Report a run, one line per fact, in a form a script can read
(`tools … proof-driver segments` turns these lines into a ledger):

- `PCM_STUCK decl=<theorem> at=<where the goal stands>` for every goal left open, with
  `why=<what the call step misses>` when the goal stands at a call;
- `PCM_JOIN_SKIPPED decl=<theorem> reason=<why paths were not merged>`;
- `PCM_STATS decl=<theorem> steps=… branches=… joined=… single=… unjoins=… assists=… stuck=…
  step_ms=… join_ms=…`.

A run that closes every goal is silent unless `pcm.big.trace` is set. -/
def reportStuck (stuck : List MVarId) (stats : BigStats) : TacticM Unit := do
  if stuck.isEmpty && !(pcm.big.trace.get (← getOptions)) then return
  let decl := ((← Term.getDeclName?).getD `_unknown).toString
  let mut lines : Array String := #[]
  for g in stuck do
    let where_ ← match ← viewWP? (← g.getType) with
      | some v => pure (describeCtrl v.ctrl)
      | none => pure "side goal"
    -- at a call, say what the call step misses
    let mut why := ""
    if (where_.splitOn "under call").length > 1 then
      let st ← (Tactic.saveState : TacticM _)
      try
        setGoals [g]
        Tactic.withoutRecover <| Term.withoutErrToSorry <| evalTactic (← `(tactic| pcm_call_step))
      catch e =>
        let msg := ((← e.toMessageData.toString).replace "\n" " ").replace "pcm_call_step: " ""
        why := s!" why={msg.take 300}"
      (st.restore : TacticM Unit)
    -- on a path that reaches an undefined operation, say which condition would exclude it
    if let some c ← Arith.undefinedPath? g then
      why := s!" need={(← Arith.describeNeed g c).take 600}"
    lines := lines.push s!"PCM_STUCK decl={decl} at={where_}{why}"
  for m in stats.failedJoins do
    lines := lines.push s!"PCM_JOIN_SKIPPED decl={decl} reason={m.replace "\n" " "}"
  lines := lines.push <|
    s!"PCM_STATS decl={decl} steps={stats.steps} branches={stats.branches} " ++
    s!"joined={stats.joins} single={stats.single} unjoins={stats.unjoins} " ++
    s!"assists={stats.assists} " ++
    s!"stuck={stuck.length} step_ms={stats.stepMs} join_ms={stats.joinMs}"
  logInfo m!"{"\n".intercalate lines.toList}"

/-- Run the driver on all goals: the goals it could not finish, and the statistics. -/
def runBigCore (cfg : BigConfig) : TacticM (List MVarId × BigStats) :=
  -- a `switch` with a long list of cases is entered, not stopped at
  withOptions (fun o => o.setBool `pcm.step.longSwitch true) do
  let goals ← getGoals
  let (items, stats) ← (run cfg goals).run {}
  let stuck ← items.mapM fun
    | .stuck g => Seg.unmarkAll g
    | .exit g => Seg.unmarkAll g
  -- a postcondition that keeps nothing: `P ⊢ fun _ => True`
  let stuck ← if cfg.closeTrivial then
      stuck.filterM fun g => do
        let ty := (← instantiateMVars (← g.getType)).consumeMData
        unless ty.isAppOfArity ``SepLogic.PCM.Entails 2 do return true
        let st ← (Tactic.saveState : TacticM _)
        try
          setGoals [g]
          Tactic.withoutRecover <| evalTactic (← `(tactic| exact fun _ _ => trivial))
          pure !(← getGoals).isEmpty
        catch _ =>
          (st.restore : TacticM Unit)
          -- a postcondition that hands a written cell back without its value
          try
            setGoals [g]
            Tactic.withoutRecover <| evalTactic (← `(tactic| (pcm_weaken_any; pcm_cancel; done)))
            pure !(← getGoals).isEmpty
          catch _ =>
            (st.restore : TacticM Unit)
            -- the same, where the two sides write one offset as `o` and as `o + 0`
            try
              setGoals [g]
              Tactic.withoutRecover <| evalTactic (← `(tactic|
                (simp only [Nat.add_zero]; pcm_weaken_any; pcm_cancel; done)))
              pure !(← getGoals).isEmpty
            catch _ =>
              (st.restore : TacticM Unit)
              pure true
    else pure stuck
  return (stuck, stats)

def runBig (cfg : BigConfig) : TacticM Unit := do
  let (stuck, stats) ← runBigCore cfg
  setGoals stuck
  reportStuck stuck stats

end Seg

/-! ## 6. Segments stated on their own -/

/-- Prove that a control state is one of the abnormal exits a segment declares. -/
syntax "pcm_seg_exit_mem" : tactic
macro_rules
  | `(tactic| pcm_seg_exit_mem) => `(tactic| first
    | exact SepLogic.PCM.SegExit.brk_intro
    | exact SepLogic.PCM.SegExit.cont_intro
    | exact SepLogic.PCM.SegExit.retVoid_intro
    | exact SepLogic.PCM.SegExit.retVal_intro _
    | exact SepLogic.PCM.SegExit.ret_intro
    | exact SepLogic.PCM.SegExit.or_inl (by pcm_seg_exit_mem)
    | exact SepLogic.PCM.SegExit.or_inr (by pcm_seg_exit_mem))

namespace Seg

open Lean Meta Elab Tactic

set_option hygiene false in
/-- Close a goal that stands at an exit of the segment being proved: the end of its statements
(`_hsegN`) or one of its declared abnormal exits (`_hsegX`). -/
def closeSegExit (g : MVarId) : TacticM Bool := do
  let some v ← viewWP? (← g.getType) | return false
  let st ← Tactic.saveState
  try
    setGoals [g]
    if isNopCtrl v.ctrl then
      evalTactic (← `(tactic| refine' _hsegN _ _ _ ?_))
    else
      evalTactic (← `(tactic| first
        | refine' _hsegX _ _ (by pcm_seg_exit_mem) _ _ ?_
        | refine' SepLogic.PCM.WP.exit_stmts_swap (by constructor)
            (_hsegX _ _ (by pcm_seg_exit_mem) _ _ ?_)))
    -- the exit's assertion, then whatever the exit quantifies over
    let gs ← getGoals
    let mut rest : List MVarId := []
    for g' in gs do
      if (← instantiateMVars (← g'.getType)).isAppOf ``SepLogic.PCM.PCMSt then
        setGoals [g']
        evalTactic (← `(tactic| ((try dsimp only); (try pcm_unify); pcm_close_post)))
        unless (← getGoals).isEmpty do throwError "open exit"
      else rest := rest ++ [g']
    for g' in rest do
      unless ← g'.isAssigned do
        setGoals [g']
        evalTactic (← `(tactic| first | exact () | assumption | exact default))
    return true
  catch _ =>
    st.restore
    return false

end Seg

set_option hygiene false in
/-- **Prove a segment.** On a goal `SegValid prog cfg ext env s ss P Q X`: run the statements
with `pcm_big` and close every path that reaches the end of the segment or one of its declared
abnormal exits. A path that stops anywhere else is left as a goal and reported. -/
elab "pcm_seg" t:(" with " tacticSeq)? : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    intro _n _blks _m _os _rest _k _F _Φ _hSt _hsegN _hsegX
    try simp only [List.cons_append, List.nil_append]
    try dsimp only at _hSt _hsegN)))
  let assist : Option Lean.Syntax := t.map fun stx => stx.raw[1]
  let (stuck, stats) ← Seg.runBigCore { assist := assist }
  let mut left : List Lean.MVarId := []
  for g in stuck do
    unless ← Seg.closeSegExit g do left := left ++ [g]
  Lean.Elab.Tactic.setGoals left
  Seg.reportStuck left stats

set_option hygiene false in
/-- **Use a segment.** `pcm_cut h` applies `h : SegValid …` to the statements the goal is about
to run. The segment's precondition is carved out of the current assertion (ghost arguments left
as `_` in `h` are found by matching atoms) and everything else is framed. It leaves one goal
after the segment (assertion `_hSt`) and, unless the segment has no abnormal exit, one goal for
them (`_hx` says which exit; split it with `pcm_exit_cases`). -/
macro "pcm_cut " h:term : tactic => `(tactic| (
  first
  | refine SepLogic.PCM.SegValid.cut_normal $h (by pcm_flatten; (try pcm_unify); pcm_get_st)
      (fun _b _m' _os' _hSt => ?_)
  | refine SepLogic.PCM.SegValid.cut $h (by pcm_flatten; (try pcm_unify); pcm_get_st)
      (fun _b _m' _os' _hSt => ?_) (fun _c _Qx _hx _m' _os' _hSt => ?_)
  all_goals pcm_flatten))

set_option hygiene false in
/-- Split the abnormal-exit hypothesis `_hx` left by `pcm_cut` into one goal per exit. -/
syntax "pcm_exit_cases" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pcm_exit_cases) => `(tactic| first
    | (obtain ⟨rfl, rfl⟩ := _hx)
    | (obtain ⟨_v, rfl, rfl⟩ := _hx)
    | (rcases _hx with _hx | _hx <;> pcm_exit_cases))

/-- **Symbolic execution for large bodies.** Like `pcm_steps`, but the paths through every
`if` and `switch` are merged where the statement ends, the context keeps only the current
assertion, and a goal that stays open is reported as a `PCM_STUCK` line. -/
elab "pcm_big" : tactic => Seg.runBig {}

/-- `pcm_big with tac`: `pcm_big`, and where the stepper cannot go on (a call that needs its
callee's specification, a loop that needs its invariant) `tac` is tried on that goal. If `tac`
changes the goal the run resumes from what it leaves, so the joins around it still happen. -/
elab "pcm_big" " with " t:tacticSeq : tactic => Seg.runBig { assist := some t }

/-- `pcm_run`: `pcm_big` for a proof written from scratch. It also closes a path whose
hypotheses equate two different constructors of a value (the "valid pointer" side of a NULL
test on `NULL`, and the other way round), proves from the guards and the precondition that a
signed operation is defined (`pcm_arith_step`), steps over a call whose callee has a theorem
`PCMFnValid … "f" S` in the context (`pcm_call_step`), and closes the side goals
`P ⊢ fun _ => True`. -/
elab "pcm_run" : tactic =>
  Seg.runBig { prune := true, closeTrivial := true, arith := true, call := true, ext := true }

/-- `pcm_explore`: `pcm_run` that does not stop at an arithmetic operation it cannot show
defined. It splits on the operation's condition, goes on under it, and leaves the other path
open: the `PCM_STUCK … need=…` lines of the report are the arithmetic facts a precondition has
to provide (each with the guards of its path as premises). With those facts in the context
`pcm_run` proves the body. -/
elab "pcm_explore" : tactic =>
  Seg.runBig
    { prune := true, closeTrivial := true, arith := true, call := true, ext := true, explore := true }

/-- `pcm_run with tac`: `pcm_run`, handing the goals the stepper cannot advance to `tac`. -/
elab "pcm_run" " with " t:tacticSeq : tactic =>
  Seg.runBig
    { prune := true, closeTrivial := true, arith := true, call := true, ext := true, assist := some t }

/-- Run straight-line code up to the next `if`, `switch` or loop and stop in front of it:
the place to `pcm_cut` a segment or to state a loop invariant. -/
elab "pcm_upto_branch" : tactic => do
  let (stuck, _) ← Seg.runBigCore { stopAtBranch := true }
  Lean.Elab.Tactic.setGoals stuck

/-- `pcm_big` without merging paths: every path is executed to its end. -/
elab "pcm_big_paths" : tactic => Seg.runBig { join := false, unjoin := false }

/-- `pcm_big` that may merge paths in which a pointer names different blocks. -/
elab "pcm_big_blocks" : tactic => Seg.runBig { joinBlocks := true }

/-- Case-split on the newest join fact of the main goal. -/
elab "pcm_unjoin" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let rest := (← Lean.Elab.Tactic.getGoals).drop 1
  match ← Seg.unjoin g with
  | some gs => Lean.Elab.Tactic.setGoals (gs ++ rest)
  | none => throwError "pcm_unjoin: no join fact in the context"

end SepLogic.PCM
