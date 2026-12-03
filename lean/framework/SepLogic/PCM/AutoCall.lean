import SepLogic.PCM.AutoArith

/-!
# The Call Step (`SepLogic.PCM.AutoCall`)

`pcm_call_step` advances a goal that stands at a call `f(a₁, …, aₙ)` whose arguments are
evaluated, when the context holds the callee's theorem `h : PCMFnValid prog cfg ext n "f" S`:

1. the ghost of `S` is a tuple of unknowns;
2. the arguments are converted to the parameter types, one `castVal` each;
3. the callee's precondition is unfolded and split into its pure facts and its atoms. An
   equation among the pure facts fixes unknowns by unification (`args = [.ptr b o, …]`), an atom
   that still has unknowns is unified with an atom of the current assertion, and the frame
   solver takes the atoms out of the current assertion: what is left is the frame of the call.
   The remaining pure facts are proved from the context (`assumption`, `omega`, `pcm_bound`);
4. after the call the assertion is the callee's postcondition and the frame, under the name
   `_hSt` as the single-step engine leaves it. The pure facts of the postcondition become
   hypotheses; a result that is canonical for an integer type is replaced by `.int k bv`.

The step fails, and changes nothing, when no theorem about the callee is in the context, when
the ghost is not determined by the precondition, or when a pure fact of the precondition does
not follow: the message names it.

A cell the callee asks for without its value (`PointsToAny`) may be one the caller holds with a
value (`PointsToRW`): the value is forgotten for the call. `pcm_weaken_any` does the same for an
entailment `P ⊢ Q` (a postcondition that hands a written cell back as `PointsToAny`).

Not handled: variadic callees, calls through a pointer, a precondition under a quantifier.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

namespace Call

/-! ## 1. Argument conversion, one `castVal` per argument -/

/-- `coerceCallArgs` for a callee that is not variadic, as a list of `castVal` facts. -/
inductive CoerceArgs (m : Mem) : List CTy → List (Val × CTy) → List Val → Prop
  | nil : CoerceArgs m [] [] []
  | cons {pty : CTy} {ptys : List CTy} {v : Val} {ty : CTy} {avs : List (Val × CTy)}
      {r : Val} {rs : List Val}
      (h : castVal m pty v = some r) (t : CoerceArgs m ptys avs rs) :
      CoerceArgs m (pty :: ptys) ((v, ty) :: avs) (r :: rs)

theorem CoerceArgs.length_eq {m : Mem} {ptys : List CTy} {avs : List (Val × CTy)}
    {rs : List Val} (h : CoerceArgs m ptys avs rs) : avs.length = ptys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem CoerceArgs.mapM_eq {m : Mem} {ptys : List CTy} {avs : List (Val × CTy)}
    {rs : List Val} (h : CoerceArgs m ptys avs rs) :
    (ptys.zip avs).mapM (fun x => castVal m x.1 x.2.1) = some rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons, h, ih]

theorem CoerceArgs.sound {m : Mem} {ptys : List CTy} {avs : List (Val × CTy)} {rs : List Val}
    (h : CoerceArgs m ptys avs rs) : coerceCallArgs m ptys false avs = some rs := by
  have hlen := h.length_eq
  have hmap := h.mapM_eq
  simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, hlen, beq_self_eq_true, guard,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  exact hmap

/-! ## 2. Pure facts into and out of an assertion -/

theorem frame_via {P Q Q' R : PProp} (hq : Q' ⊢ Q) (h : P ⊢ Q' ∗ R) : P ⊢ Q ∗ R :=
  h.trans (psep_mono hq (Entails.refl R))

theorem pure_leaf (p : Prop) : ⌜p⌝ ⊢ ⌜p⌝ ∗ pemp :=
  (psep_emp_right ⌜p⌝).mpr

theorem atom_leaf (A : PProp) : A ⊢ ⌜True⌝ ∗ A :=
  psep_pure_intro_left trivial (Entails.refl A)

theorem pure_merge {A B a b : PProp} {p q : Prop} (hA : A ⊢ ⌜p⌝ ∗ a) (hB : B ⊢ ⌜q⌝ ∗ b) :
    A ∗ B ⊢ ⌜p ∧ q⌝ ∗ (a ∗ b) := by
  refine (psep_mono hA hB).trans ?_
  refine Entails.trans ?_ (psep_mono (ppure_and p q).mpr (Entails.refl (a ∗ b)))
  pcm_cancel

theorem elim_pure_sep_left {m : Mem} {p : Prop} {A B : PProp} {F : Heaplet}
    (hs : PCMSt m ((⌜p⌝ ∗ A) ∗ B) F) : p ∧ PCMSt m (A ∗ B) F :=
  (hs.conseq (psep_assoc ⌜p⌝ A B).mp).elim_pure_left

/-- The pure facts of a postcondition as one hypothesis. -/
theorem post_split {m : Mem} {p : Prop} {Q a R : PProp} {F : Heaplet}
    (hq : Q ⊢ ⌜p⌝ ∗ a) (hs : PCMSt m (Q ∗ R) F) : p ∧ PCMSt m (a ∗ R) F :=
  elim_pure_sep_left (hs.conseq (psep_mono hq (Entails.refl R)))

/-! ## 3. The result of the callee -/

theorem retCanon_int {ty : CTy} {rv : Val} {k : IntKind} (h : PCMRetCanon ty rv)
    (hv : ty.isVoid = false) (hk : scalarKind? ty = some (.int k)) :
    ∃ bv : BitVec k.bits, rv = .int k bv := by
  unfold PCMRetCanon RetCanon at h
  rw [hv, hk] at h
  cases rv with
  | int k' bv => have hk' : k' = k := h; subst hk'; exact ⟨bv, rfl⟩
  | _ => exact absurd h (by simp [Canon])

theorem retCanon_void {ty : CTy} {rv : Val} (h : PCMRetCanon ty rv) (hv : ty.isVoid = true) :
    rv = .void := by
  unfold PCMRetCanon RetCanon at h
  rw [hv] at h
  exact h

theorem retCanon_scalar {ty : CTy} {rv : Val} {sk : ScalarKind} (h : PCMRetCanon ty rv)
    (hv : ty.isVoid = false) (hk : scalarKind? ty = some sk) : Canon sk rv := by
  unfold PCMRetCanon RetCanon at h
  rw [hv, hk] at h
  exact h

open Lean Elab Tactic Meta

/-! ## 4. The step -/

/-- A value of the ghost type with an unknown in every component. -/
partial def mkGhost (ty : Expr) : MetaM Expr := do
  let ty ← whnf ty
  if ty.isAppOfArity ``Prod 2 then
    let a ← mkGhost ty.appFn!.appArg!
    let b ← mkGhost ty.appArg!
    mkAppM ``Prod.mk #[a, b]
  else if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then
    return mkConst ``Unit.unit
  else
    mkFreshExprMVar (some ty)

/-- The leaves of a separating conjunction. -/
partial def leaves (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``SepLogic.PCM.psep 2 then
    leaves e.appArg! (leaves e.appFn!.appArg! acc)
  else acc.push e

/-- `P ⊢ P'`, where `P'` is `P` with every leaf `PointsToRW tags b o ty v` whose cell
`PointsToAny tags b o ty` is among `cells` replaced by that cell: a callee, a postcondition or
another path asks for the cell without its value. `none` when no leaf changes. -/
partial def weakenLeaves (p : Expr) (cells : Array Expr) : MetaM (Option (Expr × Expr)) := do
  let p := p.consumeMData
  if p.isAppOfArity ``SepLogic.PCM.psep 2 then
    let a := p.appFn!.appArg!
    let b := p.appArg!
    let ra ← weakenLeaves a cells
    let rb ← weakenLeaves b cells
    if ra.isNone && rb.isNone then return none
    let (a', pa) ← match ra with
      | some r => pure r
      | none => pure (a, ← mkAppM ``SepLogic.PCM.Entails.refl #[a])
    let (b', pb) ← match rb with
      | some r => pure r
      | none => pure (b, ← mkAppM ``SepLogic.PCM.Entails.refl #[b])
    return some (← mkAppM ``SepLogic.PCM.psep #[a', b'],
      ← mkAppM ``SepLogic.PCM.psep_mono #[pa, pb])
  else if p.isAppOfArity ``SepLogic.PCM.PointsToRW 5 then
    let x := p.getAppArgs
    let any ← mkAppM ``SepLogic.PCM.PointsToAny #[x[0]!, x[1]!, x[2]!, x[3]!]
    if cells.contains any then
      return some (any, ← mkAppOptM ``SepLogic.PCM.PointsToRW.to_pointsToAny
        #[x[0]!, x[1]!, x[2]!, x[3]!, x[4]!])
    return none
  else return none

/-- The cell of a `PointsToRW` leaf, as the `PointsToAny` atom. -/
def anyOfRW? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``SepLogic.PCM.PointsToRW 5 then
    let x := e.getAppArgs
    return some (← mkAppM ``SepLogic.PCM.PointsToAny #[x[0]!, x[1]!, x[2]!, x[3]!])
  return none

/-- For a precondition `Q`: its atoms `Q'`, a proof of `Q' ⊢ Q`, and one goal for each of its
pure facts. -/
partial def introPure (q : Expr) : MetaM (Expr × Expr × Array MVarId) := do
  let q := q.consumeMData
  if q.isAppOfArity ``SepLogic.PCM.psep 2 then
    let (a, pa, ga) ← introPure q.appFn!.appArg!
    let (b, pb, gb) ← introPure q.appArg!
    return (← mkAppM ``SepLogic.PCM.psep #[a, b], ← mkAppM ``SepLogic.PCM.psep_mono #[pa, pb],
      ga ++ gb)
  else if q.isAppOfArity ``SepLogic.PCM.ppure 1 then
    let h ← mkFreshExprSyntheticOpaqueMVar q.appArg!
    return (mkConst ``SepLogic.PCM.pemp, ← mkAppM ``SepLogic.PCM.ppure_intro #[h], #[h.mvarId!])
  else
    return (q, ← mkAppM ``SepLogic.PCM.Entails.refl #[q], #[])

/-- For a postcondition `Q`: a proof of `Q ⊢ ⌜p⌝ ∗ a` with `p` its pure facts and `a` its atoms. -/
partial def elimPure (q : Expr) : MetaM Expr := do
  let q := q.consumeMData
  if q.isAppOfArity ``SepLogic.PCM.psep 2 then
    let pa ← elimPure q.appFn!.appArg!
    let pb ← elimPure q.appArg!
    mkAppM ``SepLogic.PCM.Call.pure_merge #[pa, pb]
  else if q.isAppOfArity ``SepLogic.PCM.ppure 1 then
    mkAppM ``SepLogic.PCM.Call.pure_leaf #[q.appArg!]
  else
    mkAppM ``SepLogic.PCM.Call.atom_leaf #[q]

/-- Split a goal that is a conjunction into its conjuncts. -/
partial def splitAnd (g : MVarId) : MetaM (Array MVarId) := do
  let ty := (← whnfR (← instantiateMVars (← g.getType))).consumeMData
  if ty.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar ty.appFn!.appArg!
    let b ← mkFreshExprSyntheticOpaqueMVar ty.appArg!
    g.assign (← mkAppM ``And.intro #[a, b])
    return (← splitAnd a.mvarId!) ++ (← splitAnd b.mvarId!)
  else return #[g]

/-- The constants to unfold to see the fields of a specification: its head, and what that
is defined as, down to the structure (`def specA := specB` is common). -/
partial def specHeads (s : Expr) (acc : Array Name := #[]) : MetaM (Array Name) := do
  let s ← whnfCore s
  if s.isAppOf ``SepLogic.PCM.PCMFnSpec.mk || acc.size ≥ 8 then return acc
  match s.getAppFn with
  | .const n _ =>
    match ← unfoldDefinition? s with
    | some s' => specHeads s' (acc.push n)
    | none => return acc
  | _ => return acc

/-- Unfold the specification at the goal (and, when `atState`, at what the call rule
introduces: `_hStC`, `_hpostOS`). -/
def unfoldSpec (s : Expr) (atState : Bool) : TacticM Unit := do
  let ids := (← specHeads s).map fun n => mkIdent n
  if atState then
    evalTactic (← `(tactic| try dsimp only [$[$ids:ident],*]
      at $(mkIdent `_hStC):ident $(mkIdent `_hpostOS):ident ⊢))
  else
    evalTactic (← `(tactic| try dsimp only [$[$ids:ident],*]))

/-- The atoms of a callee's precondition that the last call step did not find in the caller's
assertion: what the caller would have to own for the call (read by the footprint inference). -/
initialize missed : IO.Ref (Array Expr) ← IO.mkRef #[]

/-- The goal `P ⊢ pre ∗ ?R` of a call: fix the ghost, take the atoms of `pre` out of `P`, prove
the pure facts. -/
def solvePre (fname : String) : TacticM Unit := do
  missed.set #[]
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``SepLogic.PCM.Entails 2 do
      throwError "pcm_call_step: unexpected precondition goal{indentExpr tgt}"
    let p := tgt.appFn!.appArg!
    let rhs := tgt.appArg!.consumeMData
    unless rhs.isAppOfArity ``SepLogic.PCM.psep 2 do
      throwError "pcm_call_step: unexpected precondition goal{indentExpr tgt}"
    let pre := rhs.appFn!.appArg!
    let frame := rhs.appArg!
    let (atoms, prf, pures) ← introPure pre
    let mut pureGoals : Array MVarId := #[]
    for pg in pures do
      pureGoals := pureGoals ++ (← splitAnd pg)
    -- equations fix the ghost
    let mut later : Array MVarId := #[]
    for pg in pureGoals do
      let ty := (← instantiateMVars (← pg.getType)).consumeMData
      if ty.isAppOfArity ``Eq 3 && ty.hasExprMVar then
        let st ← saveState
        try
          pg.refl
          continue
        catch _ => st.restore
      later := later.push pg
    -- atoms with unknowns left are found in the current assertion; a cell asked for without
    -- its value (`PointsToAny`) may be one the caller holds with a value (`PointsToRW`)
    let have_ := leaves p
    let unify (a h : Expr) : MetaM Bool := do
      let st ← saveState
      if ← (try isDefEq a h catch _ => pure false) then return true
      st.restore
      return false
    let mut weak : Array Expr := #[]
    let mut miss? : Option Expr := none
    for a in leaves atoms do
      let a ← instantiateMVars a
      let mut found := false
      if a.hasExprMVar then
        for h in have_ do
          if h.getAppFn == a.getAppFn && h.getAppNumArgs == a.getAppNumArgs then
            if ← unify a h then
              found := true
              break
      else if have_.contains a then found := true
      if !found && a.isAppOfArity ``SepLogic.PCM.PointsToAny 4 then
        for h in have_ do
          if let some cell ← anyOfRW? h then
            if ← unify a cell then
              weak := weak.push cell
              found := true
              break
      if !found && a.hasExprMVar then
        missed.modify (·.push a)
        if miss?.isNone then miss? := some a
    if let some a := miss? then
      throwError "PCM_CALL_MISS fn={fname} atom={← ppExpr a}"
    -- the frame
    let (p', hw?) ← match ← weakenLeaves p weak with
      | some (p', hw) => pure (p', some hw)
      | none => pure (p, none)
    let g2 ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``SepLogic.PCM.Entails #[p', ← mkAppM ``SepLogic.PCM.psep #[atoms, frame]])
    let main ← match hw? with
      | some hw => mkAppM ``SepLogic.PCM.Entails.trans #[hw, g2]
      | none => pure g2
    g.assign (← mkAppM ``SepLogic.PCM.Call.frame_via #[prf, main])
    setGoals [g2.mvarId!]
    try
      evalTactic (← `(tactic| pcm_frame))
    catch e =>
      throwError "PCM_CALL_MISS fn={fname} frame: {e.toMessageData}"
    -- what is left of the pure facts
    for pg in later do
      if ← pg.isAssigned then continue
      setGoals [pg]
      try
        evalTactic (← `(tactic| first
          | rfl | assumption | trivial | omega | pcm_bound | pcm_ret_canon
          | (simp only [List.head?_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append]; first | rfl | assumption | trivial | omega)))
      catch _ =>
        throwError "PCM_CALL_PRE fn={fname} unproved={← ppExpr (← instantiateMVars (← pg.getType))}"
      unless (← getGoals).isEmpty do
        throwError "PCM_CALL_PRE fn={fname} unproved={← ppExpr (← instantiateMVars (← pg.getType))}"
    setGoals []

/-- Turn the pure facts of the postcondition, `h`, into hypotheses the stepper can use. -/
partial def usePost (h : FVarId) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty := (← whnfR (← instantiateMVars (← h.getType))).consumeMData
    let hStx := mkIdent (← h.getUserName)
    if ty.isAppOfArity ``And 2 then
      let #[s] ← g.cases h | throwError "pcm_call_step: postcondition split"
      setGoals [s.mvarId]
      let fs := s.fields.filterMap fun e => if e.isFVar then some e.fvarId! else none
      for f in fs.reverse do usePost f
    else if ty.isConstOf ``True then
      replaceMainGoal [← g.clear h]
    else if ty.isAppOfArity ``C99.Logic.RetCanon 2 then
      evalTactic (← `(tactic| first
        | (obtain ⟨$(mkIdent `_bv):ident, _hrv⟩ := SepLogic.PCM.Call.retCanon_int $hStx rfl rfl
           subst _hrv
           clear $hStx)
        | (have _hrv := SepLogic.PCM.Call.retCanon_void $hStx rfl
           subst _hrv
           clear $hStx)
        | (have $(mkIdent `_hcan):ident := SepLogic.PCM.Call.retCanon_scalar $hStx rfl rfl
           clear $hStx)
        | skip))
    else if ty.isAppOfArity ``Eq 3 then
      evalTactic (← `(tactic| first | subst $hStx:ident | skip))
    else pure ()

/-- The goals of a rule application, by the name of the rule's argument. -/
def goalNamed? (gs : List MVarId) (n : Name) : MetaM (Option MVarId) :=
  gs.findM? fun g => do
    return !(← g.isAssigned) && ((← g.getTag).components.getLast? == some n)

/-- The goal `CoerceArgs m paramTys argVals ?args`: one `castVal` per argument. -/
partial def coerceArgs : TacticM Unit := do
  let st ← saveState
  try
    evalTactic (← `(tactic| exact SepLogic.PCM.Call.CoerceArgs.nil))
  catch _ =>
    st.restore
    evalTactic (← `(tactic| apply SepLogic.PCM.Call.CoerceArgs.cons))
    let gs ← getGoals
    let some gh ← goalNamed? gs `h | throwError "no conversion goal"
    let some gt ← goalNamed? gs `t | throwError "no goal for the remaining arguments"
    setGoals [gh]
    evalTactic (← `(tactic| pcm_cast))
    unless (← getGoals).isEmpty do throwError "conversion of an argument"
    setGoals [gt]
    coerceArgs

/-- Apply the call rule with the theorem `h` about the callee. -/
def stepWith (h : LocalDecl) (fname : String) (spec : Expr) (zeroArg : Bool) : TacticM Unit := do
  let ghost ← mkGhost (← mkAppM ``SepLogic.PCM.PCMFnSpec.ghost #[spec])
  let sStx ← Term.exprToSyntax spec
  let gStx ← Term.exprToSyntax ghost
  let hStx ← Term.exprToSyntax h.toExpr
  if zeroArg then
    evalTactic (← `(tactic| apply SepLogic.PCM.WP.call_direct_pcm (S := $sStx) $gStx $hStx rfl))
  else
    evalTactic (← `(tactic| apply SepLogic.PCM.WP.call_args_pcm (S := $sStx) $gStx $hStx rfl))
  let gs ← getGoals
  let some gco ← goalNamed? gs `hco | throwError "pcm_call_step: no argument goal"
  let some ghs ← goalNamed? gs `hs | throwError "pcm_call_step: no precondition goal"
  let some gos ← goalNamed? gs `hpreOS | throwError "pcm_call_step: no OS precondition goal"
  let some gk ← goalNamed? gs `hk | throwError "pcm_call_step: no continuation goal"
  -- the arguments
  setGoals [gco]
  try
    evalTactic (← `(tactic| apply SepLogic.PCM.Call.CoerceArgs.sound))
    coerceArgs
  catch e =>
    throwError "PCM_CALL_ARGS fn={fname}: {e.toMessageData}"
  -- the precondition
  setGoals [ghs]
  evalTactic (← `(tactic| (apply SepLogic.PCM.PCMSt.conseq; focus assumption)))
  unfoldSpec spec false
  solvePre fname
  -- the OS precondition
  setGoals [gos]
  unfoldSpec spec false
  unless (← getGoals).isEmpty do
    try
      evalTactic (← `(tactic| first | trivial | assumption))
    catch _ =>
      throwError "PCM_CALL_PRE fn={fname} unproved=preOS"
  -- the continuation
  setGoals [gk]
  evalTactic (← `(tactic| intro $(mkIdent `_rv):ident $(mkIdent `_mC):ident $(mkIdent `_osC):ident
    $(mkIdent `_hStC):ident $(mkIdent `_hpostOS):ident))
  unfoldSpec spec true
  let g ← getMainGoal
  g.withContext do
    let some d := (← getLCtx).findFromUserName? `_hStC | throwError "pcm_call_step: no state"
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``SepLogic.PCM.PCMSt 3 do throwError "pcm_call_step: no state"
    let a := ty.appFn!.appArg!.consumeMData
    unless a.isAppOfArity ``SepLogic.PCM.psep 2 do throwError "pcm_call_step: no state"
    let prf ← elimPure a.appFn!.appArg!
    let both ← mkAppM ``SepLogic.PCM.Call.post_split #[prf, d.toExpr]
    let g ← g.assert `_hpostC (← inferType both) both
    let (_, g) ← g.intro1P
    setGoals [g]
  evalTactic (← `(tactic| (
    obtain ⟨$(mkIdent `_hpost):ident, $(mkIdent `_hSt):ident⟩ := $(mkIdent `_hpostC):ident
    clear $(mkIdent `_hStC):ident
    try simp only [true_and, and_true] at $(mkIdent `_hpost):ident)))
  -- an OS postcondition that says nothing
  let g ← getMainGoal
  g.withContext do
    if let some d := (← getLCtx).findFromUserName? `_hpostOS then
      if (← whnfR (← instantiateMVars d.type)).isConstOf ``True then
        replaceMainGoal [← g.clear d.fvarId]
  let g ← getMainGoal
  g.withContext do
    match (← getLCtx).findFromUserName? `_hpost with
    | some d => usePost d.fvarId
    | none => pure ()

end Call

open Lean Elab Tactic Meta in
/-- One call, by a theorem `PCMFnValid prog cfg ext n "f" S` of the context about the callee. -/
elab "pcm_call_step" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let frame? := tgt.find? fun e =>
    e.isAppOfArity ``C99.Sem.ExprFrame.callArgF 4 || e.isAppOfArity ``C99.Sem.ExprFrame.callFnF 1
  let some frame := frame? | throwError "pcm_call_step: the goal is not at a call"
  let zeroArg := frame.isAppOfArity ``C99.Sem.ExprFrame.callFnF 1
  evalTactic (← `(tactic| try pcm_open_canon))
  let g ← getMainGoal
  g.withContext do
    let mut errs : Array MessageData := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``SepLogic.PCM.PCMFnValid 6 do continue
      let args := ty.getAppArgs
      let .lit (.strVal fname) := args[4]!.consumeMData | continue
      if !zeroArg then
        let .lit (.strVal callee) := frame.getAppArgs[0]!.consumeMData | continue
        unless callee == fname do continue
      let st ← saveState
      try
        Call.stepWith d fname args[5]! zeroArg
        return
      catch e =>
        st.restore
        errs := errs.push e.toMessageData
    if errs.isEmpty then
      let callee := match frame.getAppArgs[0]!.consumeMData with
        | .lit (.strVal f) => f
        | _ => "?"
      throwError "PCM_CALL_NOSPEC fn={callee}: no theorem about the callee in the context"
    throwError "pcm_call_step: {MessageData.joinSep errs.toList "; "}"

open Lean Elab Tactic Meta in
/-- `P ⊢ Q`, where `Q` asks for a cell without its value (`PointsToAny`) and `P` holds the cell
with a value (`PointsToRW`): forget the value in `P`. Fails when there is no such cell. -/
elab "pcm_weaken_any" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``SepLogic.PCM.Entails 2 do
    throwError "pcm_weaken_any: the goal is not an entailment"
  let p := tgt.appFn!.appArg!
  let q := tgt.appArg!
  let cells := (Call.leaves q).filter (·.isAppOfArity ``SepLogic.PCM.PointsToAny 4)
  let some (p', hw) ← Call.weakenLeaves p cells
    | throwError "pcm_weaken_any: no writable cell to weaken"
  let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``SepLogic.PCM.Entails #[p', q])
  g.assign (← mkAppM ``SepLogic.PCM.Entails.trans #[hw, g2])
  replaceMainGoal [g2.mvarId!]

end SepLogic.PCM
