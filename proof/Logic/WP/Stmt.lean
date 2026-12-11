import Logic.WP.Lift

/-!
# Weakest precondition of a statement and the control rules (`Logic.WP.Stmt`)

`Semantics.step` keeps the continuation of a statement in its frame (`Frame.rest`), so Iris's
bind rule does not apply. The weakest precondition of the C logic is therefore stated for a
*program point*: a statement together with the part of the continuation that is known.

`wpC prog ext K s k fr Q` — running `s` in a frame with local state `fr` whose continuation is
`k ++ K`, above any caller stack, is safe, provided the context is safe whenever control leaves
`k`. Control leaves `k` "as statement `t` in local state `fr'`", where `t` is `skip` (the end of
`k` was reached), `break`, `continue`, `return e` or `goto l`; `Q t fr'` is the postcondition of
that exit. `K` is the unknown outer continuation: a rule that holds for every `K` is a rule for a
statement in any context, and `K = []` is the body of a function.

A proof runs forward: each rule replaces a program point by the one the semantics steps to
(`wpC_seq`, `wpC_skip_stmt`, …), so `break`, `continue` and `goto` are resolved against the known
continuation instead of through one postcondition per construct. Loops and backward jumps use
Löb induction at the program point they return to (`wpC_loeb`).
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-- Weakest precondition of the program point `(s, k)` in local state `fr`, under the outer
continuation `K`; `Q` is the postcondition of each way control leaves `k`. -/
def wpC (prog : Program) (ext : ExtFn) (K : List ContItem) (s : Stmt) (k : List ContItem)
    (fr : Frame) (Q : Stmt → Frame → IProp GF) : IProp GF :=
  iprop(∀ (rest : List Frame) (Φ : CVal → IProp GF),
    (∀ (t : Stmt) (fr' : Frame), Q t fr' -∗
      WP (CExpr.run t ({fr' with rest := K} :: rest) : CExpr prog ext) {{ Φ }}) -∗
    WP (CExpr.run s ({fr with rest := k ++ K} :: rest) : CExpr prog ext) {{ Φ }})

variable {K k : List ContItem} {fr : Frame} {Q : Stmt → Frame → IProp GF}

/-- Control leaves the known continuation. -/
theorem wpC_exit (t : Stmt) : Q t fr ⊢ wpC prog ext K t [] fr Q := by
  unfold wpC
  simp only [List.nil_append]
  iintro HQ %rest %Φ Hk
  iapply Hk $$ HQ

/-- Consequence. -/
theorem wpC_wand {s : Stmt} {Q' : Stmt → Frame → IProp GF} :
    iprop(wpC prog ext K s k fr Q ∗ (∀ t fr', Q t fr' -∗ Q' t fr')) ⊢ wpC prog ext K s k fr Q' := by
  unfold wpC
  iintro ⟨H, HQ⟩ %rest %Φ Hk
  iapply H
  iintro %t %fr' Hq
  iapply Hk
  iapply HQ $$ Hq

/-- A program point whose step neither inspects nor changes the state. -/
theorem wpC_pure {s s' : Stmt} {k' : List ContItem} {fr' : Frame}
    (h : ∀ K rest o g m os,
      stepStmt prog ext o s {fr with rest := k ++ K} rest g m os =
        .running s' ({fr' with rest := k' ++ K} :: rest) g m os) :
    iprop(▷ wpC prog ext K s' k' fr' Q) ⊢ wpC prog ext K s k fr Q := by
  unfold wpC
  iintro H %rest %Φ Hk
  iapply wp_pure_step (h K rest)
  iintro !>
  iapply H $$ Hk

/-- Two program points with the same next step are interchangeable. -/
theorem wpC_congr {s s' : Stmt} {k' : List ContItem} {fr' : Frame}
    (h : ∀ K rest o g m os,
      stepStmt prog ext o s {fr with rest := k ++ K} rest g m os =
        stepStmt prog ext o s' {fr' with rest := k' ++ K} rest g m os) :
    wpC prog ext K s' k' fr' Q ⊢ wpC prog ext K s k fr Q := by
  unfold wpC
  iintro H %rest %Φ Hk
  iapply wp_step_congr (h K rest)
  iapply H $$ Hk

/-- **Löb induction at a program point.** `I` is the invariant on the local state (and, through
`∗`, on the heap) that holds each time control comes back to `(s, k)`: a loop head, or the target
of a backward `goto`. -/
theorem wpC_loeb {s : Stmt} (I : Frame → IProp GF) :
    iprop(□ (∀ fr, I fr -∗ (▷ (∀ fr' : Frame, I fr' -∗ wpC prog ext K s k fr' Q)) -∗
      wpC prog ext K s k fr Q))
    ⊢ iprop(∀ fr, I fr -∗ wpC prog ext K s k fr Q) := by
  iintro #Hbody
  iloeb as IH
  iintro %fr HI
  iapply Hbody $$ HI IH

/-! ## Sequencing and the end of a statement -/

theorem wpC_seq {s1 s2 : Stmt} :
    iprop(▷ wpC prog ext K s1 (.stmt s2 :: k) fr Q) ⊢ wpC prog ext K (.seq s1 s2) k fr Q :=
  wpC_pure (fun _ _ _ _ _ _ => rfl)

theorem wpC_skip_stmt {s : Stmt} :
    iprop(▷ wpC prog ext K s k fr Q) ⊢ wpC prog ext K .skip (.stmt s :: k) fr Q :=
  wpC_pure (fun _ _ _ _ _ _ => rfl)

/-- The end of a loop body: back to the loop head. -/
theorem wpC_skip_loop {c : Expr} {b : Stmt} :
    iprop(▷ wpC prog ext K (.whileLoop c b) k fr Q) ⊢ wpC prog ext K .skip (.loop c b :: k) fr Q :=
  wpC_pure (fun _ _ _ _ _ _ => rfl)

/-- The end of a `switch` body. -/
theorem wpC_skip_switch :
    iprop(▷ wpC prog ext K .skip k fr Q) ⊢ wpC prog ext K .skip (.switchBreak :: k) fr Q :=
  wpC_pure (fun _ _ _ _ _ _ => rfl)

theorem wpC_label {l : String} {b : Stmt} :
    iprop(▷ wpC prog ext K b k fr Q) ⊢ wpC prog ext K (.labelStmt l b) k fr Q :=
  wpC_pure (fun _ _ _ _ _ _ => rfl)

/-! ## `break` and `continue` -/

private theorem filter_not_nil_contains (xs : List BlockId) :
    xs.filter (fun b => !(([] : List BlockId).contains b)) = xs := by
  simp

theorem freeStack_nil (m : Mem) : m.freeStack [] = m := by
  cases m; simp [Mem.freeStack, Mem.freeStackArr]

theorem wpC_break_stmt {s : Stmt} :
    wpC prog ext K .breakStmt k fr Q ⊢ wpC prog ext K .breakStmt (.stmt s :: k) fr Q :=
  wpC_congr (fun _ _ _ _ _ _ => rfl)

/-- `break` leaves the innermost loop. -/
theorem wpC_break_loop {c : Expr} {b : Stmt} :
    iprop(▷ wpC prog ext K .skip k fr Q) ⊢ wpC prog ext K .breakStmt (.loop c b :: k) fr Q :=
  wpC_pure (fun K rest o g m os => by
    simp only [stepStmt, List.cons_append, Eval.unwindBreak, filter_not_nil_contains, freeStack_nil])

/-- `break` leaves the innermost `switch`. -/
theorem wpC_break_switch :
    iprop(▷ wpC prog ext K .skip k fr Q) ⊢ wpC prog ext K .breakStmt (.switchBreak :: k) fr Q :=
  wpC_pure (fun K rest o g m os => by
    simp only [stepStmt, List.cons_append, Eval.unwindBreak, filter_not_nil_contains, freeStack_nil])

theorem wpC_continue_stmt {s : Stmt} :
    wpC prog ext K .continueStmt k fr Q ⊢ wpC prog ext K .continueStmt (.stmt s :: k) fr Q :=
  wpC_congr (fun _ _ _ _ _ _ => rfl)

theorem wpC_continue_switch :
    wpC prog ext K .continueStmt k fr Q ⊢ wpC prog ext K .continueStmt (.switchBreak :: k) fr Q :=
  wpC_congr (fun _ _ _ _ _ _ => rfl)

/-- `continue` goes back to the head of the innermost loop. -/
theorem wpC_continue_loop {c : Expr} {b : Stmt} :
    iprop(▷ wpC prog ext K (.whileLoop c b) k fr Q)
    ⊢ wpC prog ext K .continueStmt (.loop c b :: k) fr Q :=
  wpC_pure (fun K rest o g m os => by
    simp only [stepStmt, List.cons_append, Eval.unwindContinue, filter_not_nil_contains,
      freeStack_nil])

/-! ## `return` ignores the continuation -/

theorem wpC_return_cons {e : Option Expr} {i : ContItem} :
    wpC prog ext K (.returnStmt e) k fr Q ⊢ wpC prog ext K (.returnStmt e) (i :: k) fr Q :=
  wpC_congr (fun _ _ _ _ _ _ => rfl)

/-- `return` anywhere in the known continuation is `return` at its end. -/
theorem wpC_return {e : Option Expr} :
    Q (.returnStmt e) fr ⊢ wpC prog ext K (.returnStmt e) k fr Q := by
  induction k with
  | nil => exact wpC_exit _
  | cons i k ih => exact ih.trans wpC_return_cons

/-! ## `goto` and pure label resolution -/

/-- `k` contains no `.exitScope` item (true for every flat continuation built by `seq`/`while`/`switch`). -/
def noExitScope : List ContItem → Bool
  | [] => true
  | .exitScope _ _ _ _ _ _ :: _ => false
  | _ :: rest => noExitScope rest

/-- Syntactic check whether `s` contains any `Stmt.labelStmt lbl _`. -/
def stmtHasLabel (lbl : String) : Stmt → Bool
  | .labelStmt l b => Bool.or (l == lbl) (stmtHasLabel lbl b)
  | .seq s1 s2 => Bool.or (stmtHasLabel lbl s1) (stmtHasLabel lbl s2)
  | .scope _ b => stmtHasLabel lbl b
  | .ifElse _ t e => Bool.or (stmtHasLabel lbl t) (stmtHasLabel lbl e)
  | .whileLoop _ b => stmtHasLabel lbl b
  | .switchStmt _ cs => stmtHasLabel lbl cs
  | .switchCase _ b next => Bool.or (stmtHasLabel lbl b) (stmtHasLabel lbl next)
  | _ => false

/-- Pure label search that never enters a `.scope` (valid for top-level labels such as `bad:`,
`cleanup:`, `fail:` even when earlier statements contain arbitrary `.scope` blocks). -/
def findLabelPure (lbl : String) (s : Stmt) (k : List ContItem) : Option (Stmt × List ContItem) :=
  match s with
  | .labelStmt l b => if l == lbl then some (b, k) else findLabelPure lbl b k
  | .seq s1 s2 => if stmtHasLabel lbl s1 then findLabelPure lbl s1 (.stmt s2 :: k) else findLabelPure lbl s2 k
  | .ifElse _ t e => if stmtHasLabel lbl t then findLabelPure lbl t k else findLabelPure lbl e k
  | .whileLoop c b => findLabelPure lbl b (.loop c b :: k)
  | .switchStmt _ cs => findLabelPure lbl cs (.switchBreak :: k)
  | .switchCase _ b next =>
    if stmtHasLabel lbl b then findLabelPure lbl b (.stmt (Eval.flattenSwitch next) :: k)
    else findLabelPure lbl next k
  | _ => none

private theorem option_none_orElse {α : Type} (x : Option α) : (none <|> x) = x := rfl

theorem findLabel_none_of_not_hasLabel {tags : TypeEnv} {base : Nat → UInt64} {lbl : String} :
    ∀ (s : Stmt) (k : List ContItem) (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv)
      (sBlks : List BlockId) (m : Mem),
      stmtHasLabel lbl s = false →
      findLabel tags base lbl s k loc addr tys sBlks m = none
  | .labelStmt l b, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel, Bool.or_eq_false_iff] at h
    simp only [findLabel, h.1, Bool.false_eq_true, ↓reduceIte]
    exact findLabel_none_of_not_hasLabel b k loc addr tys sBlks m h.2
  | .seq s1 s2, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel, Bool.or_eq_false_iff] at h
    simp only [findLabel, findLabel_none_of_not_hasLabel s1 _ _ _ _ _ _ h.1,
      findLabel_none_of_not_hasLabel s2 _ _ _ _ _ _ h.2, option_none_orElse]
  | .scope decls b, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel] at h
    simp only [findLabel]
    cases allocStackLocals tags m base 0 decls addr [] with
    | none => rfl
    | some res =>
      rcases res with ⟨addr', newBlks, m'⟩
      exact findLabel_none_of_not_hasLabel b _ _ _ _ _ _ h
  | .ifElse _ t e, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel, Bool.or_eq_false_iff] at h
    simp only [findLabel, findLabel_none_of_not_hasLabel t _ _ _ _ _ _ h.1,
      findLabel_none_of_not_hasLabel e _ _ _ _ _ _ h.2, option_none_orElse]
  | .whileLoop c b, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel] at h
    simp only [findLabel]
    exact findLabel_none_of_not_hasLabel b _ _ _ _ _ _ h
  | .switchStmt _ cs, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel] at h
    simp only [findLabel]
    exact findLabel_none_of_not_hasLabel cs _ _ _ _ _ _ h
  | .switchCase _ b next, k, loc, addr, tys, sBlks, m, h => by
    simp only [stmtHasLabel, Bool.or_eq_false_iff] at h
    simp only [findLabel, findLabel_none_of_not_hasLabel b _ _ _ _ _ _ h.1,
      findLabel_none_of_not_hasLabel next _ _ _ _ _ _ h.2, option_none_orElse]
  | .skip, _, _, _, _, _, _, _ | .setLocal _ _, _, _, _, _, _, _, _
  | .load _ _ _, _, _, _, _, _, _, _ | .store _ _ _, _, _, _, _, _, _, _
  | .loadBitfield _ _ _ _, _, _, _, _, _, _, _ | .storeBitfield _ _ _ _, _, _, _, _, _, _, _
  | .sealLocal _, _, _, _, _, _, _, _ | .call _ _ _, _, _, _, _, _, _, _
  | .breakStmt, _, _, _, _, _, _, _ | .continueStmt, _, _, _, _, _, _, _
  | .gotoStmt _, _, _, _, _, _, _, _ | .returnStmt _, _, _, _, _, _, _, _ => rfl

theorem findLabel_of_findLabelPure {tags : TypeEnv} {base : Nat → UInt64} {lbl : String} :
    ∀ (s : Stmt) (k : List ContItem) {target : Stmt} {k' : List ContItem}
      (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv) (sBlks : List BlockId) (m : Mem),
      findLabelPure lbl s k = some (target, k') →
      findLabel tags base lbl s k loc addr tys sBlks m = some (target, k', loc, addr, tys, sBlks, m)
  | .labelStmt l b, k, target, k', loc, addr, tys, sBlks, m, h => by
    simp only [findLabelPure] at h
    simp only [findLabel]
    cases hl : (l == lbl)
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact findLabel_of_findLabelPure b k loc addr tys sBlks m h
    · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, trivial⟩
  | .seq s1 s2, k, target, k', loc, addr, tys, sBlks, m, h => by
    simp only [findLabelPure] at h
    simp only [findLabel]
    cases hs1 : stmtHasLabel lbl s1
    · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at h
      rw [findLabel_none_of_not_hasLabel s1 _ _ _ _ _ _ hs1, option_none_orElse]
      exact findLabel_of_findLabelPure s2 k loc addr tys sBlks m h
    · simp only [hs1, ↓reduceIte] at h
      rw [findLabel_of_findLabelPure s1 (.stmt s2 :: k) loc addr tys sBlks m h]
      rfl
  | .ifElse _ t e, k, target, k', loc, addr, tys, sBlks, m, h => by
    simp only [findLabelPure] at h
    simp only [findLabel]
    cases ht : stmtHasLabel lbl t
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      rw [findLabel_none_of_not_hasLabel t _ _ _ _ _ _ ht, option_none_orElse]
      exact findLabel_of_findLabelPure e k loc addr tys sBlks m h
    · simp only [ht, ↓reduceIte] at h
      rw [findLabel_of_findLabelPure t k loc addr tys sBlks m h]
      rfl
  | .whileLoop c b, k, target, k', loc, addr, tys, sBlks, m, h => by
    simp only [findLabelPure] at h
    simp only [findLabel]
    exact findLabel_of_findLabelPure b (.loop c b :: k) loc addr tys sBlks m h
  | .switchStmt _ cs, k, target, k', loc, addr, tys, sBlks, m, h => by
    simp only [findLabelPure] at h
    simp only [findLabel]
    exact findLabel_of_findLabelPure cs (.switchBreak :: k) loc addr tys sBlks m h
  | .switchCase _ b next, k, target, k', loc, addr, tys, sBlks, m, h => by
    simp only [findLabelPure] at h
    simp only [findLabel]
    cases hb : stmtHasLabel lbl b
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rw [findLabel_none_of_not_hasLabel b _ _ _ _ _ _ hb, option_none_orElse]
      exact findLabel_of_findLabelPure next k loc addr tys sBlks m h
    · simp only [hb, ↓reduceIte] at h
      rw [findLabel_of_findLabelPure b (.stmt (Eval.flattenSwitch next) :: k) loc addr tys sBlks m h]
      rfl
  | .skip, _, _, _, _, _, _, _, _, h | .scope _ _, _, _, _, _, _, _, _, _, h
  | .setLocal _ _, _, _, _, _, _, _, _, _, h | .load _ _ _, _, _, _, _, _, _, _, _, h
  | .store _ _ _, _, _, _, _, _, _, _, _, h | .loadBitfield _ _ _ _, _, _, _, _, _, _, _, _, h
  | .storeBitfield _ _ _ _, _, _, _, _, _, _, _, _, h | .sealLocal _, _, _, _, _, _, _, _, _, h
  | .call _ _ _, _, _, _, _, _, _, _, _, h | .breakStmt, _, _, _, _, _, _, _, _, h
  | .continueStmt, _, _, _, _, _, _, _, _, h | .gotoStmt _, _, _, _, _, _, _, _, _, h
  | .returnStmt _, _, _, _, _, _, _, _, _, h => by cases h

private theorem resolveGoto_walk_fnSym_eq {prog : Program} {base : Nat → UInt64}
    {lbl : String} {fr1 fr2 : Frame} (hsym : fr1.fnSym = fr2.fnSym) :
    ∀ (K : List ContItem) (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv)
      (sBlks : List BlockId) (m : Mem),
      resolveGoto.walk prog base lbl fr1 K loc addr tys sBlks m =
        resolveGoto.walk prog base lbl fr2 K loc addr tys sBlks m
  | [], _, _, _, _, _ => by simp only [resolveGoto.walk, hsym]
  | .exitScope blks names pLoc pAddr pTys body :: rest, loc, addr, tys, sBlks, m => by
    simp only [resolveGoto.walk]
    congr 1; funext _
    exact resolveGoto_walk_fnSym_eq hsym rest _ _ _ _ _
  | .stmt _ :: rest, loc, addr, tys, sBlks, m
  | .loop _ _ :: rest, loc, addr, tys, sBlks, m
  | .switchBreak :: rest, loc, addr, tys, sBlks, m => by
    simp only [resolveGoto.walk]
    exact resolveGoto_walk_fnSym_eq hsym rest loc addr tys sBlks m

private theorem resolveGoto_walk_append_noExitScope {prog : Program} {base : Nat → UInt64}
    {lbl : String} {fr1 fr2 : Frame} (hsym : fr1.fnSym = fr2.fnSym)
    {k K : List ContItem} {loc : LocalEnv} {addr : LocalAddrEnv} {tys : LocalTyEnv}
    {sBlks : List BlockId} {m : Mem} (hno : noExitScope k = true) :
    resolveGoto.walk prog base lbl fr1 (k ++ K) loc addr tys sBlks m =
      resolveGoto.walk prog base lbl fr2 K loc addr tys sBlks m := by
  induction k with
  | nil => exact resolveGoto_walk_fnSym_eq hsym K loc addr tys sBlks m
  | cons i rest ih =>
    cases i with
    | exitScope _ _ _ _ _ _ => simp [noExitScope] at hno
    | stmt _ | loop _ _ | switchBreak =>
      simp only [noExitScope] at hno
      simp only [List.cons_append, resolveGoto.walk]
      exact ih hno

theorem resolveGoto_append_noExitScope {prog : Program} {base : Nat → UInt64} {lbl : String}
    {fr : Frame} {m : Mem} {k K : List ContItem} (hno : noExitScope k = true) :
    resolveGoto prog base lbl { fr with rest := k ++ K } m =
      resolveGoto prog base lbl { fr with rest := K } m := by
  unfold resolveGoto; dsimp only
  exact resolveGoto_walk_append_noExitScope (fr1 := { fr with rest := k ++ K })
    (fr2 := { fr with rest := K }) rfl hno

theorem resolveGoto_exitScope_nil_none {prog : Program} {base : Nat → UInt64} {lbl : String}
    {fr : Frame} {m : Mem} {names : List String} {pLoc : LocalEnv} {pAddr : LocalAddrEnv}
    {pTys : LocalTyEnv} {body : Stmt} {rest : List ContItem}
    (hnl : stmtHasLabel lbl body = false) :
    resolveGoto prog base lbl
        { fr with rest := .exitScope [] names pLoc pAddr pTys body :: rest } m =
      resolveGoto prog base lbl
        { fr with locals := Eval.restoreScopeLocals names pLoc fr.locals,
                  addrLocals := pAddr, localTys := pTys, rest := rest } m := by
  unfold resolveGoto; dsimp only
  rw [resolveGoto.walk.eq_2, findLabel_none_of_not_hasLabel body _ _ _ _ _ _ hnl, option_none_orElse,
    filter_not_nil_contains, freeStack_nil]
  exact resolveGoto_walk_fnSym_eq (fr1 := { fr with rest := .exitScope [] names pLoc pAddr pTys body :: rest })
    (fr2 := { fr with locals := Eval.restoreScopeLocals names pLoc fr.locals,
                      addrLocals := pAddr, localTys := pTys, rest := rest }) rfl rest _ _ _ _ _

theorem stepStmt_goto_congr {prog : Program} {ext : ExtFn} {o : Oracle} {lbl : String}
    {fr1 fr2 : Frame} {rest : List Frame} {g : GlobalAddrEnv} {m : Mem} {os : OSState}
    (h1 : fr1.fnSym = fr2.fnSym) (h2 : fr1.retTy = fr2.retTy)
    (h3 : fr1.retDst? = fr2.retDst?) (h4 : fr1.vaArgs = fr2.vaArgs) (h5 : fr1.retCb? = fr2.retCb?)
    (hr : resolveGoto prog o.base lbl fr1 m = resolveGoto prog o.base lbl fr2 m) :
    stepStmt prog ext o (.gotoStmt lbl) fr1 rest g m os =
      stepStmt prog ext o (.gotoStmt lbl) fr2 rest g m os := by
  simp only [stepStmt, hr]
  cases resolveGoto prog o.base lbl fr2 m with
  | none => rfl
  | some res =>
    rcases res with ⟨target, k', loc', addr', tys', sBlks', m'⟩
    simp only [h1, h2, h3, h4, h5]

theorem wpC_goto_stmt {lbl : String} {s : Stmt} :
    wpC prog ext K (.gotoStmt lbl) k fr Q ⊢ wpC prog ext K (.gotoStmt lbl) (.stmt s :: k) fr Q :=
  wpC_congr (fun K _ _ _ _ _ =>
    stepStmt_goto_congr rfl rfl rfl rfl rfl
      (resolveGoto_append_noExitScope (k := [.stmt s]) (K := k ++ K) rfl))

theorem wpC_goto_loop {lbl : String} {c : Expr} {b : Stmt} :
    wpC prog ext K (.gotoStmt lbl) k fr Q ⊢ wpC prog ext K (.gotoStmt lbl) (.loop c b :: k) fr Q :=
  wpC_congr (fun K _ _ _ _ _ =>
    stepStmt_goto_congr rfl rfl rfl rfl rfl
      (resolveGoto_append_noExitScope (k := [.loop c b]) (K := k ++ K) rfl))

theorem wpC_goto_switch {lbl : String} :
    wpC prog ext K (.gotoStmt lbl) k fr Q ⊢ wpC prog ext K (.gotoStmt lbl) (.switchBreak :: k) fr Q :=
  wpC_congr (fun K _ _ _ _ _ =>
    stepStmt_goto_congr rfl rfl rfl rfl rfl
      (resolveGoto_append_noExitScope (k := [.switchBreak]) (K := k ++ K) rfl))

/-- Resolve `goto lbl` at function top level (`K = []`, `k = []`) via pure label search `findLabelPure`. -/
theorem wpC_goto_fn {lbl : String} {fn : FnDef} {target : Stmt} {k' : List ContItem}
    (hfn : prog.findFn? fr.fnSym = some fn)
    (hfl : findLabelPure lbl fn.body [] = some (target, k')) :
    iprop(▷ wpC prog ext [] target k' fr Q) ⊢ wpC prog ext [] (.gotoStmt lbl) [] fr Q := by
  unfold wpC
  iintro H %rest %Φ Hk
  iapply wp_pure_step (s' := target) (fs' := { fr with rest := k' ++ [] } :: rest)
    (fun o g m os => by
      simp only [stepStmt, List.append_nil, resolveGoto, resolveGoto.walk, hfn,
        Option.bind_some, findLabel_of_findLabelPure fn.body [] _ _ _ _ _ hfl])
  iintro !>
  iapply H $$ Hk

end

end Logic
