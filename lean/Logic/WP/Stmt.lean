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

end

end Logic
