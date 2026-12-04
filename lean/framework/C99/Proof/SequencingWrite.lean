import C99.Proof.Sequencing

/-! Local stores in complete expressions start with empty operand histories. -/

namespace C99.Sem.BinarySequencing

open Machine

/-- Check each ordinary transition with its actual incoming operand history. -/
inductive CheckedTree (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) : RunState → History → Prop where
  | step {s h h'} (ok : advance p cfg h s = some h')
      (next : ∀ t, Sem.Step p cfg ext s t → CheckedTree p cfg ext t h') : CheckedTree p cfg ext s h

theorem CheckedTree.noConflict {p cfg ext s} (root : CheckedTree p cfg ext s (fun _ => [])) :
    NoConflict p cfg ext s := by
  intro t trace
  have ht : CheckedTree p cfg ext t.1 t.2 := by
    induction trace with
    | refl => exact root
    | tail _ tick ih =>
      obtain ⟨out, raw, rfl⟩ := tick
      obtain ⟨ok, next⟩ := ih
      simpa [ok, Option.elim] using next out raw
  obtain ⟨ok, _⟩ := ht
  simp [ok]

/-- An isolated operand stack at the current call depth. -/
def atDepth (n : Nat) (gs : List Operand) : History := fun d => if d = n then gs else []

private theorem atDepth_nil (n : Nat) : atDepth n [] = fun _ => [] := by funext d; simp [atDepth]

private theorem advanceAt {p cfg es ctx mods env bs m os k gs gs'}
    (h : nextHistory p cfg env m es gs = some gs') :
    advance p cfg (atDepth (callDepth k) gs) (.running (.expr es ctx mods) env bs m os k) =
      some (atDepth (callDepth k) gs') := by
  simp only [advance, atDepth, ↓reduceIte, h, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
  funext d
  by_cases hd : d = callDepth k <;> simp [hd, atDepth]

/-- This control state leaves an empty operand stack empty, even when it writes. -/
def preservesEmptyGroups (tags : TypeEnv) : RunState → Prop
  | .running (.expr es _ _) .. => regroup tags es [] = []
  | _ => True

private theorem advance_flat {p cfg s} (h : preservesEmptyGroups p.tags s) : advance p cfg (fun _ => []) s = some (fun _ => []) := by
  cases s with
  | returned | ub => rfl
  | running ctrl env bs m os k =>
    cases ctrl with
    | stmt => rfl
    | expr es ctx mods =>
      rw [← atDepth_nil (callDepth k)]
      apply advanceAt
      change regroup p.tags es [] = [] at h
      unfold nextHistory
      rw [h]
      cases foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true) p cfg env m es <;> rfl

private theorem CheckedTree.det {p cfg ext s out h h'} (hd : stepDet p cfg s = some (.next out))
    (ok : advance p cfg h s = some h') (next : CheckedTree p cfg ext out h') : CheckedTree p cfg ext s h := by
  refine .step ok fun _ tick => ?_
  cases tick <;> rename_i hd' <;> rw [hd] at hd' <;> cases hd'
  exact next

abbrev CheckedTree.Empty (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) :=
  CheckedTree p cfg ext s (fun _ => [])

theorem CheckedTree.detEmpty {p cfg ext s out} (hd : stepDet p cfg s = some (.next out))
    (flatStep : preservesEmptyGroups p.tags s) (next : Empty p cfg ext out) : Empty p cfg ext s :=
  .det hd (advance_flat flatStep) next

private theorem CheckedTree.ub {p cfg ext} : Empty p cfg ext .ub :=
  .step rfl fun _ tick => (C99.Proof.step_not_ub tick).elim

theorem CheckedTree.returned {p cfg ext v m os} : Empty p cfg ext (.returned v m os) :=
  .step rfl fun _ tick => (C99.Proof.step_not_returned tick).elim

theorem CheckedTree.localNone {p cfg ext s d rest env blks m os k}
    (hd : stepDet p cfg s = some (.allocLocal d none rest env blks m os k)) (hf : preservesEmptyGroups p.tags s)
    (next : ∀ base bid m' hsz hal hba, m.alloc (max 1 (sizeofTy p.tags d.ty)) (max 1 (alignofTy p.tags d.ty))
      .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m') →
      Empty p cfg ext (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m' os k)) :
    Empty p cfg ext s := by
  refine .step (advance_flat hf) fun _ tick => ?_
  cases tick with
  | localDecl hd' _ _ _ ha hw =>
    rw [hd] at hd'; cases hd'
    rw [hw]
    exact next _ _ _ _ _ _ ha
  | localDecl_ub => exact .ub
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | call_internal hd' | call_internal_ub hd'
  | call_ext hd' | call_ext_ub hd' => rw [hd] at hd'; cases hd'

theorem CheckedTree.publicCall {p cfg ext fn sym gEnv args m os s}
    (hfn : p.fns sym = some fn) (hproto : p.fnProtos sym = some (fn.retTy, fn.params.map (·.ty), fn.variadic))
    (hcall : C99.Spec.callState p gEnv m os sym args = some s)
    (body : ∀ e bs m', Empty p cfg ext
      (.running (.stmt fn.body) e bs m' os (.callFrame gEnv [] fn.retTy fn.body [] .returnVal (.stop fn.retTy)))) :
    NoConflict p cfg ext s := by
  apply CheckedTree.noConflict
  suffices ∀ sr fnTy vals, stepDet p cfg sr = some (.callFn sym fnTy vals [] .returnVal gEnv [] m os (.stop fn.retTy)) →
        preservesEmptyGroups p.tags sr → Empty p cfg ext sr by
    simp only [C99.Spec.callState, hproto, bind, Option.bind] at hcall
    cases hr : args.reverse with
    | nil => rw [hr] at hcall; cases hcall; exact this _ _ _ rfl rfl
    | cons v rest => rw [hr] at hcall; cases hcall; cases v <;> exact this _ _ _ rfl rfl
  intro sr fnTy vals hd hf
  refine .step (advance_flat hf) fun _ tick => ?_
  cases tick with
  | call_internal hd' hfn' _ _ => rw [hd] at hd'; cases hd'; rw [hfn] at hfn'; cases hfn'; exact body _ _ _
  | call_internal_ub => exact .ub
  | call_ext hd' hfn' | call_ext_ub hd' hfn' => rw [hd] at hd'; cases hd'; rw [hfn] at hfn'; cases hfn'
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

private theorem next_noAccess {p cfg env m es gs}
    (h : foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true) p cfg env m es = none) :
    nextHistory p cfg env m es gs = some (regroup p.tags es gs) := by unfold nextHistory; rw [h]

/-- Resolving a named local determines the new group's left operand. A compound
assignment includes the implicit read of that local before comparing the right operand. -/
theorem CheckedTree.namedAssignment {p cfg ext env bs m os k ctx fs op name b ty rhs}
    (lookup : env.lookup name = some (b, ty))
    (next : CheckedTree p cfg ext (.running (.expr (.eval .rval rhs (.assignRhsF op b 0 ty :: fs)) ctx [])
      env bs m os k) (atDepth (callDepth k)
        (regroup p.tags (.ret (.lval b 0 ty) (.assignLhsF op rhs :: fs)) [⟨[], []⟩]))) :
    Empty p cfg ext (.running (.expr (.eval .rval (.assign op (.var name) rhs) fs) ctx []) env bs m os k) := by
  rw [Empty, ← atDepth_nil (callDepth k)]
  apply CheckedTree.det (hd := rfl) (advanceAt (next_noAccess rfl))
  apply CheckedTree.det (out := .running (.expr (.ret (.lval b 0 ty) (.assignLhsF op rhs :: fs)) ctx []) env bs m os k)
    (ok := advanceAt (next_noAccess rfl))
  · apply C99.Proof.stepDet_exprPure
    unfold stepExprPure; simp [lookup]
  exact CheckedTree.det rfl (advanceAt (next_noAccess rfl)) next

/-- The final store is recorded after the assignment operands finish. -/
theorem CheckedTree.finishAssignment {p cfg ext op b off ty fs r ctx env bs m os k out group}
    (hd : stepDet p cfg (.running (.expr (.ret r (.assignRhsF op b off ty :: fs)) ctx []) env bs m os k) =
      some (.next out)) (next : Empty p cfg ext out) :
    CheckedTree p cfg ext (.running (.expr (.ret r (.assignRhsF op b off ty :: fs)) ctx []) env bs m os k)
      (atDepth (callDepth k) [group]) := by
  apply CheckedTree.det hd (h' := fun _ => []) _ next
  rw [← atDepth_nil (callDepth k)]
  apply advanceAt
  have pop : regroup p.tags (.ret r (.assignRhsF op b off ty :: fs)) [group] = [] := by cases r <;> rfl
  unfold nextHistory
  rw [pop]
  cases foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true) p cfg env m
    (.ret r (.assignRhsF op b off ty :: fs)) <;> rfl

theorem CheckedTree.intLiteral {p cfg ext env bs m os k ctx fs v gs}
    (next : CheckedTree p cfg ext (.running (.expr (.ret (.rval (ofIntCast .i32 v) (.int .i32)) fs) ctx [])
      env bs m os k) (atDepth (callDepth k) gs)) :
    CheckedTree p cfg ext (.running (.expr (.eval .rval (.lit v) fs) ctx []) env bs m os k) (atDepth (callDepth k) gs) :=
  .det rfl (advanceAt (next_noAccess rfl)) next

/-- Two integer literals contribute no events to their binary operand group.
When their operator succeeds, the enclosing operand history resumes unchanged. -/
theorem CheckedTree.literalBinary {p cfg ext op l r v ty ctx env bs m os k fs gs}
    (result : applyBinary cfg p.tags m op (ofIntCast .i32 l) (.int .i32) (ofIntCast .i32 r) (.int .i32) = some (v, ty))
    (next : CheckedTree p cfg ext (.running (.expr (.ret (.rval v ty) fs) ctx []) env bs m os k)
      (atDepth (callDepth k) gs)) :
    CheckedTree p cfg ext (.running (.expr (.eval .rval (.binary op (.lit l) (.lit r)) fs) ctx []) env bs m os k)
      (atDepth (callDepth k) gs) := by
  apply CheckedTree.det (hd := rfl) (advanceAt (next_noAccess rfl))
  apply CheckedTree.det (hd := rfl) (advanceAt (next_noAccess rfl))
  apply CheckedTree.det (hd := rfl) (advanceAt (next_noAccess rfl))
  apply CheckedTree.det (hd := rfl) (advanceAt (next_noAccess rfl))
  apply CheckedTree.det (out := .running (.expr (.ret (.rval v ty) fs) ctx []) env bs m os k)
    (ok := advanceAt (next_noAccess rfl))
  · apply C99.Proof.stepDet_exprPure
    unfold stepExprPure; simp [result]
  · exact next

end C99.Sem.BinarySequencing
