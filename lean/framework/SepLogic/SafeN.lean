import C99.Proof.WP

/-!
# Step-Indexed Safety (`SepLogic.SafeN`)

`SafeN n s`: no execution of at most `n` steps from `s` reaches undefined behaviour.
`Safe s ↔ ∀ n, SafeN n s`, so safety proofs may be carried out at an arbitrary index.
Every single-step rule below holds at *any* index (`SafeN n s' → SafeN n s`), which
keeps the index out of symbolic execution; only the call rule of `C99.Logic.Spec`
consumes it. Nothing here is trusted: all statements are about `C99.Sem.Step`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- Step-indexed safety of a run state. -/
def SafeN (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) : Nat → RunState → Prop
  | 0, s => ¬ s.isUB
  | n + 1, s => ¬ s.isUB ∧ ∀ s', Step prog cfg ext s s' → SafeN prog cfg ext n s'

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

theorem SafeN.not_ub {n : Nat} {s : RunState} (h : SafeN prog cfg ext n s) : ¬ s.isUB := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem SafeN.pred {n : Nat} {s : RunState} (h : SafeN prog cfg ext (n + 1) s) :
    SafeN prog cfg ext n s := by
  induction n generalizing s with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun s' hs => ih (h.2 s' hs)⟩

theorem SafeN.le {m n : Nat} {s : RunState} (hmn : m ≤ n) (h : SafeN prog cfg ext n s) :
    SafeN prog cfg ext m s := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- Introduction at any index: a non-UB state all of whose successors are safe. -/
theorem SafeN.of_step {n : Nat} {s : RunState} (hnub : ¬ s.isUB)
    (h : ∀ s', Step prog cfg ext s s' → SafeN prog cfg ext n s') : SafeN prog cfg ext n s := by
  cases n with
  | zero => exact hnub
  | succ n => exact ⟨hnub, fun s' hs => (h s' hs).pred⟩

theorem SafeN.returned {n : Nat} {v : Val} {m : Mem} {os : OSState} :
    SafeN prog cfg ext n (.returned v m os) :=
  SafeN.of_step Bool.false_ne_true (fun _ hs => False.elim (step_not_returned hs))

/-- Adequacy: step-indexed safety at every index is exactly `Safe`. -/
theorem safe_iff_forall_safeN {s : RunState} :
    Safe prog cfg ext s ↔ ∀ n, SafeN prog cfg ext n s := by
  constructor
  · intro hs n
    induction n generalizing s with
    | zero => exact hs s (.refl s)
    | succ n ih =>
      exact ⟨hs s (.refl s), fun s' hstep => ih (fun s'' hstar => hs s'' (star_head hstep hstar))⟩
  · intro h s' hstar
    have : ∀ n, SafeN prog cfg ext n s' := by
      induction hstar with
      | refl => exact h
      | tail _ hstep ih => exact fun n => (ih (n + 1)).2 _ hstep
    exact (this 0)

/-- Safety is transported along a backward simulation that preserves `isUB`. -/
theorem SafeN.of_backward_sim {R : RunState → RunState → Prop}
    (hub : ∀ s1 s2, R s1 s2 → s1.isUB = s2.isUB)
    (hsim : ∀ s1 s2 s2', R s1 s2 → Step prog cfg ext s2 s2' →
      ∃ s1', Step prog cfg ext s1 s1' ∧ R s1' s2') :
    ∀ (n : Nat) (s1 s2 : RunState), R s1 s2 → SafeN prog cfg ext n s1 → SafeN prog cfg ext n s2 := by
  intro n
  induction n with
  | zero =>
    intro s1 s2 hR h
    show ¬ s2.isUB
    rw [← hub s1 s2 hR]; exact h
  | succ n ih =>
    intro s1 s2 hR h
    refine ⟨by rw [← hub s1 s2 hR]; exact h.1, ?_⟩
    intro s2' hstep
    obtain ⟨s1', hs1, hR'⟩ := hsim s1 s2 s2' hR hstep
    exact ih s1' s2' hR' (h.2 s1' hs1)

/-- A `while` loop may be entered through the state its later iterations start from. -/
theorem SafeN.whileCond_of_forCond {n : Nat} {c : CExpr} {body : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (h : SafeN prog cfg ext n
      (.running (.expr (.eval .rval c []) (.forCond c none body) []) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.eval .rval c []) (.whileCond c body) []) env blks m os k) := by
  obtain ⟨R, hR, hub, hsim⟩ := whileCond_forCond_backward_sim (prog := prog) (cfg := cfg)
    (ext := ext) (c := c) (body := body) (env := env) (blks := blks) (m := m) (os := os) (k := k)
  exact SafeN.of_backward_sim hub hsim n _ _ hR h

private theorem not_isUB_of_stepDet_some {s : RunState} {d : DetStep}
    (hd : stepDet prog cfg s = some d) : ¬ s.isUB := by
  cases s with
  | ub => cases hd
  | returned _ _ _ => cases hd
  | running _ _ _ _ _ _ => exact Bool.false_ne_true

/-! ## Single-step rules (valid at every index) -/

theorem SafeN.of_det {n : Nat} {s s' : RunState}
    (hd : stepDet prog cfg s = some (.next s'))
    (hw : SafeN prog cfg ext n s') : SafeN prog cfg ext n s := by
  refine SafeN.of_step (not_isUB_of_stepDet_some hd) ?_
  intro s'' hstep
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | det hd' => rw [hd] at hd'; cases hd'; exact hw
  | det_ub hd' => rw [hd] at hd'; cases hd'
  | strLit hd' | localDecl hd' | localDecl_ub hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem SafeN.of_exprPure {n : Nat}
    {es es' : ExprState} {ctx : ExprCtx} {mods mods' : ModSet}
    {env : Env} {blks : List BlockId} {m m' : Mem} {os : OSState} {k : Cont}
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods'))
    (hw : SafeN prog cfg ext n (.running (.expr es' ctx mods') env blks m' os k)) :
    SafeN prog cfg ext n (.running (.expr es ctx mods) env blks m os k) :=
  SafeN.of_det (stepDet_exprPure h) hw

theorem SafeN.of_strLit {n : Nat} {s : RunState}
    {str : String} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocStr str fs ctx mods env blks m os k))
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hw : ∀ (base : UInt64) (bid : BlockId) (m' : Mem),
      m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _) = (bid, m') →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k)) :
    SafeN prog cfg ext n s := by
  refine SafeN.of_step (not_isUB_of_stepDet_some hd) ?_
  intro s' hstep
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | strLit hd' _ halloc' => rw [hd] at hd'; cases hd'; exact hw _ _ _ halloc'
  | det hd' | det_ub hd' | localDecl hd' | localDecl_ub hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem SafeN.of_localDecl_none {n : Nat} {s : RunState}
    {d : VarDecl} {rest : List VarDecl} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hw : ∀ (base : UInt64) (bid : BlockId) (m1 : Mem)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
        .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1) →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m1 os k)) :
    SafeN prog cfg ext n s := by
  have hba0 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags d.ty) = 0 := Nat.zero_mod _
  refine SafeN.of_step (not_isUB_of_stepDet_some hd) ?_
  intro s' hstep
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | localDecl hd' _ _ hba' halloc' hwr' =>
    rw [hd] at hd'; cases hd'; cases hwr'
    exact hw _ _ _ hba' halloc'
  | localDecl_ub hd' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad 0 _ _ _ hsz hal hba0 rfl rfl)
  | det hd' | det_ub hd' | strLit hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem SafeN.of_localDecl_some {n : Nat} {s : RunState}
    {d : VarDecl} {rv : ExprRes} {rest : List VarDecl} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d (some rv) rest env blks m os k))
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hw : ∀ (base : UInt64) (bid : BlockId) (m1 : Mem)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
        .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1) →
      ∃ r m2, writePlace prog.tags m1 bid 0 d.ty.stripConst rv = some (r, m2) ∧
        SafeN prog cfg ext n
          (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k)) :
    SafeN prog cfg ext n s := by
  have hba0 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags d.ty) = 0 := Nat.zero_mod _
  obtain ⟨r0, m20, hwr0, _⟩ := hw 0 _ _ hba0 rfl
  refine SafeN.of_step (not_isUB_of_stepDet_some hd) ?_
  intro s' hstep
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | localDecl hd' _ _ hba' halloc' hwr' =>
    rw [hd] at hd'; cases hd'
    obtain ⟨r', hr'⟩ := hwr'
    obtain ⟨r, m2, hwr, hnext⟩ := hw _ _ _ hba' halloc'
    rw [hwr] at hr'; cases hr'
    exact hnext
  | localDecl_ub hd' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad 0 _ _ m20 hsz hal hba0 rfl ⟨r0, hwr0⟩)
  | det hd' | det_ub hd' | strLit hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

/-- Inversion of a step out of an internal call site. -/
theorem step_call_internal_inv {s s' : RunState}
    {sym : String} {fnTy : CTy} {fn : FnDef} {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hfn : prog.fns sym = some fn)
    (hcoerce : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced)
    (hwit : ∃ callEnv0 callBlks0 m0',
      pushCallParams prog.tags m (fun _ => 0) 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv0, callBlks0, m0'))
    (hstep : Step prog cfg ext s s') :
    ∃ base callEnv callBlks m',
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m') ∧
      s' = .running (.stmt fn.body) callEnv callBlks m' os
        (.callFrame env blks fn.retTy fn.body fs ctx k) := by
  obtain ⟨callEnv0, callBlks0, m0', hpush0⟩ := hwit
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | call_internal hd' hfn' hcoerce' hpush' =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hfn'; cases hfn'
    rw [hcoerce] at hcoerce'; cases hcoerce'
    exact ⟨_, _, _, _, hpush', rfl⟩
  | call_internal_ub hd' hfn' hbad =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hfn'; cases hfn'
    exact False.elim (hbad coerced (fun _ => 0) callEnv0 callBlks0 m0' hcoerce hpush0)
  | call_ext hd' hnfn' | call_ext_ub hd' hnfn' =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hnfn'; cases hnfn'
  | det hd' | det_ub hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem not_isUB_of_callFn {s : RunState} {d : DetStep}
    (hd : stepDet prog cfg s = some d) : ¬ s.isUB := not_isUB_of_stepDet_some hd

/-- Internal call: entering the body is the only successor, provided the arguments
coerce and at least one parameter layout exists. -/
theorem SafeN.of_call_internal {n : Nat} {s : RunState}
    {sym : String} {fnTy : CTy} {fn : FnDef} {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hfn : prog.fns sym = some fn)
    (hcoerce : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced)
    (hwit : ∃ callEnv0 callBlks0 m0',
      pushCallParams prog.tags m (fun _ => 0) 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv0, callBlks0, m0'))
    (hw : ∀ base callEnv callBlks m',
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m') →
      SafeN prog cfg ext n
        (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k))) :
    SafeN prog cfg ext n s := by
  obtain ⟨callEnv0, callBlks0, m0', hpush0⟩ := hwit
  refine SafeN.of_step (not_isUB_of_stepDet_some hd) ?_
  intro s' hstep
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | call_internal hd' hfn' hcoerce' hpush' =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hfn'; cases hfn'
    rw [hcoerce] at hcoerce'; cases hcoerce'
    exact hw _ _ _ _ hpush'
  | call_internal_ub hd' hfn' hbad =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hfn'; cases hfn'
    exact False.elim (hbad coerced (fun _ => 0) callEnv0 callBlks0 m0' hcoerce hpush0)
  | call_ext hd' hnfn' | call_ext_ub hd' hnfn' =>
    rw [hd] at hd'; cases hd'
    rw [hfn] at hnfn'; cases hnfn'
  | det hd' | det_ub hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

/-- External call: the handler must have an `ok` outcome and no `ub` outcome. -/
theorem SafeN.of_call_ext {n : Nat} {s : RunState}
    {sym : String} {fnTy retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns sym = none)
    (hsig : fnTy.unqual = .fnPtr retTy paramTys variadic)
    (hcoerce : coerceCallArgs m paramTys variadic argVals = some coerced)
    (hnoub : ¬ ext sym coerced m os .ub)
    (hw : ∀ ret m' os', ext sym coerced m os (.ok ret m' os') →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval ret retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s := by
  refine SafeN.of_step (not_isUB_of_stepDet_some hd) ?_
  intro s' hstep
  cases hstep with
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | call_ext hd' hnfn' hsig' hcoerce' hext' =>
    rw [hd] at hd'; cases hd'
    rw [hsig] at hsig'; cases hsig'
    rw [hcoerce] at hcoerce'; cases hcoerce'
    rename_i out'
    cases out' with
    | ok ret' m' os' => exact hw ret' m' os' hext'
    | ub => exact False.elim (hnoub hext')
  | call_ext_ub hd' hnfn' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad ⟨retTy, paramTys, variadic, coerced, hsig, hcoerce⟩)
  | call_internal hd' hfn' | call_internal_ub hd' hfn' =>
    rw [hd] at hd'; cases hd'
    rw [hnfn] at hfn'; cases hfn'
  | det hd' | det_ub hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

end

end C99.Logic
