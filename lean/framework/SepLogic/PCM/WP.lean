import SepLogic.PCM.FrameSolver
import SepLogic.Adequacy
import SepLogic.Rules

/-!
# Postcondition-Carrying Step-Indexed `WP`, Demonic Terminating `WPTermSep`, First-Class `FnPtr`, `goto` & Auto-Framed Control Flow (`SepLogic.PCM.WP`)

Layer-2 program logic over the byte-granular fractional PCM (`SepLogic.PCM`),
adding zero lines to the trusted computing base:

1. **Step-Indexed Weakest Precondition (`WP`)** and **Demonic Terminating WP (`WPTermSep`)**:
   - Iris-style postcondition-carrying `WP prog cfg ext n s Φ` (partial safety + postcondition).
   - Inductive well-founded `WPTermSep prog cfg ext s Φ` (total safety + termination + postcondition).
   - Direct **Adequacy Theorems** (`WP.adequacy`, `WPTermSep.adequacy`, `WP.adequacy_frame`,
     `WPTermSep.adequacy_frame`) connecting directly to `C99.Sem.Safe`,
     `C99.Sem.TerminatesSafely`, and `C99.Spec.FramePreserved` — with ZERO `withObserver`
     plumbing!
2. **PCM Function Specifications (`PCMFnSpec`), Löb Induction (`pcm_table_valid`), & First-Class `FnPtr`**:
   - Unified `PCMFnSpec` using `PProp` (no separate `ro` channel needed because fractional
     permissions `Frac` handle read-only sharing natively).
   - Step-indexed Löb induction `pcm_table_valid` closing arbitrary direct and mutual recursion.
   - Persistent **First-Class Function-Pointer Assertion** `FnPtr prog cfg ext n v S`
     (with `Duplicable` instance) and `WP.call_indirect` for callbacks, `qsort` comparators,
     and vtable dispatch.
3. **`goto` Statement & Auto-Framed Control Flow**:
   - `WP.goto_stmt` and `WP.goto_stmt_pcm` (using `gotoInCont` / `gotoInfo` + automatic
     stack-block cleanup `StackOwned`) for C's `goto cleanup;` error ladders.
   - Auto-framed loop rules `WP.while_framed` and `WPTermSep.while_framed`, keeping an
     arbitrary untouched spatial frame `R : PProp` completely outside the loop invariant `I`.
   - Auto-framed structured branch-join rules `WP.if_join` / `WP.if_branch_join` and
     `WPTermSep.if_join`, preventing exponential `2^k` path splitting.
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic

/-! ## 1. Postcondition-Carrying Step-Indexed `WP` & Demonic Terminating `WPTermSep` -/

/-- Iris-style postcondition-carrying step-indexed weakest precondition:
for up to `n` execution steps from `s`, execution avoids `.ub`, and whenever it reaches
`.returned v m os` within `n` steps the postcondition `Φ v m os` holds. -/
def WP (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    Nat → RunState → (Val → Mem → OSState → Prop) → Prop
  | 0, s, Φ =>
      ¬ s.isUB ∧ ∀ v m os, s = .returned v m os → Φ v m os
  | n + 1, s, Φ =>
      ¬ s.isUB ∧
      (∀ v m os, s = .returned v m os → Φ v m os) ∧
      ∀ s', Step prog cfg ext s s' → WP prog cfg ext n s' Φ

/-- Demonic terminating weakest precondition (total correctness):
inductive well-founded stepping ensuring that *every* execution from `s` avoids `.ub`,
makes progress until returning, and terminates in `.returned v m os` satisfying `Φ v m os`. -/
inductive WPTermSep (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    RunState → (Val → Mem → OSState → Prop) → Prop where
  | ret {v : Val} {m : Mem} {os : OSState} {Φ : Val → Mem → OSState → Prop} :
      Φ v m os → WPTermSep prog cfg ext (.returned v m os) Φ
  | step {s : RunState} {Φ : Val → Mem → OSState → Prop} :
      ¬ s.isUB →
      (∃ s', Step prog cfg ext s s') →
      (∀ s', Step prog cfg ext s s' → WPTermSep prog cfg ext s' Φ) →
      WPTermSep prog cfg ext s Φ

section CoreWP
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

private theorem not_isUB_of_det_some {s : RunState} {d : DetStep}
    (hd : stepDet prog cfg s = some d) : ¬ s.isUB := by
  cases s with
  | ub => cases hd
  | returned _ _ _ => cases hd
  | running _ _ _ _ _ _ => exact Bool.false_ne_true

private theorem not_returned_of_det_some {s : RunState} {d : DetStep}
    (hd : stepDet prog cfg s = some d) : ∀ v m os, s ≠ .returned v m os := by
  intro v m os heq
  subst heq
  cases hd

/-! ### Basic `WP` Combinators -/

theorem WP.not_ub {n : Nat} {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (h : WP prog cfg ext n s Φ) : ¬ s.isUB := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

theorem WP.returned_inv {n : Nat} {v : Val} {m : Mem} {os : OSState}
    {Φ : Val → Mem → OSState → Prop}
    (h : WP prog cfg ext n (.returned v m os) Φ) : Φ v m os := by
  cases n with
  | zero => exact h.2 v m os rfl
  | succ n => exact h.2.1 v m os rfl

theorem WP.pred {n : Nat} {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (h : WP prog cfg ext (n + 1) s Φ) : WP prog cfg ext n s Φ := by
  induction n generalizing s with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ n ih => exact ⟨h.1, h.2.1, fun s' hs => ih (h.2.2 s' hs)⟩

theorem WP.le {m n : Nat} {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hmn : m ≤ n) (h : WP prog cfg ext n s Φ) : WP prog cfg ext m s Φ := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.pred

theorem WP.mono {n : Nat} {s : RunState} {Φ1 Φ2 : Val → Mem → OSState → Prop}
    (hm : ∀ v m os, Φ1 v m os → Φ2 v m os)
    (h : WP prog cfg ext n s Φ1) : WP prog cfg ext n s Φ2 := by
  induction n generalizing s with
  | zero => exact ⟨h.1, fun v m os heq => hm v m os (h.2 v m os heq)⟩
  | succ n ih =>
    exact ⟨h.1, fun v m os heq => hm v m os (h.2.1 v m os heq),
      fun s' hs => ih (h.2.2 s' hs)⟩

theorem WP.ret {n : Nat} {v : Val} {m : Mem} {os : OSState}
    {Φ : Val → Mem → OSState → Prop} (hΦ : Φ v m os) :
    WP prog cfg ext n (.returned v m os) Φ := by
  cases n with
  | zero =>
    refine ⟨Bool.false_ne_true, fun v' m' os' heq => ?_⟩
    cases heq; exact hΦ
  | succ n =>
    refine ⟨Bool.false_ne_true, fun v' m' os' heq => ?_, fun _ hs => False.elim (step_not_returned hs)⟩
    cases heq; exact hΦ

/-- Introduction of `WP` at any step index from non-UB, non-returned (or postcondition-satisfying)
state and safe successors. -/
theorem WP.of_step {n : Nat} {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hnub : ¬ s.isUB)
    (hret : ∀ v m os, s = .returned v m os → Φ v m os)
    (hnext : ∀ s', Step prog cfg ext s s' → WP prog cfg ext n s' Φ) :
    WP prog cfg ext n s Φ := by
  cases n with
  | zero => exact ⟨hnub, hret⟩
  | succ n => exact ⟨hnub, hret, fun s' hs => (hnext s' hs).pred⟩

/-- Deterministic single-step rule for `WP` (valid at every index without decrementing `n`). -/
theorem WP.of_det {n : Nat} {s s' : RunState} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.next s'))
    (hw : WP prog cfg ext n s' Φ) : WP prog cfg ext n s Φ := by
  refine WP.of_step (not_isUB_of_det_some hd)
    (fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)) ?_
  intro s'' hstep
  have heq : s'' = s' := step_det_unique hd hstep
  subst heq
  exact hw

theorem WP.of_exprPure {n : Nat}
    {es es' : ExprState} {ctx : ExprCtx} {mods mods' : ModSet}
    {env : Env} {blks : List BlockId} {m m' : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods'))
    (hw : WP prog cfg ext n (.running (.expr es' ctx mods') env blks m' os k) Φ) :
    WP prog cfg ext n (.running (.expr es ctx mods) env blks m os k) Φ :=
  WP.of_det (stepDet_exprPure h) hw

theorem WP.of_readUndefInt {n : Nat} {s : RunState}
    {ik : IntKind} {rty : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.readUndefInt ik rty fs ctx mods env blks m os k))
    (hw : ∀ v : BitVec ik.bits,
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int ik v) rty) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n s Φ := by
  refine WP.of_step (not_isUB_of_det_some hd)
    (fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)) ?_
  intro s' hstep
  cases hstep with
  | readUndefInt hd' v => rw [hd] at hd'; cases hd'; exact hw v
  | det hd' | det_ub hd' | strLit hd' | localDecl hd' | localDecl_ub hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem WP.of_strLit {n : Nat} {s : RunState}
    {str : String} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.allocStr str fs ctx mods env blks m os k))
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hw : ∀ (base : UInt64) (bid : BlockId) (m' : Mem),
      m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _) = (bid, m') →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k) Φ) :
    WP prog cfg ext n s Φ := by
  refine WP.of_step (not_isUB_of_det_some hd)
    (fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)) ?_
  intro s' hstep
  cases hstep with
  | strLit hd' _ halloc' => rw [hd] at hd'; cases hd'; exact hw _ _ _ halloc'
  | readUndefInt hd' | det hd' | det_ub hd' | localDecl hd' | localDecl_ub hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem WP.of_localDecl_none {n : Nat} {s : RunState}
    {d : VarDecl} {rest : List VarDecl} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hw : ∀ (base : UInt64) (bid : BlockId) (m1 : Mem)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
        .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1) →
      WP prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m1 os k) Φ) :
    WP prog cfg ext n s Φ := by
  have hba0 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags d.ty) = 0 := Nat.zero_mod _
  refine WP.of_step (not_isUB_of_det_some hd)
    (fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)) ?_
  intro s' hstep
  cases hstep with
  | localDecl hd' _ _ hba' halloc' hwr' =>
    rw [hd] at hd'; cases hd'; cases hwr'
    exact hw _ _ _ hba' halloc'
  | localDecl_ub hd' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad 0 _ _ _ hsz hal hba0 rfl rfl)
  | readUndefInt hd' | det hd' | det_ub hd' | strLit hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem WP.of_localDecl_some {n : Nat} {s : RunState}
    {d : VarDecl} {rv : ExprRes} {rest : List VarDecl} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.allocLocal d (some rv) rest env blks m os k))
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hw : ∀ (base : UInt64) (bid : BlockId) (m1 : Mem)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
        .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1) →
      ∃ r m2, writePlace prog.tags m1 bid 0 d.ty.stripConst rv = some (r, m2) ∧
        WP prog cfg ext n
          (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k) Φ) :
    WP prog cfg ext n s Φ := by
  have hba0 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags d.ty) = 0 := Nat.zero_mod _
  obtain ⟨r0, m20, hwr0, _⟩ := hw 0 _ _ hba0 rfl
  refine WP.of_step (not_isUB_of_det_some hd)
    (fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)) ?_
  intro s' hstep
  cases hstep with
  | localDecl hd' _ _ hba' halloc' hwr' =>
    rw [hd] at hd'; cases hd'
    obtain ⟨r', hr'⟩ := hwr'
    obtain ⟨r, m2, hwr, hnext⟩ := hw _ _ _ hba' halloc'
    rw [hwr] at hr'; cases hr'
    exact hnext
  | localDecl_ub hd' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad 0 _ _ m20 hsz hal hba0 rfl ⟨r0, hwr0⟩)
  | readUndefInt hd' | det hd' | det_ub hd' | strLit hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem WP.of_call_ext {n : Nat} {s : RunState}
    {sym : String} {fnTy retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns sym = none)
    (hsig : fnTy.unqual = .fnPtr retTy paramTys variadic)
    (hcoerce : coerceCallArgs m paramTys variadic argVals = some coerced)
    (hnoub : ¬ ext sym coerced m os .ub)
    (hw : ∀ ret m' os', ext sym coerced m os (.ok ret m' os') →
      WP prog cfg ext n (.running (.expr (.ret (.rval ret retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n s Φ := by
  refine WP.of_step (not_isUB_of_det_some hd)
    (fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)) ?_
  intro s' hstep
  cases hstep with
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
  | readUndefInt hd' | det hd' | det_ub hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

/-! ### Basic `WPTermSep` Combinators & Bridge to `WP` and `C99.Proof.WPTerm` -/

theorem WPTermSep.to_wpTerm {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hw : WPTermSep prog cfg ext s Φ) : WPTerm prog cfg ext Φ s := by
  induction hw with
  | ret hΦ => exact .returned hΦ
  | step hnub hex _ ih => exact .step hnub hex ih

theorem WPTermSep.of_wpTerm {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hw : WPTerm prog cfg ext Φ s) : WPTermSep prog cfg ext s Φ := by
  induction hw with
  | returned hΦ => exact .ret hΦ
  | step hnub hex _ ih => exact .step hnub hex ih

theorem WPTermSep.iff_wpTerm {s : RunState} {Φ : Val → Mem → OSState → Prop} :
    WPTermSep prog cfg ext s Φ ↔ WPTerm prog cfg ext Φ s :=
  ⟨WPTermSep.to_wpTerm, WPTermSep.of_wpTerm⟩

/-- Demonic terminating WP implies partial step-indexed WP at every step index `n`. -/
theorem WPTermSep.to_WP {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hw : WPTermSep prog cfg ext s Φ) : ∀ n, WP prog cfg ext n s Φ := by
  induction hw with
  | ret hΦ => intro n; exact WP.ret hΦ
  | step hnub hex _ ih =>
    intro n
    refine WP.of_step hnub (fun v m os heq => ?_) (fun s' hs => ih s' hs n)
    subst heq
    obtain ⟨_, hstep⟩ := hex
    exact False.elim (step_not_returned hstep)

theorem WPTermSep.mono {s : RunState} {Φ1 Φ2 : Val → Mem → OSState → Prop}
    (hm : ∀ v m os, Φ1 v m os → Φ2 v m os)
    (hw : WPTermSep prog cfg ext s Φ1) : WPTermSep prog cfg ext s Φ2 :=
  WPTermSep.of_wpTerm (WPTerm.mono hm hw.to_wpTerm)

theorem WPTermSep.of_det {s s' : RunState} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.next s'))
    (hw : WPTermSep prog cfg ext s' Φ) : WPTermSep prog cfg ext s Φ :=
  WPTermSep.of_wpTerm (WPTerm.of_det_state hd hw.to_wpTerm)

theorem WPTermSep.of_exprPure
    {es es' : ExprState} {ctx : ExprCtx} {mods mods' : ModSet}
    {env : Env} {blks : List BlockId} {m m' : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods'))
    (hw : WPTermSep prog cfg ext (.running (.expr es' ctx mods') env blks m' os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr es ctx mods) env blks m os k) Φ :=
  WPTermSep.of_det (stepDet_exprPure h) hw

theorem WPTermSep.whileCond_of_forCond {c : CExpr} {body : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hw : WPTermSep prog cfg ext
      (.running (.expr (.eval .rval c []) (.forCond c none body) []) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.eval .rval c []) (.whileCond c body) []) env blks m os k) Φ :=
  WPTermSep.of_wpTerm (WPTerm.whileCond_of_forCond hw.to_wpTerm)

/-! ## 2. Direct Adequacy Theorems (Zero `withObserver` Plumbing!) -/

/-- **Direct Adequacy Theorem for Step-Indexed `WP`**:
proving `WP prog cfg ext n s Φ` for every step index `n` directly yields operational
safety (`C99.Sem.Safe`) AND guarantees that every terminating trace satisfies `Φ` —
with zero observer continuation plumbing! -/
theorem WP.adequacy {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (h : ∀ n, WP prog cfg ext n s Φ) :
    C99.Sem.Safe prog cfg ext s ∧
    ∀ rv m' os', Star (Step prog cfg ext) s (.returned rv m' os') → Φ rv m' os' := by
  have hstar_wp : ∀ s', Star (Step prog cfg ext) s s' → ∀ n, WP prog cfg ext n s' Φ := by
    intro s' hstar
    induction hstar with
    | refl => exact h
    | tail _ hstep ih => intro n; exact (ih (n + 1)).2.2 _ hstep
  refine ⟨fun s' hstar => (hstar_wp s' hstar 0).1, fun rv m' os' hstar => ?_⟩
  exact (hstar_wp (.returned rv m' os') hstar 0).2 rv m' os' rfl

/-- **Direct Adequacy Theorem for Demonic Terminating `WPTermSep`**:
directly yields operational safe termination (`C99.Sem.TerminatesSafely`) AND guarantees
that every terminating trace satisfies `Φ`. -/
theorem WPTermSep.adequacy {s : RunState} {Φ : Val → Mem → OSState → Prop}
    (hw : WPTermSep prog cfg ext s Φ) :
    C99.Sem.TerminatesSafely prog cfg ext s ∧
    ∀ rv m' os', Star (Step prog cfg ext) s (.returned rv m' os') → Φ rv m' os' :=
  let ht := hw.to_wpTerm
  ⟨ht.terminatesSafely, fun _ _ _ hstar => ht.post hstar⟩

/-! ### Frame Adequacy: Lifting PCM Postcondition `PCMSt m' Q F` to `C99.Spec.FramePreserved` -/

/-- PCM caller frame holding every pre-existing block of `m` outside `allowed`. -/
noncomputable def frameOutsidePCM (m : Mem) (allowed : BlockSet) : Heaplet :=
  Heaplet.ofPMem (C99.Logic.frameOutside m allowed)

/-- Out-of-bounds byte preservation & monotone allocation frontier between concrete memories:
no previously allocated block is ever recreated, and for any surviving block its bytes at
indices `≥ blk.size` (unobservable by `readBytes`/`writeBytes`) remain unchanged. -/
def MemOOBPreserved (m m' : Mem) : Prop :=
  Heaplet.NoReuse m m' ∧
  ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' →
    blk'.size = blk.size ∧ ∀ o, blk.size ≤ o → blk'.bytes o = blk.bytes o

/-- External handler preserves out-of-bounds bytes and monotone allocation frontier. -/
def ExtOOBPreserved (ext : ExtHandler) : Prop :=
  ∀ sym args m os ret m' os', ext sym args m os (.ok ret m' os') → MemOOBPreserved m m'

theorem MemOOBPreserved.refl (m : Mem) : MemOOBPreserved m m :=
  ⟨Heaplet.NoReuse.refl m, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, fun _ _ => rfl⟩⟩

theorem MemOOBPreserved.trans {m1 m2 m3 : Mem}
    (h12 : MemOOBPreserved m1 m2) (h23 : MemOOBPreserved m2 m3) : MemOOBPreserved m1 m3 := by
  refine ⟨h12.1.trans h23.1, fun b blk1 blk3 hb1 hb3 => ?_⟩
  cases hb2 : m2.blocks b with
  | none =>
    have hlt1 : b < m1.nextBlock := lt_nextBlock_of_some hb1
    have hlt2 : b < m2.nextBlock := Nat.lt_of_lt_of_le hlt1 h12.1.1
    have hnone3 := h23.1.2 b hlt2 hb2
    rw [hnone3] at hb3; cases hb3
  | some blk2 =>
    obtain ⟨hsz12, ho12⟩ := h12.2 b blk1 blk2 hb1 hb2
    obtain ⟨hsz23, ho23⟩ := h23.2 b blk2 blk3 hb2 hb3
    exact ⟨hsz23.trans hsz12, fun o ho => (ho23 o (hsz12.symm ▸ ho)).trans (ho12 o ho)⟩

theorem MemOOBPreserved.of_writeBytes {m m' : Mem} {b : BlockId} {off : Int64} {bs : List MemByte}
    (hw : m.writeBytes b off bs = some m') : MemOOBPreserved m m' := by
  refine ⟨(Heaplet.writeBytes_framePreserved hw).2, fun x blk blk' hx hx' => ?_⟩
  by_cases hxb : x = b
  · subst hxb
    have hin : Mem.inBounds blk off bs.length = true := by
      unfold Mem.writeBytes at hw
      split at hw
      · cases hw
      · next blk0 hblk0 =>
        rw [hx, Option.some.injEq] at hblk0
        subst hblk0
        split at hw
        · next hc => simp only [Bool.and_eq_true] at hc; exact hc.2
        · cases hw
    have ⟨_, hbd⟩ := inBounds_iff.mp hin
    have hblk' := writeBytes_blocks_eq hx hw
    rw [hblk', Option.some.injEq] at hx'
    subst hx'
    refine ⟨rfl, fun o ho => ?_⟩
    show (if off.toInt.toNat ≤ o ∧ o < off.toInt.toNat + bs.length then
      bs[o - off.toInt.toNat]?.getD .undef else blk.bytes o) = blk.bytes o
    split
    · next hc => omega
    · rfl
  · rw [writeBytes_blocks_ne hw hxb, hx, Option.some.injEq] at hx'
    subst hx'
    exact ⟨rfl, fun _ _ => rfl⟩

theorem MemOOBPreserved.of_alloc (m : Mem) (size align : Nat) (perm : Machine.Perm)
    (kind : AllocKind) (baseAddr : UInt64) (init : Nat → MemByte)
    (hsz : size < ptrDiffLimit) (hal : 0 < align) (hba : baseAddr.toNat % align = 0) :
    MemOOBPreserved m (m.alloc size align perm kind baseAddr init hsz hal hba).2 := by
  refine ⟨(Heaplet.alloc_framePreserved m size align perm kind baseAddr init hsz hal hba).2,
    fun x blk blk' hx hx' => ?_⟩
  have hlt : x < m.nextBlock := lt_nextBlock_of_some hx
  rw [alloc_blocks_ne m size align perm kind baseAddr init hsz hal hba (Nat.ne_of_lt hlt),
      hx, Option.some.injEq] at hx'
  subst hx'
  exact ⟨rfl, fun _ _ => rfl⟩

theorem MemOOBPreserved.of_free {m m' : Mem} {b : BlockId} (hf : m.free b = some m') :
    MemOOBPreserved m m' := by
  refine ⟨(Heaplet.free_framePreserved hf).2, fun x blk blk' hx hx' => ?_⟩
  unfold Mem.free at hf
  split at hf
  · split at hf
    · cases hf
      by_cases hxb : x = b
      · subst hxb; simp at hx'
      · simp only [beq_false_of_ne hxb, Bool.false_eq_true, ↓reduceIte, hx, Option.some.injEq] at hx'
        subst hx'; exact ⟨rfl, fun _ _ => rfl⟩
    · cases hf
  · cases hf

theorem MemOOBPreserved.of_freeStack (m : Mem) (bids : List BlockId) :
    MemOOBPreserved m (m.freeStack bids) := by
  refine ⟨⟨Nat.le_refl _, fun x _ hnone => ?_⟩, fun x blk blk' hx hx' => ?_⟩
  · simp [Mem.freeStack, hnone]
  · simp only [Mem.freeStack] at hx'
    by_cases hmem : bids.contains x
    · simp only [hmem, ↓reduceIte, hx] at hx'
      split at hx'
      · cases hx'
      · simp only [Option.some.injEq] at hx'; subst hx'; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte, hx, Option.some.injEq] at hx'
      subst hx'; exact ⟨rfl, fun _ _ => rfl⟩

theorem MemOOBPreserved.of_dropBlock (m : Mem) (b : BlockId) :
    MemOOBPreserved m (m.dropBlock b) := by
  refine ⟨⟨Nat.le_refl _, fun x _ hnone => ?_⟩, fun x blk blk' hx hx' => ?_⟩
  · by_cases hxb : x = b <;> simp [Mem.dropBlock, hxb, hnone]
  · by_cases hxb : x = b
    · subst hxb; simp [Mem.dropBlock] at hx'
    · simp only [Mem.dropBlock, beq_false_of_ne hxb, Bool.false_eq_true, ↓reduceIte,
        hx, Option.some.injEq] at hx'
      subst hx'; exact ⟨rfl, fun _ _ => rfl⟩

private theorem MemOOBPreserved.of_writeVal {m m' : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val} (hw : writeVal m b off ty v = some m') : MemOOBPreserved m m' :=
  let ⟨_, hwb⟩ := writeVal_writeBytes hw
  MemOOBPreserved.of_writeBytes hwb

private theorem MemOOBPreserved.of_writePlace {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} {rv r : ExprRes}
    (hw : writePlace tags m b off ty rv = some (r, m')) : MemOOBPreserved m m' :=
  let ⟨_, hwb⟩ := writePlace_writeBytes hw
  MemOOBPreserved.of_writeBytes hwb

private theorem stepCompInit_mem_eq {ty : CTy} {buf : List MemByte} {fs : List ExprFrame}
    {m m' : Mem} {mods mods' : ModSet} {es' : ExprState}
    {todo : List (Nat × CTy × Sum CExpr (List UInt8))}
    (h : stepCompInit ty buf fs m mods todo = some (es', m', mods')) : m' = m := by
  induction todo generalizing buf with
  | nil => cases h; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, fty, e | bs⟩
    · cases h; rfl
    · simp only [stepCompInit, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨buf1, _, hrest⟩
      exact ih hrest

private theorem MemOOBPreserved.of_stepExprPure {env : Env} {m m' : Mem} {mods mods' : ModSet}
    {es es' : ExprState}
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods')) :
    MemOOBPreserved m m' := by
  unfold stepExprPure at h
  split at h
  all_goals try cases h
  all_goals try exact MemOOBPreserved.refl m
  all_goals try (
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, h1⟩; cases h1
    exact MemOOBPreserved.refl m)
  all_goals try (
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure,
      Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, rfl, _⟩
    exact MemOOBPreserved.refl m)
  · -- lvalue identifier, including a function designator under address-of
    split at h <;> first
      | (cases h; exact MemOOBPreserved.refl m)
      | (simp only [Option.map_eq_some_iff] at h
         obtain ⟨⟨_, _, _⟩, _, heq⟩ := h; cases heq
         exact MemOOBPreserved.refl m)
      | cases h
  · -- var rval
    split at h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩; cases h1
      exact MemOOBPreserved.refl m
    · split at h
      · cases h; exact MemOOBPreserved.refl m
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩; cases h1
        exact MemOOBPreserved.refl m
  · -- vaStart
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact MemOOBPreserved.of_writeBytes hwb
  · -- vaEnd
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, m1, hwb, _, rfl, _⟩
    exact MemOOBPreserved.of_writeBytes hwb
  · -- compoundLit
    split at h <;> first
      | (simp only [bind, Option.bind_eq_some_iff] at h
         rcases h with ⟨_, _, hsc⟩
         rw [stepCompInit_mem_eq hsc]; exact MemOOBPreserved.refl m)
      | (split at h <;> first | (cases h; exact MemOOBPreserved.refl m) | cases h)
  · -- logAndF
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨b, _, h1⟩
    cases b <;> (cases h1; exact MemOOBPreserved.refl m)
  · -- logOrF
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨b, _, h1⟩
    cases b <;> (cases h1; exact MemOOBPreserved.refl m)
  · -- derefF
    split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, rfl, _⟩; exact MemOOBPreserved.refl m
      · cases h
    · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
      rcases h with ⟨_, _, h1⟩
      split at h1
      · cases h1; exact MemOOBPreserved.refl m
      · cases h1
    · cases h
  · -- indexIdxF
    split at h
    · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
      rcases h with ⟨_, _, _, _, h1⟩
      split at h1
      · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, _, rfl, _⟩; exact MemOOBPreserved.refl m
      · cases h1
    · cases h
  · -- memberF
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, _, rfl, _⟩; exact MemOOBPreserved.refl m
  · -- arrowF
    split at h
    · split at h
      · simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, _, _, _, rfl, _⟩; exact MemOOBPreserved.refl m
      · cases h
    · cases h
  · -- assignRhsF
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
    rcases h with ⟨_, _, h1⟩
    split at h1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨_, m1⟩, hwp, _, rfl, _⟩
      exact MemOOBPreserved.of_writePlace hwp
    · split at h1
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, _, ⟨_, m1⟩, hwp, _, rfl, _⟩
          exact MemOOBPreserved.of_writePlace hwp
        · cases h1
      · simp only [Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨_, _, h2⟩
        split at h2
        · simp only [Option.bind_eq_some_iff] at h2
          rcases h2 with ⟨⟨_, iv⟩, _, h3⟩
          split at h3
          · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h3
            rcases h3 with ⟨_, _, _, _, _, rfl, _⟩
            exact MemOOBPreserved.refl m
          · cases h3
        · cases h2
  · -- incDecF
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, _, _, _, m1, hwv, _, rfl, _⟩
    exact MemOOBPreserved.of_writeVal hwv
  · -- compInitF
    simp only [bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, hsc⟩
    rw [stepCompInit_mem_eq hsc]; exact MemOOBPreserved.refl m

private theorem MemOOBPreserved.of_unwindReturn {m m' : Mem} {blks : List BlockId} {k : Cont}
    {re : Env} {rb : List BlockId} {rt : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {rk : Cont}
    (h : unwindReturn m blks k = some (re, rb, rt, m', fs, ctx, rk)) : MemOOBPreserved m m' := by
  rw [unwindReturn_eq] at h
  cases hi : retInfo blks k with
  | none => simp [hi] at h
  | some r =>
    simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl, _, _, _⟩ := h
    exact MemOOBPreserved.of_freeStack m r.2.2.2.1

private theorem MemOOBPreserved.of_unwindBreak {m m' : Mem} {env e' : Env}
    {blks b' : List BlockId} {k k' : Cont}
    (h : unwindBreak m env blks k = some (e', b', m', k')) : MemOOBPreserved m m' := by
  rw [unwindBreak_eq] at h
  cases hi : breakInfo env blks k with
  | none => simp [hi] at h
  | some r =>
    simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact MemOOBPreserved.of_freeStack m r.2.2.1

private theorem MemOOBPreserved.of_unwindContinue {m m' : Mem} {env e' : Env}
    {blks b' : List BlockId} {k k' : Cont} {c? stp? : Option CExpr} {bd : CStmt} {isDo : Bool}
    (h : unwindContinue m env blks k = some (c?, stp?, bd, isDo, e', b', m', k')) :
    MemOOBPreserved m m' := by
  induction k generalizing m env blks with
  | stop _ | callFrame _ _ _ _ _ _ _ _ => cases h
  | stmts _ rest ih | switchCont rest ih => exact ih h
  | loop _ _ _ _ _ =>
    simp only [unwindContinue, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h
    exact MemOOBPreserved.refl m
  | blockEnd se sb rest ih =>
    exact (MemOOBPreserved.of_freeStack m blks).trans (ih h)

private theorem MemOOBPreserved.of_gotoInCont {lbl : String} {m m' : Mem} {env e' : Env}
    {blks b' : List BlockId} {k k' : Cont} {s' : CStmt}
    (h : gotoInCont lbl m env blks k = some (s', e', b', m', k')) :
    MemOOBPreserved m m' := by
  induction k generalizing m env blks with
  | stop _ => cases h
  | stmts ss rest ih =>
    simp only [gotoInCont] at h
    cases hf : findInStmts lbl env blks rest ss with
    | some r =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl, _⟩ := h
      exact MemOOBPreserved.refl m
    | none => simp only [hf] at h; exact ih h
  | blockEnd se sb rest ih =>
    exact (MemOOBPreserved.of_freeStack m blks).trans (ih h)
  | loop c? stp? body isDo rest ih =>
    simp only [gotoInCont] at h
    cases hf : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some r =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl, _⟩ := h
      exact MemOOBPreserved.refl m
    | none => simp only [hf] at h; exact ih h
  | switchCont rest ih => exact ih h
  | callFrame re rb rt fnBody fs ctx rest =>
    simp only [gotoInCont] at h
    cases hf : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some r =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl, _⟩ := h
      exact MemOOBPreserved.refl m
    | none => simp [hf] at h

private theorem MemOOBPreserved.of_pushCallParams {tags : TypeEnv} {base : Nat → UInt64} :
    ∀ {idx : Nat} {pvs : List (Param × Val)} {m m' : Mem} {env env' : Env} {blks blks' : List BlockId},
      pushCallParams tags m base idx pvs env blks = some (env', blks', m') →
      MemOOBPreserved m m'
  | _, [], m, m', _, _, _, _, h => by
    simp only [pushCallParams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact MemOOBPreserved.refl m
  | idx, (p, v) :: rest, m, m', env, env', blks, blks', h => by
    simp only [pushCallParams] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.bind_eq_some_iff] at h
          rcases h with ⟨m2, hwr, hrest⟩
          exact (MemOOBPreserved.of_alloc ..).trans
            ((MemOOBPreserved.of_writeVal hwr).trans (MemOOBPreserved.of_pushCallParams hrest))
        · cases h
      · cases h
    · cases h

/-- Concrete memory component of a non-`.ub` `RunState`. -/
def stateMem : RunState → Option Mem
  | .running _ _ _ m _ _ => some m
  | .returned _ m _ => some m
  | .ub => none

private theorem stateMem_loopNext (c? stp? : Option CExpr) (body : CStmt) (isDo : Bool)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    stateMem (loopNext c? stp? body isDo env blks m os k) = some m := by
  cases isDo <;> cases stp? <;> cases c? <;> rfl

private theorem stepDet_mem_rel {s1 : RunState} {d : DetStep} {m1 : Mem}
    (hd : stepDet prog cfg s1 = some d) (hm1 : stateMem s1 = some m1) :
    match d with
    | .next s2 => ∀ m2, stateMem s2 = some m2 → MemOOBPreserved m1 m2
    | .allocStr _ _ _ _ _ _ m _ _ => m = m1
    | .allocLocal _ _ _ _ _ m _ _ => m = m1
    | .callFn _ _ _ _ _ _ _ m _ _ => m = m1
    | .readUndefInt _ _ _ _ _ _ _ m _ _ => m = m1 := by
  cases s1 with
  | ub | returned _ _ _ => cases hd
  | running ctrl env blks m os k =>
    simp only [stateMem, Option.some.injEq] at hm1
    subst hm1
    cases ctrl with
    | expr es ctx mods =>
      cases es with
      | eval w e fs =>
        cases w <;> cases e <;> unfold stepDet at hd <;> dsimp only at hd
        all_goals try (cases hd; rfl)
        all_goals (
          simp only [Option.map_eq_some_iff] at hd
          rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
          intro m2 hm2; cases hm2
          exact MemOOBPreserved.of_stepExprPure hsp)
      | ret rv fs =>
        cases fs with
        | nil =>
          cases rv with
          | lval _ _ _ =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try cases hd
            · intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
            · rfl
            · intro m2 hm2; split at hm2 <;> (cases hm2; exact MemOOBPreserved.refl m)
          | structVal bs _ =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            all_goals try cases hd
            · intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
            · cases hq : k.topRetTy.unqual <;> simp only [hq] at hd <;> try cases hd
              all_goals (
                by_cases hlen : (bs.length == sizeofTy prog.tags k.topRetTy) = true
                · simp only [hlen, ↓reduceIte, Option.some.injEq] at hd; subst hd
                  intro m2 hm2
                  cases hu : unwindReturn m blks k with
                  | none => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
                  | some r => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_unwindReturn hu
                · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hd; cases hd)
            · rfl
            · intro m2 hm2; split at hm2 <;> (cases hm2; exact MemOOBPreserved.refl m)
          | rval v ty =>
            cases ctx <;> unfold stepDet at hd <;> dsimp only at hd
            · cases v <;> (cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m)
            · cases hv : k.topRetTy.isVoid with
              | true =>
                simp only [hv, ↓reduceIte, Option.some.injEq] at hd; subst hd
                intro m2 hm2
                cases hu : unwindReturn m blks k with
                | none => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
                | some r => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_unwindReturn hu
              | false =>
                simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hd
                rcases hd with ⟨cv, _, rfl⟩
                intro m2 hm2
                cases hu : unwindReturn m blks k with
                | none => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
                | some r => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_unwindReturn hu
            · cases v <;> (cases hd; rfl)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩
              intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩
              intro m2 hm2; cases b <;> (cases hm2; exact MemOOBPreserved.refl m)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩
              intro m2 hm2; cases b <;> (cases hm2; exact MemOOBPreserved.refl m)
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨b, _, rfl⟩
              intro m2 hm2; cases b <;> (cases hm2; exact MemOOBPreserved.refl m)
            · cases v <;> (cases hd; intro m2 hm2; split at hm2 <;> (cases hm2; exact MemOOBPreserved.refl m))
            · simp only [Option.bind_some, Option.map_eq_some_iff] at hd
              rcases hd with ⟨p, _, rfl⟩
              intro m2 hm2; split at hm2 <;> (cases hm2; exact MemOOBPreserved.refl m)
        | cons f rest =>
          cases f with
          | derefF w =>
            cases w with
            | lval =>
              cases rv with
              | rval v _ =>
                cases v <;> (
                  unfold stepDet at hd; dsimp only at hd
                  simp only [Option.map_eq_some_iff] at hd
                  rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                  intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp)
              | lval _ _ _ | structVal _ _ =>
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
            | rval =>
              cases rv with
              | rval v _ =>
                cases v with
                | ptr b off =>
                  unfold stepDet at hd; dsimp only at hd
                  cases hsp : stepExprPure prog cfg env m mods (.ret (.rval (.ptr b off) _) (.derefF .rval :: rest)) with
                  | some r =>
                    rw [hsp] at hd
                    cases hd
                    intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
                  | none =>
                    rw [hsp] at hd
                    simp only [Option.map_eq_some_iff] at hd
                    rcases hd with ⟨p, _, rfl⟩; rfl
                | _ =>
                  unfold stepDet at hd; dsimp only at hd
                  simp only [Option.map_eq_some_iff] at hd
                  rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                  intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
              | lval _ _ _ | structVal _ _ =>
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
          | callFnF args =>
            cases args with
            | nil =>
              cases rv with
              | rval v _ =>
                cases v with
                | fnPtr sym => unfold stepDet at hd; cases hd; rfl
                | _ =>
                  unfold stepDet at hd; dsimp only at hd
                  simp only [Option.map_eq_some_iff] at hd
                  rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                  intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
              | lval _ _ _ | structVal _ _ =>
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
            | cons _ _ =>
              cases rv with
              | rval v _ =>
                cases v <;> (
                  unfold stepDet at hd; dsimp only at hd
                  simp only [Option.map_eq_some_iff] at hd
                  rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                  intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp)
              | lval _ _ _ | structVal _ _ =>
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
          | callArgF sym fnTy done todo =>
            cases todo with
            | nil =>
              cases rv with
              | rval v _ => cases v <;> (unfold stepDet at hd; cases hd; rfl)
              | lval _ _ _ | structVal _ _ =>
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
            | cons _ _ =>
              cases rv with
              | rval v _ =>
                cases v <;> (
                  unfold stepDet at hd; dsimp only at hd
                  simp only [Option.map_eq_some_iff] at hd
                  rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                  intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp)
              | lval _ _ _ | structVal _ _ =>
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
          | _ =>
            cases rv with
            | rval v _ =>
              cases v <;> (
                unfold stepDet at hd; dsimp only at hd
                simp only [Option.map_eq_some_iff] at hd
                rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
                intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp)
            | lval _ _ _ | structVal _ _ =>
              unfold stepDet at hd; dsimp only at hd
              simp only [Option.map_eq_some_iff] at hd
              rcases hd with ⟨⟨es', m', mods'⟩, hsp, rfl⟩
              intro m2 hm2; cases hm2; exact MemOOBPreserved.of_stepExprPure hsp
    | stmt st =>
      cases st with
      | nop =>
        cases k with
        | stmts ss rest =>
          cases ss <;> (unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m)
        | switchCont rest =>
          unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
        | blockEnd se sb rest =>
          unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
        | loop c? stp? body isDo rest =>
          unfold stepDet at hd; cases hd; intro m2 hm2; rw [stateMem_loopNext] at hm2; cases hm2; exact MemOOBPreserved.refl m
        | stop rt =>
          unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
        | callFrame re rb rt _ fs ctx rest =>
          unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
      | expr _ | decl _ | ifStmt _ _ _ | whileStmt _ _ | doWhileStmt _ _
      | switchStmt _ _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ | fallthrough =>
        unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
      | asmStmt _ _ _ _ => unfold stepDet at hd; cases hd
      | decls ds =>
        cases ds with
        | nil => unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
        | cons d rest =>
          unfold stepDet at hd; dsimp only at hd
          split at hd
          · cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
          · split at hd
            · cases hd; rfl
            · cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
            · cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
      | block ss =>
        cases ss <;> (unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m)
      | forStmt init? c? stp? body =>
        cases init? <;> (try cases c?) <;> (unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m)
      | breakStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨e', b', m', k'⟩, hu, rfl⟩
        intro m2 hm2; cases hm2; exact MemOOBPreserved.of_unwindBreak hu
      | continueStmt =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨c?, stp?, bd, isDo, e', b', m', k'⟩, hu, rfl⟩
        intro m2 hm2; rw [stateMem_loopNext] at hm2; cases hm2; exact MemOOBPreserved.of_unwindContinue hu
      | gotoStmt lbl =>
        unfold stepDet at hd; dsimp only at hd
        simp only [Option.map_eq_some_iff] at hd
        rcases hd with ⟨⟨s', e', b', m', k'⟩, hg, rfl⟩
        intro m2 hm2; cases hm2; exact MemOOBPreserved.of_gotoInCont hg
      | returnStmt val? =>
        cases val? with
        | some e =>
          unfold stepDet at hd; cases hd; intro m2 hm2; cases hm2; exact MemOOBPreserved.refl m
        | none =>
          unfold stepDet at hd; dsimp only at hd
          split at hd
          · cases hd
            intro m2 hm2
            cases hu : unwindReturn m blks k with
            | none => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_freeStack m blks
            | some r => rw [hu] at hm2; cases hm2; exact MemOOBPreserved.of_unwindReturn hu
          · cases hd

/-- Single operational `Step` preserves `MemOOBPreserved` whenever `ext` does. -/
theorem step_oob_preserved (hext : ExtOOBPreserved ext) {s1 s2 : RunState} {m1 m2 : Mem}
    (hstep : Step prog cfg ext s1 s2)
    (hm1 : stateMem s1 = some m1) (hm2 : stateMem s2 = some m2) :
    MemOOBPreserved m1 m2 := by
  cases hstep with
  | det hd => exact stepDet_mem_rel hd hm1 m2 hm2
  | det_ub _ | localDecl_ub _ | call_internal_ub _ | call_ext_ub _ => cases hm2
  | readUndefInt hd _ =>
    have hmeq : _ = m1 := stepDet_mem_rel hd hm1
    simp only [stateMem, Option.some.injEq] at hm2
    subst hmeq hm2
    exact MemOOBPreserved.refl _
  | strLit hd hsz halloc =>
    rename_i str _ _ _ _ _ base m0 m' _ _ _
    have hmeq : m0 = m1 := stepDet_mem_rel hd hm1
    simp only [stateMem, Option.some.injEq] at hm2
    subst hmeq hm2
    have h := MemOOBPreserved.of_alloc m0 (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    rw [halloc] at h
    exact h
  | localDecl hd hsz hal hba halloc hwr =>
    rename_i d init? _ _ _ base m0 m_alloc m_wr bid _ _
    have hmeq : m0 = m1 := stepDet_mem_rel hd hm1
    simp only [stateMem, Option.some.injEq] at hm2
    subst hmeq hm2
    have h1 := MemOOBPreserved.of_alloc m0 (max 1 (sizeofTy prog.tags d.ty))
      (max 1 (alignofTy prog.tags d.ty)) .rw .stack base (fun _ => .undef) hsz hal hba
    rw [halloc] at h1
    cases init? with
    | none =>
      simp only at hwr; subst hwr; exact h1
    | some rv =>
      obtain ⟨r, hwp⟩ := hwr
      exact h1.trans (MemOOBPreserved.of_writePlace hwp)
  | call_internal hd _ _ hpush =>
    have hmeq : _ = m1 := stepDet_mem_rel hd hm1
    simp only [stateMem, Option.some.injEq] at hm2
    subst hmeq hm2
    exact MemOOBPreserved.of_pushCallParams hpush
  | call_ext hd hnfn hsig hco he =>
    rename_i m0 os0 out k0
    have hmeq : m0 = m1 := stepDet_mem_rel hd hm1
    subst hmeq
    cases out with
    | ub => cases hm2
    | ok ret m' os' =>
      simp only [stateMem, Option.some.injEq] at hm2
      subst hm2
      exact hext _ _ _ _ _ _ _ he

/-- Multi-step operational trace `Star (Step prog cfg ext)` preserves `MemOOBPreserved`. -/
theorem star_oob_preserved (hext : ExtOOBPreserved ext) {s1 s2 : RunState} {m1 m2 : Mem}
    (hstar : Star (Step prog cfg ext) s1 s2)
    (hm1 : stateMem s1 = some m1) (hm2 : stateMem s2 = some m2) :
    MemOOBPreserved m1 m2 := by
  induction hstar generalizing m2 with
  | refl => rw [hm1, Option.some.injEq] at hm2; subst hm2; exact MemOOBPreserved.refl m1
  | tail hst hstep ih =>
    rename_i y z
    have hy : ∃ my, stateMem y = some my := by
      cases y with
      | running _ _ _ my _ _ => exact ⟨my, rfl⟩
      | returned _ _ _ => exact False.elim (step_not_returned hstep)
      | ub => exact False.elim (step_not_ub hstep)
    obtain ⟨my, hmy⟩ := hy
    exact (ih hmy).trans (step_oob_preserved hext hstep hmy hm2)

/-- Two concrete `Machine.Block` values with equal metadata and equal byte functions are equal. -/
theorem Block.eq_of_meta_bytes {b1 b2 : Block}
    (hm : BlockMeta.ofBlock b1 = BlockMeta.ofBlock b2)
    (hb : ∀ o, b1.bytes o = b2.bytes o) : b1 = b2 := by
  cases b1; cases b2
  simp only [BlockMeta.ofBlock, BlockMeta.mk.injEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
  have hfun : _ = _ := funext hb
  subst hfun
  rfl

/-- Lift `PCMSt m' Q (frameOutsidePCM m allowed)` directly to byte-for-byte preservation
of all pre-existing blocks outside `allowed` on `[0, blk.size)`. -/
theorem PCMSt.frameOutside_bytes {m m' : Mem} {Q : PProp} {allowed : BlockSet}
    (hs : PCMSt m' Q (frameOutsidePCM m allowed)) :
    ∀ b blk, m.blocks b = some blk → ¬ allowed b →
      ∃ blk', m'.blocks b = some blk' ∧
        BlockMeta.ofBlock blk' = BlockMeta.ofBlock blk ∧
        ∀ o < blk.size, blk'.bytes o = blk.bytes o := by
  intro b blk hb hna
  obtain ⟨h, _, hH⟩ := hs
  have hv := hH.valid_frame
  have hF : C99.Logic.frameOutside m allowed b = some blk := by
    rw [C99.Logic.frameOutside_of_not_allowed hna, hb]
  have hdealloc : (frameOutsidePCM m allowed).dealloc b = some (blk.size, blk.kind) := by
    simp [frameOutsidePCM, Heaplet.ofPMem, hF]
  have hmeta : (frameOutsidePCM m allowed).blockMeta b = some (BlockMeta.ofBlock blk) := by
    simp [frameOutsidePCM, Heaplet.ofPMem, hF]
  obtain ⟨blk', hblk', _, _⟩ := hv.2.2 b blk.size blk.kind hdealloc
  have hbm := (hv.2.1 b (BlockMeta.ofBlock blk) hmeta).2 blk' hblk'
  refine ⟨blk', hblk', hbm, fun o ho => ?_⟩
  have hbyte : (frameOutsidePCM m allowed).bytes (b, o) = some (Frac.full, blk.bytes o) := by
    simp [frameOutsidePCM, Heaplet.ofPMem, hF, ho]
  obtain ⟨blk'', hblk'', _, hbv⟩ := hv.1 b o Frac.full (blk.bytes o) hbyte
  rw [hblk', Option.some.injEq] at hblk''
  subst hblk''
  exact hbv

/-- Lift `PCMSt m' Q (frameOutsidePCM m allowed)` directly to `C99.Spec.FramePreserved m m' allowed`. -/
theorem PCMSt.framePreserved {m m' : Mem} {Q : PProp} {allowed : BlockSet}
    (hs : PCMSt m' Q (frameOutsidePCM m allowed))
    (hoob : MemOOBPreserved m m')
    (hnew : ∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
      blk.kind = .global ∧ blk.perm = .ro) :
    C99.Spec.FramePreserved m m' allowed := by
  refine ⟨?_, hnew⟩
  intro b hsome hna
  cases hb : m.blocks b with
  | none => simp [hb] at hsome
  | some blk =>
    obtain ⟨blk', hblk', hbm, hin⟩ := hs.frameOutside_bytes b blk hb hna
    obtain ⟨_, hout⟩ := hoob.2 b blk blk' hb hblk'
    have heq : blk' = blk := Block.eq_of_meta_bytes hbm fun o => by
      by_cases ho : o < blk.size
      · exact hin o ho
      · exact hout o (Nat.le_of_not_lt ho)
    subst heq
    exact hblk'

/-- **Direct Frame Adequacy Theorem (`WP.adequacy_frame`)**:
lifts a PCM postcondition `PCMSt m' (Q rv) (frameOutsidePCM m0 allowed)` proved via
step-indexed `WP` directly into `C99.Sem.Safe` + `C99.Spec.FramePreserved m0 m' allowed`
(with zero `withObserver` plumbing!). -/
theorem WP.adequacy_frame {s0 : RunState} {m0 : Mem} {allowed : BlockSet}
    {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hm0 : stateMem s0 = some m0)
    (hoobExt : ExtOOBPreserved ext)
    (hnew : ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      ∀ b blk, m0.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
        blk.kind = .global ∧ blk.perm = .ro)
    (hwp : ∀ n, WP prog cfg ext n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameOutsidePCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameOutsidePCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  obtain ⟨hsafe, hpost⟩ := WP.adequacy hwp
  refine ⟨hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsPCM, hP⟩ := hpost rv m' os' hstar
  have hoob := star_oob_preserved hoobExt hstar hm0 rfl
  exact ⟨hsPCM, hP, hsPCM.framePreserved hoob (hnew rv m' os' hstar)⟩

/-- **Direct Frame Adequacy Theorem for Terminating `WPTermSep`**:
lifts a PCM postcondition proved via `WPTermSep` directly into `C99.Sem.TerminatesSafely`
+ `C99.Spec.FramePreserved m0 m' allowed`. -/
theorem WPTermSep.adequacy_frame {s0 : RunState} {m0 : Mem} {allowed : BlockSet}
    {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hm0 : stateMem s0 = some m0)
    (hoobExt : ExtOOBPreserved ext)
    (hnew : ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      ∀ b blk, m0.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
        blk.kind = .global ∧ blk.perm = .ro)
    (hw : WPTermSep prog cfg ext s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameOutsidePCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.TerminatesSafely prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameOutsidePCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  obtain ⟨hterm, hpost⟩ := WPTermSep.adequacy hw
  refine ⟨hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsPCM, hP⟩ := hpost rv m' os' hstar
  have hoob := star_oob_preserved hoobExt hstar hm0 rfl
  exact ⟨hsPCM, hP, hsPCM.framePreserved hoob (hnew rv m' os' hstar)⟩

/-- Top-level call-state specialization of `WP.adequacy_frame` deriving the new-block
condition automatically from `ExtNewBlocksOk ext allowed`. -/
theorem WP.adequacy_frame_call {s0 : RunState} {f : String} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m0 : Mem} {os0 : OSState} {rt : CTy}
    {allowed : BlockSet} {Q : Val → PProp} {Post : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s0 = some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop rt)))
    (hoobExt : ExtOOBPreserved ext)
    (hnewExt : C99.Logic.ExtNewBlocksOk ext allowed)
    (hwp : ∀ n, WP prog cfg ext n s0
      (fun rv m' os' => PCMSt m' (Q rv) (frameOutsidePCM m0 allowed) ∧ Post rv m' os')) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      PCMSt m' (Q rv) (frameOutsidePCM m0 allowed) ∧
      Post rv m' os' ∧
      C99.Spec.FramePreserved m0 m' allowed := by
  have hm0 : stateMem s0 = some m0 := by
    obtain ⟨ctrl, rfl, _⟩ := C99.Logic.stepDet_callFn_inv hd
    rfl
  exact WP.adequacy_frame hm0 hoobExt
    (fun _ _ _ hstar => C99.Logic.star_new_blocks_ok hnewExt hd hstar) hwp

end CoreWP

/-! ## 3. PCM Function Specifications (`PCMFnSpec`), Löb Induction & First-Class `FnPtr` -/

/-- Function specification over the byte-granular fractional PCM (`PProp`).
Fractional permissions (`Frac`) natively capture read-only shared resources inside `pre`
and `post`, eliminating the need for a separate `ro` channel. -/
structure PCMFnSpec where
  paramTys : List CTy
  variadic : Bool := false
  retTy    : CTy
  ghost    : Type := Unit
  pre      : ghost → List Val → PProp
  post     : ghost → List Val → Val → PProp
  preOS    : ghost → List Val → OSState → Prop := fun _ _ _ => True
  postOS   : ghost → List Val → OSState → Val → OSState → Prop := fun _ _ _ _ _ => True

/-- PCM specification table `Γ`. -/
abbrev PCMSpecTable := String → Option PCMFnSpec

/-- Definition signature agreement for `PCMFnSpec`. -/
structure PCMFnDefOK (fn : FnDef) (S : PCMFnSpec) : Prop where
  params   : fn.params.map (·.ty) = S.paramTys
  variadic : fn.variadic = S.variadic
  retTy    : fn.retTy = S.retTy

/-- Step-indexed semantic validity of symbol `f` against `S` up to index `n`.
Quantifies over arbitrary caller frame `F`, caller continuation, and outer postcondition `Φ`. -/
def PCMFnValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (n : Nat) (f : String) (S : PCMFnSpec) : Prop :=
  ∀ (j : Nat), j ≤ n →
    ∀ (s : RunState) (fnTy : CTy) (argVals : List (Val × CTy))
      (fs : List ExprFrame) (ctx : ExprCtx) (env : Env) (blks : List BlockId)
      (m : Mem) (os : OSState) (k : Cont) (args : List Val)
      (g : S.ghost) (F : Heaplet) (Φ : Val → Mem → OSState → Prop),
      stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic →
      coerceCallArgs m S.paramTys S.variadic argVals = some args →
      PCMSt m (S.pre g args) F →
      S.preOS g args os →
      (∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
        WP prog cfg ext j
          (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) →
      WP prog cfg ext j s Φ

/-- Every entry in specification table `Γ` is valid at index `n`. -/
def PCMTableValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (Γ : PCMSpecTable) (n : Nat) : Prop :=
  ∀ f S, Γ f = some S → PCMFnValid prog cfg ext n f S

/-- Body proof obligation for internal function `f` against `S` at step index `n`. -/
def PCMBodyValid (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (n : Nat) (f : String) (fn : FnDef) (S : PCMFnSpec) : Prop :=
  ∀ (args : List Val) (argVals : List (Val × CTy)) (g : S.ghost) (F : Heaplet)
    (m : Mem) (os : OSState) (env : Env) (blks : List BlockId)
    (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont)
    (Φ : Val → Mem → OSState → Prop),
    coerceCallArgs m S.paramTys S.variadic argVals = some args →
    PCMSt m (S.pre g args) F →
    S.preOS g args os →
    (∀ rv m' os', PCMSt m' (S.post g args rv) F → S.postOS g args os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) →
    (∃ callEnv callBlks m1,
      pushCallParams prog.tags m (fun _ => 0) 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics f ++ prog.globalEnv) [] = some (callEnv, callBlks, m1)) ∧
    ∀ base callEnv callBlks m1,
      pushCallParams prog.tags m base 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics f ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      WP prog cfg ext n
        (.running (.stmt fn.body) callEnv callBlks m1 os
          (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ

section FnSpecs
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

theorem PCMFnValid.le {m n : Nat} {f : String} {S : PCMFnSpec} (hmn : m ≤ n)
    (h : PCMFnValid prog cfg ext n f S) : PCMFnValid prog cfg ext m f S :=
  fun j hj => h j (Nat.le_trans hj hmn)

theorem PCMTableValid.le {Γ : PCMSpecTable} {m n : Nat} (hmn : m ≤ n)
    (h : PCMTableValid prog cfg ext Γ n) : PCMTableValid prog cfg ext Γ m :=
  fun f S hf => (h f S hf).le hmn

theorem PCMFnValid.zero (f : String) (S : PCMFnSpec) : PCMFnValid prog cfg ext 0 f S := by
  intro j hj s _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ _ _ _
  have hj0 : j = 0 := Nat.le_zero.mp hj
  subst hj0
  exact ⟨not_isUB_of_det_some hd, fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)⟩

/-- Step-indexed Löb step: a body verified at all `i ≤ n` yields `PCMFnValid` at `n + 1`
because entering the call consumes one operational step. -/
theorem pcm_fnValid_succ_of_body {n : Nat} {f : String} {fn : FnDef} {S : PCMFnSpec}
    (hfn : prog.fns f = some fn) (hok : PCMFnDefOK fn S)
    (hb : ∀ i, i ≤ n → PCMBodyValid prog cfg ext i f fn S) :
    PCMFnValid prog cfg ext (n + 1) f S := by
  intro j hj s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre hpreOS hk
  cases j with
  | zero =>
    exact ⟨not_isUB_of_det_some hd, fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq)⟩
  | succ i =>
    have hi : i ≤ n := Nat.le_of_succ_le_succ hj
    have hco' : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some args := by
      rw [hok.params, hok.variadic]; exact hco
    obtain ⟨hwit, hbody⟩ := hb i hi args argVals g F m os env blks fs ctx k Φ hco hpre hpreOS
      (fun rv m' os' hq hqOS => (hk rv m' os' hq hqOS).pred)
    refine ⟨not_isUB_of_det_some hd,
      fun v m os heq => False.elim (not_returned_of_det_some hd v m os heq), ?_⟩
    intro s' hstep
    obtain ⟨base, callEnv, callBlks, m', hpush, rfl⟩ :=
      step_call_internal_inv hd hfn hco' hwit hstep
    exact hbody base callEnv callBlks m' hpush

/-- **Step-Indexed Löb Induction (`pcm_table_valid`)**:
closes arbitrary direct and mutual recursion over the PCM specification table `Γ` without
any call-graph ordering or termination measure. -/
theorem pcm_table_valid {Γ : PCMSpecTable}
    (hentries : ∀ f S, Γ f = some S →
      (∀ n, PCMFnValid prog cfg ext n f S) ∨
      (∃ fn, prog.fns f = some fn ∧ PCMFnDefOK fn S ∧
        ∀ n, PCMTableValid prog cfg ext Γ n → PCMBodyValid prog cfg ext n f fn S)) :
    ∀ n, PCMTableValid prog cfg ext Γ n := by
  intro n
  induction n with
  | zero => exact fun f S _ => PCMFnValid.zero f S
  | succ n ih =>
    intro f S hΓ
    rcases hentries f S hΓ with hall | ⟨fn, hfn, hok, hbody⟩
    · exact hall (n + 1)
    · exact pcm_fnValid_succ_of_body hfn hok (fun i hi => hbody i (ih.le hi))

/-- Construct a computable specification table from an association list. -/
def PCMSpecTable.ofList (l : List (String × PCMFnSpec)) : PCMSpecTable := fun f => l.lookup f

/-- Direct frame-polymorphic call rule for `WP`: splits `S.pre g args ∗ R`, frames `R`
untouched into the semantic frame, and returns `S.post g args rv ∗ R`. -/
theorem WP.call {n : Nat} {s : RunState} {f : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hValid : PCMFnValid prog cfg ext n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (S.pre g args ∗ R) F)
    (hpreOS : S.preOS g args os)
    (hk : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) F → S.postOS g args os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n s Φ := by
  obtain ⟨hR, hr, hcRF, hsPre⟩ := hs.frame_in
  refine hValid n (Nat.le_refl n) s fnTy argVals fs ctx env blks m os k args g
    (Heaplet.op hR F) Φ hd hsig hco hsPre hpreOS ?_
  intro rv m' os' hsPost hpostOS
  exact hk rv m' os' (PCMSt.frame_out hr hcRF hsPost) hpostOS

/-- Direct adequacy of a verified PCM specification table at a top-level call site:
produces `C99.Sem.Safe` + postcondition `PCMSt m' (S.post g args rv) F` with zero `withObserver`! -/
theorem WP.entry_adequacy {Γ : PCMSpecTable} (hΓ : ∀ n, PCMTableValid prog cfg ext Γ n)
    {f : String} {S : PCMFnSpec} (hf : Γ f = some S)
    {s0 : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {env : Env} {m0 : Mem} {os0 : OSState} {args : List Val}
    {g : S.ghost} {R : PProp} {F : Heaplet}
    (hd : stepDet prog cfg s0 =
      some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop S.retTy)))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m0 S.paramTys S.variadic argVals = some args)
    (hpre : PCMSt m0 (S.pre g args ∗ R) F)
    (hpreOS : S.preOS g args os0)
    (hret : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) F → S.postOS g args os0 rv os' →
      (S.retTy.isVoid = true ∧ rv = .void) ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    C99.Sem.Safe prog cfg ext s0 ∧
    ∀ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') →
      ∃ rv0, PCMSt m' (S.post g args rv0 ∗ R) F ∧ S.postOS g args os0 rv0 os' ∧
        (if S.retTy.isVoid then rv = .void else castVal m' S.retTy rv0 = some rv) := by
  refine WP.adequacy (Φ := fun rv m' os' =>
    ∃ rv0, PCMSt m' (S.post g args rv0 ∗ R) F ∧ S.postOS g args os0 rv0 os' ∧
      (if S.retTy.isVoid then rv = .void else castVal m' S.retTy rv0 = some rv)) ?_
  intro n
  refine WP.call g hd (hΓ n f S hf) hsig hco hpre hpreOS ?_
  intro rv0 m' os' hsPost hpostOS
  have hfs : m'.freeStack [] = m' := freeStack_nil m'
  rcases hret rv0 m' os' hsPost hpostOS with ⟨hv, _⟩ | ⟨cv, hcv⟩
  · refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret ⟨rv0, hsPost, hpostOS, by simp [hv]⟩)
    rw [stepDet_returnVal_stop, hfs]; simp [hv]
  · by_cases hv : S.retTy.isVoid = true
    · refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret ⟨rv0, hsPost, hpostOS, by simp [hv]⟩)
      rw [stepDet_returnVal_stop, hfs]; simp [hv]
    · refine WP.of_det (s' := .returned cv m' os') ?_ (WP.ret ⟨rv0, hsPost, hpostOS, by simp [hv, hcv]⟩)
      rw [stepDet_returnVal_stop, hfs]; simp [hv, hcv]

/-! ### First-Class Function-Pointer Specifications (`FnPtr`) & Indirect Calls (`WP.call_indirect`) -/

/-- Persistent **first-class function-pointer specification assertion**:
asserts on the empty heaplet that runtime value `v` is a function pointer `.fnPtr sym`
whose target `sym` satisfies specification `S` at every step index `j ≤ n`.
Enables uniform verification of indirect calls `(*fp)(args)`, `qsort` comparators,
`inflateBack` callbacks, and OpenSSL `BIO`/`EVP` vtables! -/
def FnPtr (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (n : Nat) (v : Val) (S : PCMFnSpec) : PProp :=
  ⌜∃ sym, v = .fnPtr sym ∧ ∀ j, j ≤ n → PCMFnValid prog cfg ext j sym S⌝

instance (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (n : Nat) (v : Val) (S : PCMFnSpec) :
    Duplicable (FnPtr prog cfg ext n v S) :=
  inferInstanceAs (Duplicable ⌜∃ sym, v = .fnPtr sym ∧ ∀ j, j ≤ n → PCMFnValid prog cfg ext j sym S⌝)

theorem FnPtr.le {m n : Nat} {v : Val} {S : PCMFnSpec} (hmn : m ≤ n) :
    FnPtr prog cfg ext n v S ⊢ FnPtr prog cfg ext m v S := by
  rintro h ⟨⟨sym, hv, hval⟩, rfl⟩
  exact ⟨⟨sym, hv, fun j hj => hval j (Nat.le_trans hj hmn)⟩, rfl⟩

theorem FnPtr.of_valid {n : Nat} {sym : String} {S : PCMFnSpec}
    (h : PCMFnValid prog cfg ext n sym S) :
    pemp ⊢ FnPtr prog cfg ext n (.fnPtr sym) S :=
  ppure_intro ⟨sym, rfl, fun _ hj => h.le hj⟩

theorem FnPtr.of_table {Γ : PCMSpecTable} {n : Nat} {sym : String} {S : PCMFnSpec}
    (hΓ : PCMTableValid prog cfg ext Γ n) (hf : Γ sym = some S) :
    pemp ⊢ FnPtr prog cfg ext n (.fnPtr sym) S :=
  FnPtr.of_valid (hΓ sym S hf)

/-- Extract the underlying symbol name and validity from `FnPtr` inside `PCMSt` while
retaining `FnPtr` (since it is persistent/duplicable). -/
theorem PCMSt.elim_fnPtr {m : Mem} {n : Nat} {v : Val} {S : PCMFnSpec}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (FnPtr prog cfg ext n v S ∗ R) F) :
    ∃ sym, v = .fnPtr sym ∧ (∀ j, j ≤ n → PCMFnValid prog cfg ext j sym S) ∧ PCMSt m R F := by
  obtain ⟨_, ⟨h1, h2, _, rfl, ⟨⟨sym, hv, hval⟩, rfl⟩, hR⟩, hH⟩ := hs
  rw [Heaplet.op_empty_left] at hH
  exact ⟨sym, hv, hval, h2, hR, hH⟩

/-- Dereferencing a function pointer (`*fp`) is a no-op returning `.fnPtr sym` with
the same function-pointer type, preserving `FnPtr` and arbitrary frame `R`. -/
theorem WP.deref_fnPtr {n : Nat} {v : Val} {fnTy retTy : CTy} {paramTys : List CTy}
    {variadic : Bool} {S : PCMFnSpec}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (FnPtr prog cfg ext n v S ∗ R) F)
    (hsig : fnTy.unqual = .fnPtr retTy paramTys variadic)
    (hk : ∀ sym, v = .fnPtr sym →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.fnPtr sym) (.fnPtr retTy paramTys variadic)) fs) ctx mods)
          env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v fnTy) (.derefF .rval :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨sym, rfl, _, _⟩ := hs.elim_fnPtr
  refine WP.of_exprPure ?_ (hk sym rfl)
  simp [stepExprPure, hsig]

/-- Begin evaluating arguments of an indirect call `fp(arg, rest...)` when `fp` holds `v`
described by `FnPtr prog cfg ext n v S`. -/
theorem WP.call_indirect_args {n : Nat} {v : Val} {fnTy : CTy} {S : PCMFnSpec}
    {arg : CExpr} {rest : List CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (FnPtr prog cfg ext n v S ∗ R) F)
    (hk : ∀ sym, v = .fnPtr sym → PCMFnValid prog cfg ext n sym S →
      WP prog cfg ext n
        (.running (.expr (.eval .rval arg (.callArgF sym fnTy [] rest :: fs)) ctx mods)
          env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v fnTy) (.callFnF (arg :: rest) :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨sym, rfl, hval, _⟩ := hs.elim_fnPtr
  exact WP.of_exprPure rfl (hk sym rfl (hval n (Nat.le_refl n)))

/-- **Indirect Function-Pointer Call Rule (`WP.call_indirect`)**:
dispatches a call through any runtime function pointer value `v` witnessed by persistent
`FnPtr prog cfg ext n v S`, framing both `FnPtr prog cfg ext n v S` and an arbitrary
caller frame `R : PProp` identically to a direct call! -/
theorem WP.call_indirect {n : Nat} {s : RunState} {sym : String} {S : PCMFnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hs : PCMSt m (FnPtr prog cfg ext n (.fnPtr sym) S ∗ S.pre g args ∗ R) F)
    (hpreOS : S.preOS g args os)
    (hk : ∀ rv m' os',
      PCMSt m' (FnPtr prog cfg ext n (.fnPtr sym) S ∗ S.post g args rv ∗ R) F →
      S.postOS g args os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n s Φ := by
  have hsDup : PCMSt m (FnPtr prog cfg ext n (.fnPtr sym) S ∗
      (S.pre g args ∗ (FnPtr prog cfg ext n (.fnPtr sym) S ∗ R))) F := by
    refine hs.conseq ?_
    pcm_cancel
  obtain ⟨sym', hsymEq, hval, hsBody⟩ := hsDup.elim_fnPtr
  cases hsymEq
  refine WP.call g hd (hval n (Nat.le_refl n)) hsig hco hsBody hpreOS ?_
  intro rv m' os' hsPost hpostOS
  exact hk rv m' os' (hsPost.conseq (by pcm_cancel)) hpostOS

/-- Zero-argument indirect call rule starting directly from an opaque runtime value `v : Val`
(eliminating even the need to name `sym` at the call site). -/
theorem WP.call_indirect_zero {n : Nat} {v : Val} {S : PCMFnSpec} {fnTy : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (g : S.ghost)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic [] = some [])
    (hs : PCMSt m (FnPtr prog cfg ext n v S ∗ S.pre g [] ∗ R) F)
    (hpreOS : S.preOS g [] os)
    (hk : ∀ rv m' os',
      PCMSt m' (FnPtr prog cfg ext n v S ∗ S.post g [] rv ∗ R) F →
      S.postOS g [] os rv os' →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval v fnTy) (.callFnF [] :: fs)) ctx mods)
        env blks m os k) Φ := by
  obtain ⟨sym, rfl, _, _⟩ := hs.elim_fnPtr
  exact WP.call_indirect g (hd := rfl) hsig hco hs hpreOS hk

end FnSpecs

/-! ## 4. `goto` Statement & Auto-Framed Control Flow (`WP.goto_stmt`, `WP.while_framed`, `WP.if_join`) -/

/-- Memory-independent target resolution for `goto lbl;`:
returns `(targetStmt, targetEnv, targetBlks, freedStackBlks, targetCont)` where
`freedStackBlks` collects all block-scoped stack allocations unwound along the jump. -/
def gotoInfo (lbl : String) (env : Env) (blks : List BlockId) :
    Cont → Option (CStmt × Env × List BlockId × List BlockId × Cont)
  | .stop _ => none
  | .stmts ss rest => match findInStmts lbl env blks rest ss with
    | some (s', e', b', k') => some (s', e', b', [], k')
    | none => gotoInfo lbl env blks rest
  | .blockEnd savedEnv savedBlks rest =>
    (gotoInfo lbl savedEnv savedBlks rest).map fun (s', e', b', acc, k') =>
      (s', e', b', blks ++ acc, k')
  | .loop c? stp? body isDo rest =>
    match findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some (s', e', b', k') => some (s', e', b', [], k')
    | none => gotoInfo lbl env blks rest
  | .switchCont rest => gotoInfo lbl env blks rest
  | .callFrame re rb rt fnBody fs ctx rest =>
    match findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | some (s', e', b', k') => some (s', e', b', [], k')
    | none => none

theorem gotoInCont_eq (lbl : String) (m : Mem) (env : Env) (blks : List BlockId) (k : Cont) :
    gotoInCont lbl m env blks k =
      (gotoInfo lbl env blks k).map fun (s', e', b', acc, k') =>
        (s', e', b', m.freeStack acc, k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts ss rest ih =>
    simp only [gotoInCont, gotoInfo]
    cases hf : findInStmts lbl env blks rest ss with
    | none => exact ih m env blks
    | some r =>
      obtain ⟨s', e', b', k'⟩ := r
      simp [freeStack_nil]
  | blockEnd savedEnv savedBlks rest ih =>
    simp only [gotoInCont, gotoInfo, ih]
    cases gotoInfo lbl savedEnv savedBlks rest with
    | none => rfl
    | some r =>
      obtain ⟨s', e', b', acc, k'⟩ := r
      simp [freeStack_append]
  | loop c? stp? body isDo rest ih =>
    simp only [gotoInCont, gotoInfo]
    cases hf : findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | none => exact ih m env blks
    | some r =>
      obtain ⟨s', e', b', k'⟩ := r
      simp [freeStack_nil]
  | switchCont rest ih => exact ih m env blks
  | callFrame re rb rt fnBody fs ctx rest =>
    simp only [gotoInCont, gotoInfo]
    cases hf : findInStmt lbl env blks fnBody (.callFrame re rb rt fnBody fs ctx rest) with
    | none => rfl
    | some r =>
      obtain ⟨s', e', b', k'⟩ := r
      simp [freeStack_nil]

/-- Ownership of a list of stack-allocated blocks ready to be released by `Mem.freeStack`. -/
def StackOwned : List BlockId → PProp
  | [] => pemp
  | b :: bs => (pexists fun sz => Dealloc b sz .stack ∗ Uninit b 0 sz) ∗ StackOwned bs

@[simp] theorem StackOwned_nil : StackOwned [] = pemp := rfl

@[simp] theorem StackOwned_cons (b : BlockId) (bs : List BlockId) :
    StackOwned (b :: bs) = (pexists fun sz => Dealloc b sz .stack ∗ Uninit b 0 sz) ∗ StackOwned bs := rfl

theorem StackOwned_append (as bs : List BlockId) :
    StackOwned (as ++ bs) ⊣⊢ StackOwned as ∗ StackOwned bs := by
  induction as with
  | nil => exact (psep_emp_left _).symm
  | cons a rest ih =>
    calc StackOwned (a :: (rest ++ bs))
        ⊣⊢ (pexists fun sz => Dealloc a sz .stack ∗ Uninit a 0 sz) ∗ (StackOwned rest ∗ StackOwned bs) :=
            psep_congr (Equiv.refl _) ih
      _ ⊣⊢ ((pexists fun sz => Dealloc a sz .stack ∗ Uninit a 0 sz) ∗ StackOwned rest) ∗ StackOwned bs :=
            (psep_assoc _ _ _).symm

/-- Freeing a list of stack-allocated blocks consumes `StackOwned acc` and preserves `R` and `F`. -/
theorem PCMSt.freeStackList {m : Mem} {acc : List BlockId} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackOwned acc ∗ R) F) :
    PCMSt (m.freeStack acc) R F := by
  induction acc generalizing m with
  | nil =>
    rw [freeStack_nil]
    exact hs.conseq (psep_emp_left R).mp
  | cons b bs ih =>
    rw [freeStack_cons]
    have hs1 : PCMSt m (pexists fun sz => pexists fun bytes =>
        ⌜bytes.length = sz⌝ ∗ Dealloc b sz .stack ∗ PointsToRaw b 0 Frac.full bytes ∗
        (StackOwned bs ∗ R)) F := by
      refine hs.conseq ?_
      simp only [StackOwned_cons]
      refine (psep_assoc _ _ _).mp.trans ?_
      refine (psep_exists_left _ _).mp.trans (pexists_elim fun sz => ?_)
      refine pexists_intro sz ?_
      refine (psep_assoc _ _ _).mp.trans ?_
      refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bytes => ?_)
      refine pexists_intro bytes ?_
      refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
      exact (psep_left_comm _ _ _).mp
    obtain ⟨h, ⟨sz, bytes, hbody⟩, hH⟩ := hs1
    obtain ⟨_, hRest, _, rfl, ⟨hlen, rfl⟩, hCore⟩ := hbody
    rw [Heaplet.op_empty_left] at hH
    have hsFree : PCMSt (m.freeStack [b]) (StackOwned bs ∗ R) F :=
      PCMSt.freeStack ⟨hRest, hCore, hH⟩ hlen
    exact ih hsFree

section ControlFlow
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

/-! ### `goto` Statement Rules (`WP.goto_stmt`, `WP.goto_stmt_pcm`, `WPTermSep.goto_stmt`) -/

/-- Direct `goto` rule for step-indexed `WP` using `gotoInCont`. -/
theorem WP.goto_stmt {n : Nat} {lbl : String}
    {s' : CStmt} {env e' : Env} {blks b' : List BlockId} {m m' : Mem}
    {os : OSState} {k k' : Cont} {Φ : Val → Mem → OSState → Prop}
    (hgoto : gotoInCont lbl m env blks k = some (s', e', b', m', k'))
    (hk : WP prog cfg ext n (.running (.stmt s') e' b' m' os k') Φ) :
    WP prog cfg ext n (.running (.stmt (.gotoStmt lbl)) env blks m os k) Φ := by
  refine WP.of_det ?_ hk
  unfold stepDet
  simp [hgoto]

/-- Direct `goto` rule for demonic terminating `WPTermSep` using `gotoInCont`. -/
theorem WPTermSep.goto_stmt {lbl : String}
    {s' : CStmt} {env e' : Env} {blks b' : List BlockId} {m m' : Mem}
    {os : OSState} {k k' : Cont} {Φ : Val → Mem → OSState → Prop}
    (hgoto : gotoInCont lbl m env blks k = some (s', e', b', m', k'))
    (hk : WPTermSep prog cfg ext (.running (.stmt s') e' b' m' os k') Φ) :
    WPTermSep prog cfg ext (.running (.stmt (.gotoStmt lbl)) env blks m os k) Φ := by
  refine WPTermSep.of_det ?_ hk
  unfold stepDet
  simp [hgoto]

/-- PCM-level `goto` rule (`WP.goto_stmt_pcm`): unwinds all intervening block scopes via
`gotoInfo`, automatically releases unwound stack locals `StackOwned acc`, and hands all
surviving resources `P` (e.g. heap buffers to be freed at `cleanup:`) to the target label! -/
theorem WP.goto_stmt_pcm {n : Nat} {lbl : String}
    {s' : CStmt} {env e' : Env} {blks b' acc : List BlockId} {m : Mem}
    {os : OSState} {k k' : Cont} {P : PProp} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hinfo : gotoInfo lbl env blks k = some (s', e', b', acc, k'))
    (hs : PCMSt m (StackOwned acc ∗ P) F)
    (hk : ∀ m', PCMSt m' P F →
      WP prog cfg ext n (.running (.stmt s') e' b' m' os k') Φ) :
    WP prog cfg ext n (.running (.stmt (.gotoStmt lbl)) env blks m os k) Φ := by
  refine WP.goto_stmt (m' := m.freeStack acc) ?_ (hk (m.freeStack acc) hs.freeStackList)
  rw [gotoInCont_eq, hinfo]
  rfl

/-- Terminating PCM-level `goto` rule (`WPTermSep.goto_stmt_pcm`). -/
theorem WPTermSep.goto_stmt_pcm {lbl : String}
    {s' : CStmt} {env e' : Env} {blks b' acc : List BlockId} {m : Mem}
    {os : OSState} {k k' : Cont} {P : PProp} {F : Heaplet}
    {Φ : Val → Mem → OSState → Prop}
    (hinfo : gotoInfo lbl env blks k = some (s', e', b', acc, k'))
    (hs : PCMSt m (StackOwned acc ∗ P) F)
    (hk : ∀ m', PCMSt m' P F →
      WPTermSep prog cfg ext (.running (.stmt s') e' b' m' os k') Φ) :
    WPTermSep prog cfg ext (.running (.stmt (.gotoStmt lbl)) env blks m os k) Φ := by
  refine WPTermSep.goto_stmt (m' := m.freeStack acc) ?_ (hk (m.freeStack acc) hs.freeStackList)
  rw [gotoInCont_eq, hinfo]
  rfl

/-- Shared cleanup-label specification combinator: proves the target `cleanup:` handler ONCE
under `L a`, then makes it available to arbitrarily many `goto cleanup;` error sites! -/
theorem WP.with_label_spec {α : Type _} {n : Nat}
    (L : α → PProp) {s_lbl : CStmt} {e_lbl : Env} {b_lbl : List BlockId} {k_lbl : Cont}
    {s : RunState} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hcleanup : ∀ a m' os', PCMSt m' (L a) F →
      WP prog cfg ext n (.running (.stmt s_lbl) e_lbl b_lbl m' os' k_lbl) Φ)
    (hbody : (∀ a m' os', PCMSt m' (L a) F →
        WP prog cfg ext n (.running (.stmt s_lbl) e_lbl b_lbl m' os' k_lbl) Φ) →
      WP prog cfg ext n s Φ) :
    WP prog cfg ext n s Φ :=
  hbody hcleanup

/-! ### Auto-Framed Loop Rules (`WP.while_framed`, `WPTermSep.while_framed`) -/

/-- Uniform condition-branching rule for BOTH initial (`.whileCond c body`) and
subsequent (`.forCond c none body`) iterations of `while (c) body`. -/
theorem WP.while_cond_branch {n : Nat} {c : CExpr} {body : CStmt} {ctx : ExprCtx}
    {vc : Val} {vty : CTy} {b : Bool} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hctx : ctx = .whileCond c body ∨ ctx = .forCond c none body)
    (htruth : isTruthy vc = some b)
    (htrue : b = true →
      WP prog cfg ext n (.running (.stmt body) env blks m os (.loop (some c) none body false k)) Φ)
    (hfalse : b = false →
      WP prog cfg ext n (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval vc vty) []) ctx mods) env blks m os k) Φ := by
  rcases hctx with rfl | rfl
  · cases b with
    | true =>
      refine WP.of_det ?_ (htrue rfl)
      unfold stepDet; simp [htruth]
    | false =>
      refine WP.of_det ?_ (hfalse rfl)
      unfold stepDet; simp [htruth]
  · cases b with
    | true =>
      refine WP.of_det ?_ (htrue rfl)
      unfold stepDet; simp [htruth]
    | false =>
      refine WP.of_det ?_ (hfalse rfl)
      unfold stepDet; simp [htruth]

/-- **Auto-Framed `while` Loop Rule (`WP.while_framed`)**:
keeps an arbitrary untouched spatial frame `R : PProp` (including sibling fields of the
same struct block, read-only fractional shares, and untouched locals) completely outside
the loop invariant `I : α → PProp` and exit invariant `Q : β → PProp`!
The loop body is verified against `I` alone under a fresh frame `F'`, while the post-loop
continuation `hafter` automatically receives `Q b ∗ R` back untouched. -/
theorem WP.while_framed {α β : Type _} {N : Nat}
    (I : α → PProp) (Q : β → PProp)
    {c : CExpr} {body : CStmt} {env : Env} {blks : List BlockId}
    {m0 : Mem} {os0 : OSState} {k : Cont}
    {a0 : α} {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hinit : PCMSt m0 (I a0 ∗ R) F)
    (hstep : ∀ (F' : Heaplet) (ctx : ExprCtx) (a : α) (m : Mem) (os : OSState),
      (ctx = .whileCond c body ∨ ctx = .forCond c none body) →
      PCMSt m (I a) F' →
      ∃ s', stepDet prog cfg
        (.running (.expr (.eval .rval c []) ctx []) env blks m os k) = some (.next s'))
    (hiter : ∀ (F' : Heaplet) (j : Nat), j ≤ N →
      (∀ a m os, PCMSt m (I a) F' →
        WP prog cfg ext j
          (.running (.expr (.eval .rval c []) (.forCond c none body) []) env blks m os k) Φ) →
      (∀ b m os, PCMSt m (Q b) F' →
        WP prog cfg ext j (.running (.stmt .nop) env blks m os k) Φ) →
      ∀ ctx, (ctx = .whileCond c body ∨ ctx = .forCond c none body) →
      ∀ a m os, PCMSt m (I a) F' → ∀ s',
        stepDet prog cfg
          (.running (.expr (.eval .rval c []) ctx []) env blks m os k) = some (.next s') →
        WP prog cfg ext j s' Φ)
    (hafter : ∀ b m os, PCMSt m (Q b ∗ R) F →
      WP prog cfg ext N (.running (.stmt .nop) env blks m os k) Φ) :
    WP prog cfg ext N (.running (.stmt (.whileStmt c body)) env blks m0 os0 k) Φ := by
  refine WP.of_det rfl ?_
  obtain ⟨hR, hr, hcRF, hsI0⟩ := hinit.frame_in
  let F' := Heaplet.op hR F
  have hexit : ∀ (j : Nat), j ≤ N → ∀ b m os, PCMSt m (Q b) F' →
      WP prog cfg ext j (.running (.stmt .nop) env blks m os k) Φ :=
    fun j hj b m os hsQ => (hafter b m os (PCMSt.frame_out hr hcRF hsQ)).le hj
  have hgo : ∀ (j : Nat), j ≤ N →
      ∀ ctx, (ctx = .whileCond c body ∨ ctx = .forCond c none body) →
      ∀ a m os, PCMSt m (I a) F' →
      WP prog cfg ext j (.running (.expr (.eval .rval c []) ctx []) env blks m os k) Φ := by
    intro j
    induction j with
    | zero =>
      intro _ ctx _ _ _ _ _
      exact ⟨Bool.false_ne_true, fun _ _ _ heq => by cases heq⟩
    | succ j ih =>
      intro hle ctx hctx a m os hsI
      obtain ⟨s', hd⟩ := hstep F' ctx a m os hctx hsI
      refine ⟨Bool.false_ne_true, (fun _ _ _ heq => by cases heq), ?_⟩
      intro s'' hsem
      have heq : s'' = s' := step_det_unique hd hsem
      subst s''
      have hj : j ≤ N := Nat.le_of_succ_le hle
      exact hiter F' j hj (fun a' m' os' hs' => ih hj (.forCond c none body) (.inr rfl) a' m' os' hs')
        (hexit j hj) ctx hctx a m os hsI s' hd
  exact hgo N (Nat.le_refl N) (.whileCond c body) (.inl rfl) a0 m0 os0 hsI0

/-- **Auto-Framed Terminating `while` Loop Rule (`WPTermSep.while_framed`)**:
well-founded `Nat` induction on variant `meas : α → Nat` keeping an untouched spatial
frame `R : PProp` completely outside `I` and automatically restoring `Q b ∗ R` on exit. -/
theorem WPTermSep.while_framed {α β : Type _}
    (I : α → PProp) (Q : β → PProp) (meas : α → Nat)
    {c : CExpr} {body : CStmt} {env : Env} {blks : List BlockId}
    {m0 : Mem} {os0 : OSState} {k : Cont}
    {a0 : α} {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hinit : PCMSt m0 (I a0 ∗ R) F)
    (hiter : ∀ (F' : Heaplet) (a : α) (m : Mem) (os : OSState), PCMSt m (I a) F' →
      (∀ a' m' os', meas a' < meas a → PCMSt m' (I a') F' →
        WPTermSep prog cfg ext
          (.running (.expr (.eval .rval c []) (.forCond c none body) []) env blks m' os' k) Φ) →
      (∀ b m' os', PCMSt m' (Q b) F' →
        WPTermSep prog cfg ext (.running (.stmt .nop) env blks m' os' k) Φ) →
      WPTermSep prog cfg ext
        (.running (.expr (.eval .rval c []) (.forCond c none body) []) env blks m os k) Φ)
    (hafter : ∀ b m os, PCMSt m (Q b ∗ R) F →
      WPTermSep prog cfg ext (.running (.stmt .nop) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.stmt (.whileStmt c body)) env blks m0 os0 k) Φ := by
  refine WPTermSep.of_det rfl (WPTermSep.whileCond_of_forCond ?_)
  obtain ⟨hR, hr, hcRF, hsI0⟩ := hinit.frame_in
  let F' := Heaplet.op hR F
  have hexit : ∀ b m os, PCMSt m (Q b) F' →
      WPTermSep prog cfg ext (.running (.stmt .nop) env blks m os k) Φ :=
    fun b m os hsQ => hafter b m os (PCMSt.frame_out hr hcRF hsQ)
  have hwf : ∀ (n : Nat) (a : α) (m : Mem) (os : OSState),
      meas a = n → PCMSt m (I a) F' →
      WPTermSep prog cfg ext
        (.running (.expr (.eval .rval c []) (.forCond c none body) []) env blks m os k) Φ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a m os hmeas hsI
      subst hmeas
      exact hiter F' a m os hsI
        (fun a' m' os' hlt hs' => ih (meas a') hlt a' m' os' rfl hs')
        hexit
  exact hwf (meas a0) a0 m0 os0 rfl hsI0

/-! ### Auto-Framed Structured Branch-Join Rules (`WP.if_join`, `WP.if_branch_join`, `WPTermSep.if_join`) -/

/-- **Auto-Framed Structured Statement-Join Rule (`WP.stmt_join`)**:
verifies a statement `st` against `P` under an arbitrary frame `F'` up to join assertion
`Q a` at `.stmt .nop`, framing untouched resources `R` automatically and verifying the
continuation after `st` **once**. -/
theorem WP.stmt_join {α : Type _} {n : Nat}
    (Q : α → PProp) {st : CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {P R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (P ∗ R) F)
    (hstmt : ∀ (F' : Heaplet), PCMSt m P F' →
      (∀ a m' os', PCMSt m' (Q a) F' →
        WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) →
      WP prog cfg ext n (.running (.stmt st) env blks m os k) Φ)
    (hafter : ∀ a m' os', PCMSt m' (Q a ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) :
    WP prog cfg ext n (.running (.stmt st) env blks m os k) Φ := by
  obtain ⟨hR, hr, hcRF, hsP⟩ := hs.frame_in
  exact hstmt (Heaplet.op hR F) hsP (fun a m' os' hsQ => hafter a m' os' (PCMSt.frame_out hr hcRF hsQ))

/-- **Auto-Framed Structured Branch-Join Rule (`WP.if_join`)**:
joins both branches of `if (c) t else f?` at a single post-branch assertion `Q a`,
framing untouched resources `R` outside both branches and verifying the post-`if`
continuation **once** (eliminating exponential `2^k` path explosion). -/
theorem WP.if_join {α : Type _} {n : Nat}
    (Q : α → PProp) {c : CExpr} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {P R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (P ∗ R) F)
    (hbranch : ∀ (F' : Heaplet), PCMSt m P F' →
      (∀ a m' os', PCMSt m' (Q a) F' →
        WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) →
      WP prog cfg ext n (.running (.stmt (.ifStmt c t f?)) env blks m os k) Φ)
    (hafter : ∀ a m' os', PCMSt m' (Q a ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) :
    WP prog cfg ext n (.running (.stmt (.ifStmt c t f?)) env blks m os k) Φ :=
  WP.stmt_join Q hs hbranch hafter

/-- Condition-evaluated structured branch-join rule (`WP.if_branch_join`):
dispatches `then` vs `else` after `c` evaluates to `vc` (`isTruthy vc = some b`), sharing
the single join continuation `kJoin` and framing untouched `R` across both branches. -/
theorem WP.if_branch_join {α : Type _} {n : Nat}
    (Q : α → PProp)
    {vc : Val} {vty : CTy} {b : Bool} {t f : CStmt} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {P R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (htruth : isTruthy vc = some b)
    (hs : PCMSt m (P ∗ R) F)
    (hthen : b = true → ∀ (F' : Heaplet), PCMSt m P F' →
      (∀ a m' os', PCMSt m' (Q a) F' →
        WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) →
      WP prog cfg ext n (.running (.stmt t) env blks m os k) Φ)
    (helse : b = false → ∀ (F' : Heaplet), PCMSt m P F' →
      (∀ a m' os', PCMSt m' (Q a) F' →
        WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) →
      WP prog cfg ext n (.running (.stmt f) env blks m os k) Φ)
    (hafter : ∀ a m' os', PCMSt m' (Q a ∗ R) F →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval vc vty) []) (.branch t f) mods) env blks m os k) Φ := by
  obtain ⟨hR, hr, hcRF, hsP⟩ := hs.frame_in
  let kJoin : ∀ a m' os', PCMSt m' (Q a) (Heaplet.op hR F) →
      WP prog cfg ext n (.running (.stmt .nop) env blks m' os' k) Φ :=
    fun a m' os' hsQ => hafter a m' os' (PCMSt.frame_out hr hcRF hsQ)
  cases b with
  | true =>
    refine WP.of_det ?_ (hthen rfl (Heaplet.op hR F) hsP kJoin)
    unfold stepDet; simp [htruth]
  | false =>
    refine WP.of_det ?_ (helse rfl (Heaplet.op hR F) hsP kJoin)
    unfold stepDet; simp [htruth]

/-- Auto-framed structured branch-join rule for demonic terminating `WPTermSep`. -/
theorem WPTermSep.if_join {α : Type _}
    (Q : α → PProp) {c : CExpr} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {P R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hs : PCMSt m (P ∗ R) F)
    (hbranch : ∀ (F' : Heaplet), PCMSt m P F' →
      (∀ a m' os', PCMSt m' (Q a) F' →
        WPTermSep prog cfg ext (.running (.stmt .nop) env blks m' os' k) Φ) →
      WPTermSep prog cfg ext (.running (.stmt (.ifStmt c t f?)) env blks m os k) Φ)
    (hafter : ∀ a m' os', PCMSt m' (Q a ∗ R) F →
      WPTermSep prog cfg ext (.running (.stmt .nop) env blks m' os' k) Φ) :
    WPTermSep prog cfg ext (.running (.stmt (.ifStmt c t f?)) env blks m os k) Φ := by
  obtain ⟨hR, hr, hcRF, hsP⟩ := hs.frame_in
  exact hbranch (Heaplet.op hR F) hsP (fun a m' os' hsQ => hafter a m' os' (PCMSt.frame_out hr hcRF hsQ))

end ControlFlow

end SepLogic.PCM
