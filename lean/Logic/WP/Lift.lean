import Logic.Heap.Ghost

/-!
# From `Semantics.stepStmt` to Iris's weakest precondition (`Logic.WP.Lift`)

`wp_lift_run` is the only place that unfolds Iris's `WP` for a running thread: it turns one
`Semantics.stepStmt`, under an arbitrary oracle and in an arbitrary state that satisfies the state
interpretation, into one step of the weakest precondition. Every rule of the logic is derived
from it (or from `wp_step_congr`, which transports a weakest precondition between two threads
whose next step is the same).

This is the lemma that changes when threads are added: a forking step then returns the new
thread, and the lemma asks for its weakest precondition as well.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-- Without installed or running signal handlers, `step` is `stepStmt`. -/
theorem step_noSig {o : Oracle} {s : Stmt} {fr : Frame} {rest : List Frame}
    {g : GlobalAddrEnv} {m : Mem} {os : OSState} (h : NoSig os) :
    step prog ext o (.running s (fr :: rest) g m os) = stepStmt prog ext o s fr rest g m os := by
  have h1 : (o.sig.bind (deliverSignal prog o · s fr rest g m os)) = none := by
    cases hs : o.sig with
    | none => rfl
    | some n => simp [deliverSignal_noSig h]
  simp [step, h1, sigCtxOk_noSig h]

/-- **The lifting lemma.** One `stepStmt` under an arbitrary oracle `o`, in an arbitrary state
`σ` that satisfies the state interpretation. -/
theorem wp_lift_run (s : Stmt) (fr : Frame) (rest : List Frame) (Φ : CVal → IProp GF) :
    iprop(▷ (∀ (σ : CState) (o : Oracle), stInterp σ ==∗
        ∃ (e' : CExpr prog ext) (σ' : CState),
          ⌜ofRun σ (stepStmt prog ext o s fr rest σ.g σ.m σ.os) = (e', σ')⌝ ∗
          stInterp σ' ∗ WP e' {{ Φ }}))
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_step (by rfl)
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  icases stInterp_noSig σ $$ Hσ with ⟨%hns, Hσ⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isplitr
  · ipureintro; exact run_reducible _ _ _
  iintro !> %e₂ %σ₂ %efs %ob %obs' %hobs %hstep Hcred
  obtain ⟨rfl, rfl, s', fs', o, he, hof⟩ := primStep_iff.mp hstep
  cases he
  rw [step_noSig hns] at hof
  imod Hcl
  imod H $$ %σ %o Hσ with ⟨%e', %σ', %heq, Hσ', Hwp⟩
  imodintro
  cases (hof.symm.trans heq)
  rw [stateInterp_eq]
  iframe
  iapply BigSepL.bigSepL_nil; itrivial

/-- A step that neither inspects nor changes the state. -/
theorem wp_pure_step {s : Stmt} {fr : Frame} {rest : List Frame} {s' : Stmt} {fs' : List Frame}
    {Φ : CVal → IProp GF}
    (h : ∀ o g m os, stepStmt prog ext o s fr rest g m os = .running s' fs' g m os) :
    iprop(▷ WP (CExpr.run s' fs' : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s (fr :: rest) : CExpr prog ext) {{ Φ }} := by
  iintro H
  iapply wp_lift_run
  iintro !> %σ %o Hσ !>
  iexists (CExpr.run s' fs'), σ
  rw [h]
  iframe
  ipureintro; rfl

/-- Two threads whose next `stepStmt` coincides in every state have the same weakest
precondition. No step is taken, so no `▷` is removed. -/
theorem wp_step_congr {s1 s2 : Stmt} {fr1 fr2 : Frame} {rest1 rest2 : List Frame}
    {Φ : CVal → IProp GF}
    (h : ∀ o g m os, stepStmt prog ext o s1 fr1 rest1 g m os = stepStmt prog ext o s2 fr2 rest2 g m os) :
    iprop(WP (CExpr.run s2 (fr2 :: rest2) : CExpr prog ext) {{ Φ }})
    ⊢ WP (CExpr.run s1 (fr1 :: rest1) : CExpr prog ext) {{ Φ }} := by
  iintro H
  rw [wp_unfold.to_eq, wp_unfold.to_eq]
  unfold wp.pre
  have e1 : toVal (CExpr.run s1 (fr1 :: rest1) : CExpr prog ext) = none := rfl
  have e2 : toVal (CExpr.run s2 (fr2 :: rest2) : CExpr prog ext) = none := rfl
  simp only [e1, e2]
  iintro %σ %ns %obs %nt Hσ
  rw [stateInterp_eq]
  icases stInterp_noSig σ $$ Hσ with ⟨%hns, Hσ⟩
  imod H $$ %σ %ns %obs %nt Hσ with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact run_reducible _ _ _
  iintro %e₂ %σ₂ %efs %ob %obs' %hobs %hstep
  have hstep' : PrimStep.primStep ((CExpr.run s2 (fr2 :: rest2) : CExpr prog ext), σ) ob (e₂, σ₂, efs) := by
    obtain ⟨rfl, rfl, s', fs', o, he, hof⟩ := primStep_iff.mp hstep
    cases he
    rw [step_noSig hns, h, ← step_noSig (prog := prog) (ext := ext) hns] at hof
    exact primStep_iff.mpr ⟨rfl, rfl, _, _, o, rfl, hof⟩
  iapply H $$ %e₂ %σ₂ %efs %ob %obs' %hobs %hstep'

end

end Logic
