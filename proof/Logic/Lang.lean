import Iris
import Semantics.Step

/-!
# `Semantics.step` as an Iris language (`Logic.Lang`)

The trusted semantics is not changed or copied: this file only reads it as an instance of Iris's
`Language` class, so that Iris's weakest precondition and adequacy theorem apply to it.

* An **expression** is a thread: `run stmt frames` (a statement with its frame stack), a finished
  thread `ret v` / `exit c`, or the stuck expression `ub`.
* The **state** is what threads share: the global address map, the memory and the OS state.
* A **primitive step** is `∃ o, Semantics.step prog ext o s = s'`. A step whose result is
  `RunState.ub` is kept, as a step to the stuck expression `ub`. Dropping it would be unsound:
  "not stuck" would then only say that some oracle avoids undefined behaviour.
* No thread is forked yet: the fork list of every step is `[]`. Threads change `cPrimStep` and the
  lifting lemma `Logic.wp_lift_run`, not the adequacy proof, which already covers a thread pool.
-/

namespace Logic

open Iris Iris.ProgramLogic Core Semantics

/-- Values of the Iris language: the two ways a thread finishes. -/
inductive CVal where
  | ret (v : Val)
  | exit (code : Int)

/-- A thread. `prog` and `ext` are phantom parameters that select the `Language` instance. -/
inductive CExpr (prog : Program) (ext : ExtFn) where
  | run (s : Stmt) (frames : List Frame)
  | ret (v : Val)
  | exit (code : Int)
  | ub

/-- The state shared by all threads (indexed by `prog` so the state interpretation tracks
`StaticInitOk prog m`). -/
structure CState (prog : Program) where
  g : GlobalAddrEnv
  m : Mem
  os : OSState

variable {prog : Program} {ext : ExtFn}

/-- The `RunState` a thread and a shared state stand for. -/
def toRun : CExpr prog ext → CState prog → RunState
  | .run s fs, σ => .running s fs σ.g σ.m σ.os
  | .ret v, σ => .returned v σ.m σ.os
  | .exit c, σ => .exited c σ.m σ.os
  | .ub, _ => .ub

/-- The thread and shared state of a `RunState`; a finished run keeps the globals of `σ`. -/
def ofRun (σ : CState prog) : RunState → CExpr prog ext × CState prog
  | .running s fs g m os => (.run s fs, ⟨g, m, os⟩)
  | .returned v m os => (.ret v, ⟨σ.g, m, os⟩)
  | .exited c m os => (.exit c, ⟨σ.g, m, os⟩)
  | .ub => (.ub, σ)

theorem toRun_ofRun (σ : CState prog) (s : RunState) :
    toRun (ofRun (prog := prog) (ext := ext) σ s).1 (ofRun (prog := prog) (ext := ext) σ s).2 = s := by
  cases s <;> rfl

/-- One primitive step: a running thread takes one `Semantics.step` under some oracle. -/
def cPrimStep (prog : Program) (ext : ExtFn) :
    CExpr prog ext × CState prog → List Unit → CExpr prog ext × CState prog × List (CExpr prog ext) → Prop :=
  fun c obs c' => obs = [] ∧ c'.2.2 = [] ∧ ∃ s fs o, c.1 = .run s fs ∧
    ofRun c.2 (step prog ext o (.running s fs c.2.g c.2.m c.2.os)) = (c'.1, c'.2.1)

/-- The finished threads are the values. -/
def cToVal : CExpr prog ext → Option CVal
  | .ret v => some (.ret v)
  | .exit c => some (.exit c)
  | _ => none

/-- A value as a thread. -/
def cOfVal : CVal → CExpr prog ext
  | .ret v => .ret v
  | .exit c => .exit c

instance cLang : Language (CExpr prog ext) (CState prog) Unit CVal where
  primStep := cPrimStep prog ext
  toVal := cToVal
  ofVal := cOfVal
  coe_of_toVal_eq_some {e v} h := by
    cases e <;> simp [cToVal] at h <;> subst h <;> rfl
  toVal_coe v := by cases v <;> rfl
  val_stuck {e σ obs e' σ' eₜ} h := by
    obtain ⟨_, _, s, fs, o, he, _⟩ := h
    cases he; rfl

theorem primStep_iff {e : CExpr prog ext} {σ : CState prog} {obs e' σ' efs} :
    PrimStep.primStep (e, σ) obs (e', σ', efs) ↔
      obs = [] ∧ efs = [] ∧ ∃ s fs o, e = .run s fs ∧
        ofRun σ (step prog ext o (.running s fs σ.g σ.m σ.os)) = (e', σ') := Iff.rfl

/-- A running thread can always step (`step` is total); only `ub` is stuck. -/
theorem run_reducible (s : Stmt) (fs : List Frame) (σ : CState prog) :
    PrimStep.Reducible ((CExpr.run s fs : CExpr prog ext), σ) :=
  ⟨[], _, _, [], rfl, rfl, s, fs, {}, rfl, rfl⟩

theorem ub_not_notStuck (σ : CState prog) :
    ¬ PrimStep.NotStuck ((CExpr.ub : CExpr prog ext), σ) := by
  rintro (h | ⟨_, _, _, _, _, _, s, fs, o, he, _⟩)
  · cases h
  · cases he

end Logic
