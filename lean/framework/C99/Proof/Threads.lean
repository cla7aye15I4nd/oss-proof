import C99.Threads
import C99.Proof.WP

/-! The scheduled thread takes exactly one C step. For a single thread, the
scheduler and the ordinary semantics have exactly the same finite executions. -/

namespace C99.Sem

open Machine

@[simp] theorem suspend_resume (s : RunState) (m : Mem) :
    (ThreadControl.suspend s).resume (threadMemory s m) = s := by
  cases s <;> rfl

@[simp] theorem ThreadPool.resume_afterStep {ι : Type} [DecidableEq ι]
    (pool : ThreadPool ι) (i : ι) (out : RunState) :
    ((pool.afterStep i out).threads i).resume (pool.afterStep i out).memory = out := by
  simp [afterStep]

def ThreadPool.singleState (pool : ThreadPool Unit) : RunState :=
  (pool.threads ()).resume pool.memory

theorem ThreadPool.single_prefix {p cfg ext} {start finish : ThreadPool Unit}
    (steps : Star (ThreadPool.Step p cfg ext) start finish) :
    Star (Sem.Step p cfg ext) start.singleState finish.singleState := by
  induction steps with
  | refl => exact .refl _
  | tail past tick ih =>
    cases tick with
    | run i out one =>
      cases i
      simpa [singleState] using Star.tail ih one

theorem ThreadPool.lift_single_prefix {p cfg ext} (start : ThreadPool Unit) {s : RunState}
    (steps : Star (Sem.Step p cfg ext) start.singleState s) :
    ∃ finish, Star (ThreadPool.Step p cfg ext) start finish ∧ finish.singleState = s := by
  induction steps with
  | refl => exact ⟨start, .refl _, rfl⟩
  | tail past tick ih =>
    obtain ⟨pool, schedule, rfl⟩ := ih
    exact ⟨_, .tail schedule (.run pool () _ tick), pool.resume_afterStep () _⟩

/-- Applying any per-step invariant is sufficient even with arbitrarily many
preemptions. Each invocation must prove preservation for actual C transitions. -/
theorem ThreadPool.prefix_invariant {ι : Type} [DecidableEq ι] {p cfg ext}
    {I : ThreadPool ι → Prop} {start finish : ThreadPool ι} (initial : I start)
    (preserve : ∀ pool i out, I pool →
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out → I (pool.afterStep i out))
    (run : Star (ThreadPool.Step p cfg ext) start finish) : I finish := by
  induction run with
  | refl => exact initial
  | tail _ tick ih =>
    cases tick with
    | run i out one => exact preserve _ i out ih one

/-- A finite call whose next control state is independent of the memory supplied
when it resumes. Every permitted step preserves that memory. -/
inductive MemoryIndependentReturn (p : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (v : Val) : ThreadControl → Prop where
  | done (os) : MemoryIndependentReturn p cfg ext v (.returned v os)
  | tick {c e bs os k next}
      (enabled : ∀ m, Sem.Step p cfg ext (.running c e bs m os k) (next.resume m))
      (only : ∀ m out, Sem.Step p cfg ext (.running c e bs m os k) out → out = next.resume m)
      (rest : MemoryIndependentReturn p cfg ext v next) :
      MemoryIndependentReturn p cfg ext v (.running c e bs os k)

namespace MemoryIndependentReturn

private theorem unique_next {p cfg ext s t u}
    (h : stepDet p cfg s = some (.next t)) (one : Sem.Step p cfg ext s u) : u = t := by
  cases one with
  | det hd => rw [h] at hd; cases hd; rfl
  | det_ub hd | readUndefInt hd | strLit hd | localDecl hd | localDecl_ub hd
  | call_internal hd | call_internal_ub hd | call_ext hd | call_ext_ub hd => rw [h] at hd; cases hd

theorem det_running {p cfg ext v c e bs os k c' e' bs' os' k'}
    (h : ∀ m, stepDet p cfg (.running c e bs m os k) =
      some (.next (.running c' e' bs' m os' k')))
    (rest : MemoryIndependentReturn p cfg ext v (.running c' e' bs' os' k')) :
    MemoryIndependentReturn p cfg ext v (.running c e bs os k) :=
  .tick (next := .running c' e' bs' os' k') (fun m => .det (h m))
    (fun m _ one => unique_next (h m) one) rest

theorem det_return {p cfg ext v c e bs os k os'}
    (h : ∀ m, stepDet p cfg (.running c e bs m os k) = some (.next (.returned v m os'))) :
    MemoryIndependentReturn p cfg ext v (.running c e bs os k) :=
  .tick (next := .returned v os') (fun m => .det (h m))
    (fun m _ one => unique_next (h m) one) (.done os')

/-- An internal call with no arguments creates no parameter blocks. -/
theorem call_no_parameters {p cfg ext v} {sym : String} {fn : FnDef} {ty env os}
    (found : p.fns sym = some fn) (params : fn.params = []) (fixed : fn.variadic = false)
    (rest : MemoryIndependentReturn p cfg ext v
      (.running (.stmt fn.body) (p.fnStatics sym ++ p.globalEnv) [] os
        (.callFrame env [] fn.retTy fn.body [] .returnVal (.stop fn.retTy)))) :
    MemoryIndependentReturn p cfg ext v
      (.running (.expr (.ret (.rval (.fnPtr sym) ty) [.callFnF []]) .returnVal [])
        env [] os (.stop fn.retTy)) := by
  apply MemoryIndependentReturn.tick (next := .running (.stmt fn.body) _ [] os _) _ _ rest
  · intro m
    apply Sem.Step.call_internal (base := fun _ => 0) (coerced := []) rfl found
    · simp [params, fixed, coerceCallArgs]
    · simp [params]
  · intro m out one
    have hd : stepDet p cfg (.running
        (.expr (.ret (.rval (.fnPtr sym) ty) [.callFnF []]) .returnVal []) env [] m os (.stop fn.retTy)) =
        some (.callFn sym ty [] [] .returnVal env [] m os (.stop fn.retTy)) := rfl
    cases one with
    | call_internal hdet hf hc hp =>
      rw [hd] at hdet; cases hdet
      rw [found] at hf; cases hf
      simp [params] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rfl
    | call_internal_ub hdet hf hbad =>
      rw [hd] at hdet; cases hdet; rw [found] at hf; cases hf
      exact False.elim (hbad [] (fun _ => 0) (p.fnStatics sym ++ p.globalEnv) [] m
        (by simp [params, fixed, coerceCallArgs]) (by simp [params]))
    | call_ext hdet hnone | call_ext_ub hdet hnone =>
      rw [hd] at hdet; cases hdet; rw [found] at hnone; cases hnone
    | det hdet | det_ub hdet | readUndefInt hdet | strLit hdet | localDecl hdet | localDecl_ub hdet =>
      rw [hd] at hdet; cases hdet

/-- Other threads may change any memory between instructions. For a call with a
memory-independent path, scheduling its next instruction preserves the current
memory and its returned value is fixed. -/
theorem scheduled {ι : Type} [DecidableEq ι] {p cfg ext v} {i : ι} {start finish : ThreadPool ι}
    (entry : MemoryIndependentReturn p cfg ext v (start.threads i))
    (steps : Star (ThreadPool.Step p cfg ext) start finish) :
    MemoryIndependentReturn p cfg ext v (finish.threads i) := by
  refine ThreadPool.prefix_invariant (I := fun pool => MemoryIndependentReturn p cfg ext v (pool.threads i))
    entry ?_ steps
  intro pool j out valid one
  by_cases sel : i = j
  · subst j
    simp only [ThreadPool.afterStep, ite_true]
    generalize heq : pool.threads i = t at valid one
    cases valid with
    | done => exact False.elim (C99.Proof.step_not_returned one)
    | @tick _ _ _ _ _ next _ only rest =>
      rw [only _ _ one]
      cases next <;> exact rest
  · simpa [ThreadPool.afterStep, sel] using valid

theorem no_ub {p cfg ext v t} (h : MemoryIndependentReturn p cfg ext v t) : t ≠ .ub := by
  cases h <;> intro eq <;> cases eq

theorem result_eq {p cfg ext v ret os} (h : MemoryIndependentReturn p cfg ext v (.returned ret os)) :
    ret = v := by cases h; rfl

theorem step_memory {p cfg ext v t m out} (h : MemoryIndependentReturn p cfg ext v t)
    (one : Sem.Step p cfg ext (t.resume m) out) : threadMemory out m = m := by
  cases h with
  | done => exact False.elim (C99.Proof.step_not_returned one)
  | @tick _ _ _ _ _ next _ only _ =>
    rw [only _ _ one]
    cases next <;> rfl

end MemoryIndependentReturn

end C99.Sem
