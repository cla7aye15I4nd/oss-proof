import C99.Proof.Threads
import Libpsl

/-! Returning the built-in handle takes no memory-dependent instructions. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec Libpsl.Psl

/-- The actual parameterless `psl_builtin` call remains safe across arbitrary
preemption and returns the address bound to the C global in the linked program. -/
theorem builtin_memory_independent {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {objTy : CTy}
    (found : p.fns "psl_builtin" = some pslTU_fn_psl_builtin)
    (bound : (p.fnStatics "psl_builtin" ++ p.globalEnv).lookup "builtin_psl" = some (b, objTy))
    (objectType : bindingFn? p.fnProtos objTy = none) (caller : Env) (os : OSState) :
    MemoryIndependentReturn p cfg ext (.ptr b 0)
      (.running (.expr (.ret (.rval (.fnPtr "psl_builtin")
        (.fnPtr pslTU_fn_psl_builtin.retTy [] false)) [.callFnF []]) .returnVal [])
        caller [] os (.stop pslTU_fn_psl_builtin.retTy)) := by
  apply MemoryIndependentReturn.call_no_parameters found rfl rfl
  repeat' refine MemoryIndependentReturn.det_running (fun m => rfl) ?_
  let env := p.fnStatics "psl_builtin" ++ p.globalEnv
  let k := Cont.blockEnd env [] (.callFrame caller [] pslTU_fn_psl_builtin.retTy
    pslTU_fn_psl_builtin.body [] .returnVal (.stop pslTU_fn_psl_builtin.retTy))
  refine MemoryIndependentReturn.det_running (e' := env) (bs' := []) (os' := os) (k' := k)
    (c' := .expr (.ret (.lval b 0 objTy) [.addrOfF]) .returnVal []) (fun m => ?_) ?_
  · change Option.map _ (stepExprPure p cfg env m [] (.eval .lval (.var "builtin_psl") [.addrOfF])) = _
    simp [stepExprPure, env, bound, k]
  refine MemoryIndependentReturn.det_running (e' := env) (bs' := []) (os' := os) (k' := k)
    (c' := .expr (.ret (.rval (.ptr b 0) (.ptr objTy)) []) .returnVal []) (fun m => ?_) ?_
  · change some (DetStep.next (.running (.expr (.ret (.rval (addressOf p.fnProtos b 0 objTy).1
      (addressOf p.fnProtos b 0 objTy).2) []) .returnVal []) env [] m os k)) = _
    simp [addressOf, objectType]
  repeat' refine MemoryIndependentReturn.det_running (fun m => rfl) ?_
  exact MemoryIndependentReturn.det_return (fun _ => rfl)

theorem builtin_scheduled {ι : Type} [DecidableEq ι] {i : ι}
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {b : BlockId} {objTy : CTy}
    (found : p.fns "psl_builtin" = some pslTU_fn_psl_builtin)
    (signature : p.fnProtos "psl_builtin" = some (pslTU_fn_psl_builtin.retTy, [], false))
    (bound : (p.fnStatics "psl_builtin" ++ p.globalEnv).lookup "builtin_psl" = some (b, objTy))
    (objectType : bindingFn? p.fnProtos objTy = none)
    {start finish : ThreadPool ι} {caller : Env} {os : OSState}
    (entry : callState p caller start.memory os "psl_builtin" [] =
      some ((start.threads i).resume start.memory))
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    finish.threads i ≠ .ub ∧
    (∀ ret os', finish.threads i = .returned ret os' → ret = .ptr b 0) ∧
    (∀ out, Step p cfg ext ((finish.threads i).resume finish.memory) out →
      threadMemory out finish.memory = finish.memory) := by
  have init := builtin_memory_independent (cfg := cfg) (ext := ext) found bound objectType caller os
  have hstart : MemoryIndependentReturn p cfg ext (.ptr b 0) (start.threads i) := by
    simp only [callState, signature] at entry
    cases h : start.threads i with
    | ub | returned => rw [h] at entry; cases entry
    | running =>
      rw [h] at entry
      cases entry
      exact init
  have after_ := hstart.scheduled run
  exact ⟨after_.no_ub, fun ret os' eq => (eq ▸ after_).result_eq, fun _ one => after_.step_memory one⟩

end Libpsl.Proof
