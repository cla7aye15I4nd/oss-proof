import C99.Semantics

/-! Interleaving of C small steps over one memory. The call stack, environment and
OS state (errno slot, strerror slot and optional read budget) belong to the invoking
thread. The allocation counter and all blocks, including stack blocks, are shared. -/

namespace C99.Sem

open Machine

inductive ThreadControl where
  | running (ctrl : Control) (env : Env) (stackBlks : List BlockId) (os : OSState) (k : Cont)
  | returned (v : Val) (os : OSState)
  | ub

def ThreadControl.resume : ThreadControl → Mem → RunState
  | .running ctrl env bs os k, m => .running ctrl env bs m os k
  | .returned v os, m => .returned v m os
  | .ub, _ => .ub

def ThreadControl.suspend : RunState → ThreadControl
  | .running c e bs _ os k => .running c e bs os k
  | .returned v _ os => .returned v os
  | .ub => .ub

def threadMemory (s : RunState) (old : Mem) : Mem :=
  match s with
  | .running _ _ _ m _ _ | .returned _ m _ => m
  | .ub => old

structure ThreadPool (ι : Type) where
  memory : Mem
  threads : ι → ThreadControl

def ThreadPool.afterStep {ι : Type} [DecidableEq ι] (pool : ThreadPool ι) (i : ι)
    (out : RunState) : ThreadPool ι :=
  ⟨threadMemory out pool.memory, fun j => if j = i then .suspend out else pool.threads j⟩

inductive ThreadPool.Step {ι : Type} [DecidableEq ι] (p : Prog) (cfg : PointerConfig)
    (ext : ExtHandler) : ThreadPool ι → ThreadPool ι → Prop where
  | run (pool : ThreadPool ι) (i : ι) (out : RunState)
      (step : Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out) :
      ThreadPool.Step p cfg ext pool (pool.afterStep i out)

end C99.Sem
