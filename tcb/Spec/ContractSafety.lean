import Core.Unit
import Core.Contract
import Semantics.Step

/-! # Unified Minimal-TCB Safety Statement (`Spec.ContractSafety`) -/

namespace Spec

open Core Semantics

/-- Safety of a single public contract `c` in program `prog` with initial call-stack headroom `stackBudget`. -/
def ContractCallSafe (prog : Program) (ext : ExtFn)
    (globals : GlobalAddrEnv) (c : FnContract) (stackBudget : Nat := 64) : Prop :=
  ∃ fn, prog.findFn? c.fnSym = some fn ∧
    ∀ (m : Mem) (os : OSState) (args : List Val),
      os.sigHandlers = [] ∧ os.sigActive = [] → -- fresh process image: no handler installed or running
      m.stackDepth + stackBudget ≤ m.maxStackDepth →
      Eval.StaticInitOk prog m →
      Eval.GlobalInitOk prog globals m →
      Eval.ErrnoInitOk globals m os →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy prog.tags ty v) →
      interpSpecProp m args none c.pre →
      ∃ s0, entryState prog fn globals m os args = some s0 ∧
        Safe prog ext s0 ∧
        ∀ rv m' os', Star (Step prog ext) s0 (.returned rv m' os') →
          interpSpecProp m' args (some rv) c.post

/-- Unified project-level safety goal: every public contract in `contracts` holds
without UB on all executions of `linkTUs tus` and satisfies its postcondition on every return. -/
def ContractSafety (tus : List TranslationUnit) (contracts : List FnContract)
    (ext : ExtFn) (stackBudget : Nat := 64) : Prop :=
  let prog := linkTUs tus
  ∀ (globals : GlobalAddrEnv),
    ∀ c ∈ contracts, ContractCallSafe prog ext globals c stackBudget

end Spec
