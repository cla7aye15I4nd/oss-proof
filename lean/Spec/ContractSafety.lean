import Core.Unit
import Core.Contract
import Semantics.Step

/-! # Unified Minimal-TCB Safety Statement (`Spec.ContractSafety`) -/

namespace Spec

open Core Semantics

/-- Safety of a single public contract `c` in program `prog`.
Assumes at least 64 frames of initial call-stack headroom (standard POSIX process entry). -/
def ContractCallSafe (prog : Program) (pol : SemPolicy) (ext : ExtHandler)
    (globals : GlobalAddrEnv) (c : FnContract) : Prop :=
  ∃ fn, prog.findFn? c.fnSym = some fn ∧
    ∀ (m : Mem) (os : OSState) (args : List Val),
      m.stackDepth + 64 ≤ m.maxStackDepth →
      Eval.StaticInitOk prog m →
      Eval.GlobalInitOk prog globals m →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      interpSpecProp m args none c.pre →
      ∃ s0, entryState prog fn globals m os args = some s0 ∧
        Safe prog pol ext s0 ∧
        ∀ rv m' os', Star (Step prog pol ext) s0 (.returned rv m' os') →
          interpSpecProp m' args (some rv) c.post

/-- Unified project-level safety goal: every public contract in `contracts` holds
without UB on all executions of `linkTUs tus` and satisfies its postcondition on every return. -/
def ContractSafety (tus : List TranslationUnit) (contracts : List FnContract)
    (pol : SemPolicy) (ext : ExtHandler) : Prop :=
  let prog := linkTUs tus
  ∀ (globals : GlobalAddrEnv),
    ∀ c ∈ contracts, ContractCallSafe prog pol ext globals c

end Spec
