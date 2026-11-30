import Example

/-!
# Safety Statement for the Example Project (`Example.Safety`)

For the program built from `Example.allFiles`, every contracted function, called from any memory
and OS state with well-typed arguments that satisfy its precondition:

- never reaches undefined behaviour (`Safe`),
- terminates (`TerminatesSafely`), and
- every returned state satisfies the postcondition and leaves every block outside the
  `modifies` set unchanged (`FramePreserved`).

Pointer arithmetic follows strict C17 (no permissive `PointerConfig` flag). The only external
functions are the libc/POSIX models of `Machine.Libc`.
-/

namespace Example.Spec

open C99 Machine C99.Sem C99.Spec

/-- Strict C17 pointer rules: no exception is enabled. -/
def strictPointerConfig : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- External calls: the libc/POSIX models only. -/
def libcExt : ExtHandler := Libc.ExtStep

/-- Arguments match the (non-variadic) parameter types one for one. -/
def ArgsWellTyped (paramTys : List CTy) (args : List Val) : Prop :=
  args.length = paramTys.length ∧ ∀ ty v, (ty, v) ∈ paramTys.zip args → ValHasCTy ty v

/-- Safety, termination, postcondition and frame for one contract. The example has no
library-owned blocks and no client view, so `owned` is empty and the view is `()`. -/
def ContractSafe (prog : Prog) (gEnv : Env) (c : FnContract Unit) : Prop :=
  ∀ m os args s0,
    c.pre prog.tags (fun _ => False) () m args →
    ArgsWellTyped c.paramTys args →
    callState prog gEnv m os c.fnName args = some s0 →
    Safe prog strictPointerConfig libcExt s0 ∧
    TerminatesSafely prog strictPointerConfig libcExt s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig libcExt) s0 (.returned ret m' os') →
      c.post prog.tags (fun _ => False) () m args ret m' () ∧
      FramePreserved m m' (c.modSet prog.tags (fun _ => False) () m args)

/-- Every contract of `Example.allContracts` holds for the program built from `Example.allFiles`. -/
def Goal.safety : Prop :=
  ∀ globBase staticBase strBase errnoBase prog gEnv m0 os0,
    initProg Example.allFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0) →
    ∀ c ∈ Example.allContracts, ContractSafe prog gEnv c

end Example.Spec
