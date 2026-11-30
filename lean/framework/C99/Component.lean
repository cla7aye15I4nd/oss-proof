import C99
import C99.DSL.Contract
import C99.Ownership

/-!
# Compositional Component Interface (`Spec.Component`)

Defines the abstract `Component` record for any verified C99 library (such as
`zlib`, `libcurl`, `openssl`, `nghttp2`, etc.) so multiple libraries compose
with disjoint ownership and cross-library frame stability.
-/

namespace Spec

open C99 C99.Sem

/-- A verified library component with its abstract client handle view, heap
ownership invariant, and public Verus-style function contracts. -/
structure Component where
  name : String
  View : Type
  emptyView : View
  isEmptyView : View → Prop
  Protected : Mem → BlockSet → OSState → Mem → BlockId → Prop
  ClientFrame : TypeEnv → Mem → View → BlockSet → Mem → Mem → OSState → OSState → Prop
  Inv : Mem → View → BlockSet → Mem → OSState → Prop
  contracts : List (FnContract View)

/-- Soundness obligation of a component `C` relative to a program `prog`, global
env `gEnv`, pointer config `cfg`, and external call handler `ext`. -/
def ComponentCallSafe (prog : Prog) (gEnv : Env) (cfg : PointerConfig) (ext : ExtHandler)
    (m0 : Mem) (C : Component) (userWrite : BlockSet) (c : FnContract C.View) : Prop :=
  ∀ v owned m os args s0,
    C.Inv m0 v owned m os →
    c.pre prog.tags owned v m args →
    (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    (match prog.fnProtos c.fnName with
     | some (retTy, paramTys, variadic) =>
       let fnTy := CTy.fnPtr retTy paramTys variadic
       (match args.reverse with
        | [] => some (.running (.expr (.ret (.rval (.fnPtr c.fnName) fnTy) [.callFnF []]) .returnVal []) gEnv [] m os (.stop retTy))
        | last :: revInit =>
          let done := revInit.reverse.map (·, .void)
          some (.running (.expr (.ret (.rval last .void) [.callArgF c.fnName fnTy done []]) .returnVal []) gEnv [] m os (.stop retTy))) = some s0
     | none => False) →
    Safe prog cfg ext s0 ∧
    (os.readBudget.isSome → TerminatesSafely prog cfg ext s0) ∧
    (∀ ret m' os', Star (Step prog cfg ext) s0 (.returned ret m' os') →
      ∃ owned' v',
        c.post prog.tags owned v m args ret m' v' ∧
        C.Inv m0 v' owned' m' os' ∧
        FramePreserved m m' (fun b =>
          owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        NoHeapLeak m m' owned' ∧
        (C.isEmptyView v' → ∀ b, ¬ owned' b))

/-- A verified `Component` satisfies init, frame stability, and all contracts. -/
def ComponentVerified (prog : Prog) (gEnv : Env) (cfg : PointerConfig) (ext : ExtHandler)
    (m0 : Mem) (os0 : OSState) (C : Component) (userWrite : BlockSet) : Prop :=
  C.Inv m0 C.emptyView EmptySet m0 os0 ∧
  (∀ v owned m m' os os', C.Inv m0 v owned m os →
    C.ClientFrame prog.tags m0 v owned m m' os os' → C.Inv m0 v owned m' os') ∧
  (∀ c ∈ C.contracts, ComponentCallSafe prog gEnv cfg ext m0 C userWrite c)

end Spec
