import C99.Contract
import C99.Spec

namespace C99.Spec
open Machine C99.Sem

/-- A contract for a stateless operation. The caller retains initialized read-only globals and owns
the rest of its memory. A constructor may transfer a fresh block through its return value. -/
def StatelessCall (cfg : PointerConfig) (ext : ExtHandler) (allowFreshResult : Bool)
    (prog : Prog) (env : Env) (m0 : Mem) (c : FnContract Unit) : Prop :=
  ∀ m os args, (∀ b blk, m0.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m.blocks b = some blk) →
    args.length = c.paramTys.length →
    (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
    c.pre prog.tags (fun _ => False) () m args →
    ∃ s, callState prog env m os c.fnName args = some s ∧ Safe prog cfg ext s ∧
      TerminatesSafely prog cfg ext s ∧
      ∀ rv m' os', Star (Step prog cfg ext) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧ c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b ∨
          (allowFreshResult = true ∧ m.blocks b = none ∧ rv = .ptr b 0))

/-- At least one initialization succeeds, and each contract holds after any successful
initialization. The caller chooses which contracts are in scope. -/
def StatelessSafety (files : List TU) (contracts : List (FnContract Unit))
    (cfg : PointerConfig) (ext : ExtHandler) (allowFreshResult : Bool := false) : Prop :=
  (∃ gb sb str eb, (initProg files gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0, initProg files gb sb str eb = some (prog, env, m0, os0) →
    ∀ c ∈ contracts, StatelessCall cfg ext allowFreshResult prog env m0 c

end C99.Spec
