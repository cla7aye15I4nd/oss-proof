import Nghttp3
import C99.LP64

namespace Nghttp3.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Clients can change their own memory between calls. The initialized version object and
its string belong to the library and retain their contents. -/
def GlobalsKept (errno : BlockId) (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global → m.blocks b = some blk

/-- Every typed call satisfying its public contract starts, preserves the library globals
and the client frame, and terminates safely. A successful version query returns the
address of the initialized static object. -/
def Goal.forSemantics (safe terminates : Prog → RunState → Prop)
    (reaches : Prog → RunState → RunState → Prop) : Prop :=
  (∃ gb sb str eb, (initProg Nghttp3.allFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0) →
    ∀ c ∈ Nghttp3.allContracts, ∀ m, GlobalsKept os0.errnoBlk m0 m → ∀ os args,
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (fun _ => False) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        safe prog s ∧ terminates prog s ∧
        ∀ rv m' os', reaches prog s (.returned rv m' os') →
          (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
            (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
            rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
          c.post prog.tags (fun _ => False) () m args rv m' () ∧
          FramePreserved m m' (c.modSet prog.tags (fun _ => False) () m args) ∧
          GlobalsKept os0.errnoBlk m0 m'

/-- Memory safety under the LP64 expression-local pointer provenance rules. -/
def Goal.safety : Prop := Goal.forSemantics (fun p => LP64.Safe p strict Libc.ExtStep)
  (fun p => LP64.TerminatesSafely p strict Libc.ExtStep) (fun p => LP64.Reaches p strict Libc.ExtStep)

end Nghttp3.Spec
