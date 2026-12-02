import Nghttp3

namespace Nghttp3.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Library-owned static globals initialized at startup (excluding `errno`). -/
def LibGlobals (errno : BlockId) (m0 : Mem) : BlockSet :=
  fun b => ∃ blk, m0.blocks b = some blk ∧ b ≠ errno ∧ blk.kind = .global

/-- Clients can change their own memory between calls. The initialized library globals
belong to the library and retain their contents. -/
def GlobalsKept (errno : BlockId) (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global → m.blocks b = some blk

/-- Every typed call satisfying its public contract starts, preserves the library globals
and the client frame, and terminates safely. A successful version query returns the
address of the initialized static object. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Nghttp3.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    ∀ c ∈ Nghttp3.allContracts, ∀ m, GlobalsKept os0.errnoBlk m0 m → ∀ os args,
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
            (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
            rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
          c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
          FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
          GlobalsKept os0.errnoBlk m0 m'

end Nghttp3.Spec
