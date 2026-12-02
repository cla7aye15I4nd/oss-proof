import Ngtcp2

namespace Ngtcp2.Spec
open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

def LibGlobals (errno : BlockId) (m0 : Mem) : BlockSet :=
  fun b => ∃ blk, m0.blocks b = some blk ∧ b ≠ errno ∧ blk.kind = .global

def GlobalsKept (errno : BlockId) (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global → m.blocks b = some blk

/-- Every typed call satisfying its public contract starts, preserves the library globals
and the client frame, and terminates safely. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Ngtcp2.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    ∀ c ∈ Ngtcp2.allContracts, ∀ m, GlobalsKept os0.errnoBlk m0 m → ∀ os args,
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          (c.fnName = "ngtcp2_version" → rv = .null ∨ ∃ b ty,
            (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
            rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
          c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
          FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
          GlobalsKept os0.errnoBlk m0 m'

end Ngtcp2.Spec
