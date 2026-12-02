import Libssh2

namespace Libssh2.Spec
open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

def LibGlobals (errno : BlockId) (m0 : Mem) : BlockSet :=
  fun b => ∃ blk, m0.blocks b = some blk ∧ b ≠ errno ∧ blk.kind = .global

def GlobalsKept (errno : BlockId) (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global → m.blocks b = some blk

/-- Every contracted public function in `Libssh2.contractedFiles` is safe, terminates,
satisfies its contract, respects its frame, and preserves the initialized library globals. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Libssh2.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Libssh2.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    ∀ c ∈ Libssh2.allContracts, ∀ m os args, GlobalsKept os0.errnoBlk m0 m →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          ValHasCTy c.retTy rv ∧
          c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
          FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
          GlobalsKept os0.errnoBlk m0 m'

end Libssh2.Spec
