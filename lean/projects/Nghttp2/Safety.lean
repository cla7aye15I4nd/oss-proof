import Nghttp2

namespace Nghttp2.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Clients can change their own memory between calls. The initialized version object and
its strings belong to the library and retain their contents. -/
def GlobalsKept (errno : BlockId) (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global → m.blocks b = some blk

/-- The initialized version query accepts every C int. Its contract and empty frame hold for
any client memory retaining the globals. Calling the function also preserves those globals. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Nghttp2.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    ∀ c ∈ Nghttp2.allContracts, ∀ m, GlobalsKept os0.errnoBlk m0 m → ∀ os (n : BitVec IntKind.i32.bits),
      ∃ s, callState prog env m os c.fnName [.int .i32 n] = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          (rv = .null ∨ ∃ b ty, (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" =
            some (b, ty) ∧ rv = .ptr b 0) ∧
          c.post prog.tags (fun _ => False) () m [.int .i32 n] rv m' () ∧
          FramePreserved m m' (c.modSet prog.tags (fun _ => False) () m [.int .i32 n]) ∧
          GlobalsKept os0.errnoBlk m0 m'

end Nghttp2.Spec
