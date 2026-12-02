import Rtmpdump
import Rtmpdump.Contract

/-! Safety and functional correctness statement for `librtmp/log.c`
state-management APIs (`RTMP_LogSetOutput`, `RTMP_LogSetLevel`,
`RTMP_LogSetCallback`, `RTMP_LogGetLevel`). -/
namespace Rtmpdump.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every state-management API in `librtmp/log.c` is memory safe, terminates,
satisfies its exact global-state effect (`LogEffect`), preserves all library globals
(`LogGlobals`), and leaves every block outside its designated global unchanged. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Rtmpdump.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Rtmpdump.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    LogGlobals prog.tags env os0.errnoBlk m0 m0 ∧
    ∀ c ∈ Rtmpdump.allContracts, ∀ m os args, LogGlobals prog.tags env os0.errnoBlk m0 m →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (fun _ => False) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          ValHasCTy c.retTy rv ∧
          c.post prog.tags (fun _ => False) () m args rv m' () ∧
          LogEffect prog.tags env m m' c.fnName args rv ∧
          FramePreserved m m' (LogModified env c.fnName) ∧
          LogGlobals prog.tags env os0.errnoBlk m0 m'

end Rtmpdump.Spec
