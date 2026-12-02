import Rtmpdump
import Rtmpdump.Contract
import Rtmpdump.External.Strings

/-! Safety statement for `librtmp`: linked `log.c`, `hashswf.c` (`RTMP_HashSWF`), and `parseurl.c`
(`RTMP_ParsePlaypath`) under `parseurlExt`, plus modular `RTMP_ParseURL` under `parseurlModExt`. -/
namespace Rtmpdump.Spec

open C99 Machine C99.Sem C99.Spec Rtmpdump.External.Strings

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

def LinkedSafety : Prop :=
  (∃ gb sb str eb, (initProg Rtmpdump.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Rtmpdump.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    LogGlobals prog.tags env os0.errnoBlk m0 m0 ∧
    ∀ c ∈ Rtmpdump.linkedContracts, ∀ m os args, LogGlobals prog.tags env os0.errnoBlk m0 m →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
        ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
          ValHasCTy c.retTy rv ∧
          c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
          LogEffect prog.tags env m m' c.fnName args rv ∧
          FramePreserved m m' (fun b => LogModified env c.fnName b ∨
            c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
          LogGlobals prog.tags env os0.errnoBlk m0 m'

def ParseURLSafety : Prop :=
  (∃ gb sb str eb, (initProg [Rtmpdump.Parseurl.parseurlTU] gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg [Rtmpdump.Parseurl.parseurlTU] gb sb str eb = some (prog, env, m0, os0) →
    let c := Rtmpdump.Parseurl.RTMP_ParseURL_contract
    ∀ m os args,
      (∃ eblk, m.blocks os.errnoBlk = some eblk ∧ eblk.perm = .rw ∧ eblk.kind = .global ∧ 4 ≤ eblk.size) →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (fun b => b = os.errnoBlk) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict parseurlModExt s ∧ TerminatesSafely prog strict parseurlModExt s ∧
        ∀ rv m' os', Star (Step prog strict parseurlModExt) s (.returned rv m' os') →
          ValHasCTy c.retTy rv ∧
          c.post prog.tags (fun b => b = os.errnoBlk) () m args rv m' () ∧
          FramePreserved m m' (c.modSet prog.tags (fun b => b = os.errnoBlk) () m args) ∧
          ∃ eblk', m'.blocks os.errnoBlk = some eblk' ∧ eblk'.perm = .rw ∧
            eblk'.kind = .global ∧ 4 ≤ eblk'.size

def Goal.safety : Prop := LinkedSafety ∧ ParseURLSafety

end Rtmpdump.Spec
