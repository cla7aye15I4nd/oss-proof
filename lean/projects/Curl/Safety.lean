import Curl

namespace Curl.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every public function in `lib/curlx/nonblock.c` is safe, terminates, satisfies its contract,
preserves the `errno` cell and OS state, and leaves all caller memory outside `modifies ∪ {errno}`
unchanged. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Curl.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Curl.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    ErrnoWritable m0 os0 ∧
    ∀ c ∈ Curl.allContracts, ∀ m os args,
      ErrnoWritable m os →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (fun _ => False) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          ValHasCTy c.retTy rv ∧
          c.post prog.tags (fun _ => False) () m args rv m' () ∧
          ErrnoWritable m' os' ∧
          OSStepPreserved m os os' ∧
          FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b ∨
            b = os.errnoBlk)

end Curl.Spec
