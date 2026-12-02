import Krb5

namespace Krb5.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Read-only globals keep their exact contents; writable static buffers stay live writable
globals of the same size. -/
def LibGlobals (errno : BlockId) (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → b ≠ errno → blk.kind = .global →
    (blk.perm = .ro → m.blocks b = some blk) ∧
    (blk.perm = .rw → ∃ blk', m.blocks b = some blk' ∧
      blk'.kind = .global ∧ blk'.perm = .rw ∧ blk'.size = blk.size)

/-- Writable internal static buffers allocated during program initialization. -/
def StaticBufs (errno : BlockId) (m0 : Mem) : BlockSet :=
  fun b => b ≠ errno ∧ ∃ blk, m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .rw

/-- Every public function in `src/util/et/et_name.c` is safe, terminates, satisfies its exact
base-64 formatting contract, preserves library globals, and leaves all memory outside its
modified buffer unchanged. -/
def Goal.safety : Prop :=
  (∃ gb sb str eb, (initProg Krb5.contractedFiles gb sb str eb).isSome) ∧
  ∀ gb sb str eb prog env m0 os0,
    initProg Krb5.contractedFiles gb sb str eb = some (prog, env, m0, os0) →
    LibGlobals os0.errnoBlk m0 m0 ∧
    ∀ c ∈ Krb5.allContracts, ∀ m os args, LibGlobals os0.errnoBlk m0 m →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
      c.pre prog.tags (fun _ => False) () m args →
      ∃ s, callState prog env m os c.fnName args = some s ∧
        Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
        ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
          ValHasCTy c.retTy rv ∧
          c.post prog.tags (fun _ => False) () m args rv m' () ∧
          FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b ∨
            (c.fnName = "error_table_name" ∧ StaticBufs os0.errnoBlk m0 b)) ∧
          LibGlobals os0.errnoBlk m0 m'

end Krb5.Spec
