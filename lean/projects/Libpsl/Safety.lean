import Libpsl

/-!
# Safety Statement for libpsl (`Libpsl.Safety`)

For the program built from `Libpsl.lookupFiles`, every contracted function, called from any memory
that still holds the library's read-only data as initialisation placed it (`RoGlobalsKept`), any
OS state, and well-typed arguments that satisfy its precondition:

- never reaches undefined behaviour (`Safe`),
- terminates (`TerminatesSafely`), and
- every returned state satisfies the postcondition and leaves every block outside the
  `modifies` set unchanged (`FramePreserved`).

Pointer arithmetic follows strict C17 (no permissive `PointerConfig` flag). The only external
functions are the libc/POSIX models of `Machine.Libc`.
-/

namespace Libpsl.Spec

open C99 Machine C99.Sem C99.Spec

/-- Strict C17 pointer rules: no exception is enabled. -/
def strictPointerConfig : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- External calls: the libc/POSIX models only. -/
def libcExt : ExtHandler := Libc.ExtStep

/-- Arguments match the (non-variadic) parameter types one for one. -/
def ArgsWellTyped (paramTys : List CTy) (args : List Val) : Prop :=
  args.length = paramTys.length ∧ ∀ ty v, (ty, v) ∈ paramTys.zip args → ValHasCTy ty v

/-- Every read-only global block of the initial memory `m0` (the table `multibyte_length_table`)
is present with the same contents in the call memory `m`. -/
def RoGlobalsKept (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m.blocks b = some blk

/-- Result of a public call, including its return condition and frame. -/
def CallResult (prog : Prog) (m : Mem) (c : FnContract Unit) (args : List Val) (s0 : RunState) : Prop :=
  Safe prog strictPointerConfig libcExt s0 ∧ TerminatesSafely prog strictPointerConfig libcExt s0 ∧
  ∀ ret m' os', Star (Step prog strictPointerConfig libcExt) s0 (.returned ret m' os') →
    c.post prog.tags (fun _ => False) () m args ret m' () ∧
    FramePreserved m m' (c.modSet prog.tags (fun _ => False) () m args)

/-- Caller obligations at an entry point of the initialized library. -/
def CallSafeAt (prog : Prog) (gEnv : Env) (m : Mem) (c : FnContract Unit) : Prop :=
  ∀ os args s0, c.pre prog.tags (fun _ => False) () m args → ArgsWellTyped c.paramTys args →
    callState prog gEnv m os c.fnName args = some s0 → CallResult prog m c args s0

/-- A stand-alone invocation can start in any memory retaining the initialized read-only globals. -/
def ContractSafe (prog : Prog) (gEnv : Env) (m0 : Mem) (c : FnContract Unit) : Prop :=
  ∀ m, RoGlobalsKept m0 m → CallSafeAt prog gEnv m c

/-- One permitted lookup API invocation that returns. The relation contains no global-data premise. -/
def LookupReturn (prog : Prog) (gEnv : Env) (m m' : Mem) : Prop :=
  ∃ c ∈ Libpsl.allContracts, ∃ os args s0 rv os',
    c.pre prog.tags (fun _ => False) () m args ∧ ArgsWellTyped c.paramTys args ∧
    callState prog gEnv m os c.fnName args = some s0 ∧
    Star (Step prog strictPointerConfig libcExt) s0 (.returned rv m' os')

/-- Memory actions between invocations. The allocation, byte write, heap release and stack
release are the corresponding operations of the C machine. -/
inductive LookupAction (prog : Prog) (gEnv : Env) : Mem → Mem → Prop where
  | call {m m'} : LookupReturn prog gEnv m m' → LookupAction prog gEnv m m'
  | alloc (m : Mem) (sz al : Nat) (perm : Perm) (kind : AllocKind) (base : UInt64)
      (init : Nat → MemByte) (hs : sz < ptrDiffLimit) (ha : 0 < al) (hb : base.toNat % al = 0) :
      LookupAction prog gEnv m (m.alloc sz al perm kind base init hs ha hb).2
  | write {m m' b off bytes} : Mem.writeBytes m b off bytes = some m' → LookupAction prog gEnv m m'
  | free {m m' b} : Mem.free m b = some m' → LookupAction prog gEnv m m'
  | leave (m : Mem) (stack : List BlockId) : LookupAction prog gEnv m (m.freeStack stack)

/-- Both lookup entry points satisfy their contracts. Initialization binds the table name used
by the reader to one read-only global block. After any finite sequence of calls and caller memory
operations, that same block remains at that identifier and the next call satisfies its contract. -/
def Goal.lookup_safety : Prop :=
  ∀ globBase staticBase strBase errnoBase prog gEnv m0 os0,
    initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0) →
    (∀ c ∈ Libpsl.allContracts, ContractSafe prog gEnv m0 c) ∧
    ∃ b blk, (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (b, Libpsl.Lookup.lookupTU_global_multibyte_length_table.ty) ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      ∀ m, Star (LookupAction prog gEnv) m0 m →
        m.blocks b = some blk ∧ ∀ c ∈ Libpsl.allContracts, CallSafeAt prog gEnv m c

/-- The original public name of the lookup-unit statement. -/
abbrev Goal.safety := Goal.lookup_safety

end Libpsl.Spec
