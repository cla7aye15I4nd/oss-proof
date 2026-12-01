import Libpsl.External.Runtime

/-! Sequential lookup and public-API safety goals; composition is in `Libpsl.Safety`. See
`docs/SAFETY.md`, “libpsl formal safety goals” and “libpsl external contracts”. -/

namespace Libpsl.Spec

open C99 Machine C99.Sem C99.Spec

/-- Strict C17 pointer rules: no exception is enabled. -/
def strictPointerConfig : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- External handler for the existing lookup-unit statement. -/
def libcExt : ExtHandler := Libc.ExtStep

/-- Arguments match the (non-variadic) parameter types one for one. -/
def ArgsWellTyped (paramTys : List CTy) (args : List Val) : Prop :=
  args.length = paramTys.length ∧ ∀ ty v, (ty, v) ∈ paramTys.zip args → ValHasCTy ty v

/-- Internal writable scalar globals are not in the client's block authority. -/
def PrivateStaticScalarBlock (prog : Prog) (b : BlockId) : Prop :=
  ∃ d ty, (.static_, d) ∈ prog.globals ∧ d.ty.isIntLike = true ∧ d.ty.isReadOnly = false ∧
    prog.globalEnv.lookup d.name = some (b, ty)

def ClientVisibleBlock (prog : Prog) (b : BlockId) : Prop := ¬ PrivateStaticScalarBlock prog b

def ClientVisibleByte (prog : Prog) : MemByte → Prop
  | .ptrFrag b _ _ => ClientVisibleBlock prog b
  | _ => True

def ClientVisibleArgs (prog : Prog) (args : List Val) : Prop :=
  ∀ v, v ∈ args → ∀ b, PtrBlock v = some b → ClientVisibleBlock prog b

def ClientVisibleOS (prog : Prog) (os : OSState) : Prop :=
  ClientVisibleBlock prog os.errnoBlk ∧ ∀ b, os.strerrorBlk = some b → ClientVisibleBlock prog b

/-- Every read-only global block of the initial memory `m0` (the table `multibyte_length_table`)
is present with the same contents in the call memory `m`. -/
def RoGlobalsKept (m0 m : Mem) : Prop :=
  ∀ b blk, m0.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m.blocks b = some blk

def PrivateStaticScalarsKept (prog : Prog) (m0 m : Mem) : Prop :=
  ∀ b blk, PrivateStaticScalarBlock prog b → m0.blocks b = some blk → m.blocks b = some blk

def ApiGlobalsKept (prog : Prog) (m0 m : Mem) : Prop :=
  RoGlobalsKept m0 m ∧ PrivateStaticScalarsKept prog m0 m

def CallResult (prog : Prog) (m : Mem) (c : FnContract Unit) (args : List Val) (s0 : RunState) : Prop :=
  Safe prog strictPointerConfig libcExt s0 ∧ TerminatesSafely prog strictPointerConfig libcExt s0 ∧
  ∀ ret m' os', Star (Step prog strictPointerConfig libcExt) s0 (.returned ret m' os') →
    c.post prog.tags (fun _ => False) () m args ret m' () ∧
    FramePreserved m m' (c.modSet prog.tags (fun _ => False) () m args)

def CallSafeAt (prog : Prog) (gEnv : Env) (m : Mem) (c : FnContract Unit) : Prop :=
  ∀ os args s0, c.pre prog.tags (fun _ => False) () m args → ArgsWellTyped c.paramTys args →
    callState prog gEnv m os c.fnName args = some s0 → CallResult prog m c args s0

def ContractSafe (prog : Prog) (gEnv : Env) (m0 : Mem) (c : FnContract Unit) : Prop :=
  ∀ m, RoGlobalsKept m0 m → CallSafeAt prog gEnv m c

def LookupReturn (prog : Prog) (gEnv : Env) (m m' : Mem) : Prop :=
  ∃ c ∈ Libpsl.lookupContracts, ∃ os args s0 rv os',
    c.pre prog.tags (fun _ => False) () m args ∧ ArgsWellTyped c.paramTys args ∧
    callState prog gEnv m os c.fnName args = some s0 ∧
    Star (Step prog strictPointerConfig libcExt) s0 (.returned rv m' os')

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
    (∀ c ∈ Libpsl.lookupContracts, ContractSafe prog gEnv m0 c) ∧
    ∃ b blk, (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
        some (b, Libpsl.Lookup.lookupTU_global_multibyte_length_table.ty) ∧
      m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
      ∀ m, Star (LookupAction prog gEnv) m0 m →
        m.blocks b = some blk ∧ ∀ c ∈ Libpsl.lookupContracts, CallSafeAt prog gEnv m c

def ApiCallSafeAt (prog : Prog) (gEnv : Env) (ext : ExtHandler) (view : Libpsl.Contract.ApiView)
    (m : Mem) (c : FnContract Libpsl.Contract.ApiView) : Prop :=
  ∀ os args s0, os.errnoBlk = view.errnoBlock →
    c.pre prog.tags (fun _ => False) view m args → ArgsWellTyped c.paramTys args →
    callState prog gEnv m os c.fnName args = some s0 →
    Safe prog strictPointerConfig ext s0 ∧
    ∀ ret m' os', Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os') →
      os'.errnoBlk = view.errnoBlock ∧
      c.post prog.tags (fun _ => False) view m args ret m' view ∧
      FramePreserved m m' (c.modSet prog.tags (fun _ => False) view m args)

/-- Calls and caller memory operations form a sequential history. A later call must satisfy its
source contract in the memory left by earlier calls, which rules out use of a released handle. -/
inductive ApiAction (prog : Prog) (gEnv : Env) (ext : ExtHandler)
    (view : Libpsl.Contract.ApiView) : Mem → Mem → Prop where
  | call {m m'} {c : FnContract Libpsl.Contract.ApiView} {os os' args s0 ret} (hc : c ∈ Libpsl.apiContracts)
      (hp : c.pre prog.tags (fun _ => False) view m args) (ht : ArgsWellTyped c.paramTys args)
      (hcall : callState prog gEnv m os c.fnName args = some s0)
      (herrno : os.errnoBlk = view.errnoBlock)
      (hclientOS : ClientVisibleOS prog os) (hclientArgs : ClientVisibleArgs prog args)
      (hr : Star (Step prog strictPointerConfig ext) s0 (.returned ret m' os')) :
      ApiAction prog gEnv ext view m m'
  | alloc (m : Mem) (sz al : Nat) (perm : Perm) (kind : AllocKind) (base : UInt64)
      (init : Nat → MemByte) (hinit : ∀ i, ClientVisibleByte prog (init i))
      (hs : sz < ptrDiffLimit) (ha : 0 < al) (hb : base.toNat % al = 0) :
      ApiAction prog gEnv ext view m (m.alloc sz al perm kind base init hs ha hb).2
  | write {m m' b off bytes} (hvisible : ClientVisibleBlock prog b)
      (hbytes : ∀ byte, byte ∈ bytes → ClientVisibleByte prog byte)
      : Mem.writeBytes m b off bytes = some m' → ApiAction prog gEnv ext view m m'
  | free {m m' b} (hvisible : ClientVisibleBlock prog b) :
      Mem.free m b = some m' → ApiAction prog gEnv ext view m m'
  | leave (m : Mem) (stack : List BlockId)
      (hvisible : ∀ b, b ∈ stack → ClientVisibleBlock prog b) :
      ApiAction prog gEnv ext view m (m.freeStack stack)

/-- The view pins the built-in handle to the initialized symbol, the stream token interpretation
to the external stdio model, and errno to the initialized OS cell. -/
def ApiViewBound (prog : Prog) (m0 : Mem) (os0 : OSState) (isOpen : Libpsl.External.Stdio.OpenStream)
    (view : Libpsl.Contract.ApiView) : Prop :=
  ∃ b ty blk, (prog.fnStatics "psl_builtin" ++ prog.globalEnv).lookup "builtin_psl" = some (b, ty) ∧
    m0.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    (∃ eblk, m0.blocks view.errnoBlock = some eblk ∧ eblk.kind = .global ∧ eblk.perm = .rw) ∧
    (∀ x, view.builtin x ↔ x = b) ∧ view.openStreams = isOpen ∧ view.errnoBlock = os0.errnoBlk

/-- Sequential memory safety for the 22 exported `src/psl.c` APIs. It says nothing about
concurrent callers or data races. Termination is separate because stdio contracts permit streams
with no finite input bound. -/
def Goal.api_safety : Prop :=
  ∀ globBase staticBase strBase : Nat → UInt64, ∀ errnoBase : UInt64,
    ∀ prog gEnv m0 os0 ext isOpen view,
      initProg Libpsl.allFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0) →
      Libpsl.External.RuntimeContracts prog strictPointerConfig ext isOpen →
      ApiViewBound prog m0 os0 isOpen view →
      (∀ c ∈ Libpsl.apiContracts, ApiCallSafeAt prog gEnv ext view m0 c) ∧
      ∀ m, Star (ApiAction prog gEnv ext view) m0 m →
        ApiGlobalsKept prog m0 m ∧ ∀ c ∈ Libpsl.apiContracts, ApiCallSafeAt prog gEnv ext view m c

/-- Sequential memory safety for the `src/psl.c` APIs in the fully linked `allFiles` program,
together with the existing lookup-unit result over `lookupFiles`. The lookup component keeps its
own initialization instance. This statement makes no concurrent execution claim. -/
def Goal.sequential_safety : Prop := Goal.lookup_safety ∧ Goal.api_safety

/-- The original public name of the lookup-unit statement. -/
abbrev Goal.safety := Goal.lookup_safety

end Libpsl.Spec
