import Zlib

/-!
# Whole-Library Safety Specification (`Zlib.Safety`)

Collects all 86 Verus-style `c_fn` contracts in `Zlib.allContracts` and states
the top-level whole-library safety, bounded termination, frame preservation, and
leak-freedom theorem target `Goal.libz_safety` over `C99.Sem`.
-/

namespace Zlib.Spec

open C99 Machine C99.Sem

/-- Documented permissive C17 pointer-arithmetic / uninitialized-integer exceptions used by patched zlib. -/
def zlibPointerConfig : PointerConfig :=
  { allowAddZeroAny := true, allowNullDiffNull := true, allowUndefUIntRead := true }
def isStdLibcSym (sym : String) : Bool :=
  (stdLibcProtos.map Prod.fst).contains sym
/-- External call relation mapping `LSEEK` -> `lseek64`, standard libc/POSIX, and user callbacks. -/
def zlibExt (userExt : ExtHandler) : ExtHandler := fun sym args m os out =>
  if sym == "LSEEK" then Libc.ExtStep "lseek64" args m os out
  else if isStdLibcSym sym then Libc.ExtStep sym args m os out
  else userExt sym args m os out
/-- Initialize patched `libz` globals, string literals, statics, `errno`, and `LSEEK` alias. -/
def initLibz (globBase staticBase strBase : Nat → UInt64) (errnoBase : UInt64) :
    Option (Prog × Env × Mem × OSState) := do
  let (p, env, m, os) ← initProg Zlib.allFiles globBase staticBase strBase errnoBase
  let prog := { p with fnProtos := fun sym =>
    if sym == "LSEEK" then p.fnProtos "lseek64" else p.fnProtos sym }
  return (prog, env, m, os)
/-- Memory blocks protected against client tampering between library API calls. -/
def LibProtected (m0 : Mem) (owned : BlockSet) (os : OSState) (m : Mem) (b : BlockId) : Prop :=
  owned b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ (m0.blocks b).isSome ∨
  ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro
/-- Permitted client mutations between consecutive `libz` calls (buffer updates, budget changes, rebuffering). -/
def ClientFrame (tags : TypeEnv) (m0 : Mem) (v : ClientView) (owned : BlockSet)
    (m m' : Mem) (os os' : OSState) : Prop :=
  os'.errnoBlk = os.errnoBlk ∧
  os'.strerrorBlk = os.strerrorBlk ∧
  (∀ b, LibProtected m0 owned os m b → m'.blocks b = m.blocks b) ∧
  ∀ key k, (key, k) ∈ v.streams →
    (∀ f ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type"],
      readField? tags m' (.ptr key.1 key.2) "z_stream_s" f = readField? tags m (.ptr key.1 key.2) "z_stream_s" f) ∧
    (k = .inflateBack →
      let st := (readField? tags m (.ptr key.1 key.2) "z_stream_s" "state").getD .null
      let win := (readField? tags m st "inflate_state" "window").getD .null
      let wsz := (readNatField? tags m st "inflate_state" "wsize").getD 0
      Writable m' win wsz)
/-- Safety contract required of caller-supplied `inflateBack` `in_func` / `out_func` callbacks. -/
def SafeUserCallbacks (tags : TypeEnv) (m0 : Mem) (v : ClientView)
    (owned userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  (∀ sym args m os, os.readBudget.isSome → (args.length = 2 ∨ args.length = 3) →
    ∃ ret m' os', userExt sym args m os (.ok ret m' os')) ∧
  ∀ sym args m os out, userExt sym args m os out →
    out ≠ .ub ∧
    ∀ ret m' os', out = .ok ret m' os' →
      os'.errnoBlk = os.errnoBlk ∧
      os'.strerrorBlk = os.strerrorBlk ∧
      FramePreserved m m' (fun b =>
        ¬ LibProtected m0 owned os m b ∧ (∀ key k, (key, k) ∈ v.streams → key.1 ≠ b) ∧
        (∀ key, (key, .inflateBack) ∈ v.streams →
          PtrBlock ((readField? tags m ((readField? tags m (.ptr key.1 key.2) "z_stream_s" "state").getD .null)
            "inflate_state" "window").getD .null) ≠ some b) ∧
        (userWrite b ∨ (args.length = 2 ∧ userIn b) ∨ (∃ op noff, args = [op, .ptr b noff]))) ∧
      NoHeapLeak m m' owned ∧
      (∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.kind = .heap → blk.kind = .heap) ∧
      (∀ op nb noff, args = [op, .ptr nb noff] →
        ∃ avail : BitVec 32, ret = .int .u32 avail ∧
          (avail.toNat = 0 ∨ ∃ bs pb po, m'.readBytes nb noff 8 = some bs ∧
            Mem.decodePtr bs = some (.ptr pb po) ∧ Readable m' (.ptr pb po) avail.toNat ∧
            ¬ LibProtected m0 owned os m' pb ∧ (∀ key k, (key, k) ∈ v.streams → key.1 ≠ pb) ∧
            (∀ key, (key, .inflateBack) ∈ v.streams →
              PtrBlock ((readField? tags m' ((readField? tags m' (.ptr key.1 key.2) "z_stream_s" "state").getD .null)
                "inflate_state" "window").getD .null) ≠ some pb) ∧
            (∀ blk, m'.blocks pb = some blk → blk.kind ≠ .stack) ∧
            userIn pb) ∧
          (∀ k, os.readBudget = some k → ∃ k', os'.readBudget = some k' ∧ (avail.toNat > 0 → k' < k)) ∧
          (∀ blk, m.blocks nb = some blk → ∃ blk', m'.blocks nb = some blk' ∧ blk'.size = blk.size ∧
            blk'.align = blk.align ∧ blk'.perm = blk.perm ∧ blk'.kind = blk.kind ∧
            blk'.baseAddr = blk.baseAddr)) ∧
      (∀ op buf len, args = [op, buf, len] →
        (∃ r : BitVec 32, ret = .int .i32 r) ∧ os'.readBudget = os.readBudget) ∧
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ((∀ op noff, args ≠ [op, .ptr b noff]) → m'.blocks b = some blk) ∧
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack)
/-- Arity and fixed-parameter C ABI typing check for `callState` arguments. -/
def ArgsWellTyped (prog : Prog) (paramTys : List CTy) (variadic : Bool) (args : List Val) : Prop :=
  (if variadic then paramTys.length ≤ args.length else args.length = paramTys.length) ∧
  (∀ i (_ : i < paramTys.length),
    match args[i]? with | some v => ValHasCTy paramTys[i] v | none => False) ∧
  ∀ i (_ : i < paramTys.length),
    match paramTys[i].unqual, args[i]? with
    | .fnPtr _ _ _, some (.fnPtr sym) =>
        prog.fns sym = none ∧ sym ≠ "LSEEK" ∧ isStdLibcSym sym = false
    | _, _ => True
/-- Protect every non-target registered stream from the call's writable footprint. -/
def StreamCallGuard (tags : TypeEnv) (owned : BlockSet) (v : ClientView) (m : Mem) (c : FnContract ClientView) (args : List Val) : Prop :=
  ∀ key k, (key, k) ∈ v.streams → c.modSet tags owned v m args key.1 →
    (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual = .structTy "z_stream_s" | _ => False) ∧
    (args[0]? = some (.ptr key.1 key.2) ∨ ∃ target, args[0]? = some target ∧
      SeparatedSlices target (sizeofTy tags (.structTy "z_stream_s")) (.ptr key.1 key.2) (sizeofTy tags (.structTy "z_stream_s")) ∧
      c.fnName ∈ ["deflateInit_", "deflateInit2_", "deflateReset", "deflateResetKeep", "deflateSetDictionary",
        "deflateEnd", "deflateCopy", "deflate", "deflateParams", "inflateInit_", "inflateInit2_", "inflateReset",
        "inflateReset2", "inflateResetKeep", "inflateSetDictionary", "inflateSync", "inflateEnd", "inflateCopy",
        "inflate", "inflateBackInit_", "inflateBackEnd"] ∧
      (c.fnName ∈ ["deflate", "deflateParams", "inflate"] →
        readNatField? tags m target "z_stream_s" "avail_out" = some 0 ∨
        PtrBlock ((readField? tags m target "z_stream_s" "next_out").getD .null) ≠ some key.1) ∧
      (c.fnName = "inflate" →
        let st := (readField? tags m target "z_stream_s" "state").getD .null
        let hd := (readField? tags m st "inflate_state" "head").getD .null
        ∀ p ∈ [hd, (readField? tags m hd "gz_header_s" "extra").getD .null,
          (readField? tags m hd "gz_header_s" "name").getD .null,
          (readField? tags m hd "gz_header_s" "comment").getD .null], PtrBlock p ≠ some key.1))
/-- Safety, bounded termination, frame, and leak-freedom obligations for one call. -/
def ContractCallSafe (prog : Prog) (gEnv : Env) (ext : ExtHandler)
    (Inv : ClientView → BlockSet → Mem → OSState → Prop) (userWrite : BlockSet) (c : FnContract ClientView)
    (v : ClientView) (owned : BlockSet) (m : Mem) (os : OSState) (args : List Val) (s0 : RunState) : Prop :=
  c.pre prog.tags owned v m args → ArgsWellTyped prog c.paramTys c.variadic args →
  (∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
  StreamCallGuard prog.tags owned v m c args → callState prog gEnv m os c.fnName args = some s0 →
  Safe prog zlibPointerConfig ext s0 ∧
  (os.readBudget.isSome → TerminatesSafely prog zlibPointerConfig ext s0) ∧
  (∀ ret m' os', Star (Step prog zlibPointerConfig ext) s0 (.returned ret m' os') →
    ∃ owned' v',
      c.post prog.tags owned v m args ret m' v' ∧
      (∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
      Inv v' owned' m' os' ∧ OwnedFresh m owned owned' ∧ OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
        userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧ (v'.isEmpty → ∀ b, ¬ owned' b))
/-- Safety, bounded termination, frame, and leak-freedom obligations for one Verus contract `c`. -/
def ContractSafe (prog : Prog) (gEnv : Env) (ext : ExtHandler)
    (Inv : ClientView → BlockSet → Mem → OSState → Prop) (userWrite : BlockSet) (c : FnContract ClientView) : Prop :=
  ∀ v owned m os args s0, Inv v owned m os → ContractCallSafe prog gEnv ext Inv userWrite c v owned m os args s0
/-- `ContractSafe` under a per-call client obligation `cb v owned m args`. -/
def ContractSafeCb (cb : ClientView → BlockSet → Mem → List Val → Prop) (prog : Prog) (gEnv : Env) (ext : ExtHandler)
    (Inv : ClientView → BlockSet → Mem → OSState → Prop) (userWrite : BlockSet) (c : FnContract ClientView) : Prop :=
  ∀ v owned m os args s0, Inv v owned m os → cb v owned m args →
    ContractCallSafe prog gEnv ext Inv userWrite c v owned m os args s0
/-- Public queries whose executions also exclude conflicts between unsequenced operands. -/
def CheckedQuerySafety (prog : Prog) (gEnv : Env) : Prop :=
  (∀ ext m os s, callState prog gEnv m os "zlibVersion" [] = some s →
    BinarySequencing.Safe prog zlibPointerConfig ext s) ∧
  (∀ ext m os s (len : BitVec 64), callState prog gEnv m os "compressBound_z" [.int .u64 len] = some s →
    BinarySequencing.Safe prog zlibPointerConfig ext s)
/-- Safety across all 86 public contracts, with operand histories for the listed public queries. -/
def Goal.libz_safety : Prop :=
  ∀ globBase staticBase strBase errnoBase prog gEnv m0 os0,
    initLibz globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0) →
    CheckedQuerySafety prog gEnv ∧
    ∃ Inv : ClientView → BlockSet → Mem → OSState → Prop,
      Inv ClientView.empty (fun _ => False) m0 os0 ∧
      (∀ v owned m os, Inv v owned m os →
        os.errnoBlk = os0.errnoBlk ∧
        (∀ b, owned b → (m.blocks b).isSome = true) ∧
        (∀ b, os.strerrorBlk = some b →
          ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)) ∧
      (∀ v owned m m' os os', Inv v owned m os →
        ClientFrame prog.tags m0 v owned m m' os os' → Inv v owned m' os') ∧
      (∀ userExt userWrite userIn, ∀ c ∈ Zlib.allContracts,
        ContractSafeCb (fun v owned m args =>
            DisjointSets owned userWrite ∧ DisjointSets userIn userWrite ∧
            SafeUserCallbacks prog.tags m0 v owned userWrite userIn userExt ∧
            (∀ sp b, args[0]? = some sp →
              PtrBlock ((readField? prog.tags m sp "z_stream_s" "next_in").getD .null) = some b →
              ¬ userWrite b))
          prog gEnv (zlibExt userExt) Inv (fun b => userWrite b ∨ userIn b) c)

end Zlib.Spec
