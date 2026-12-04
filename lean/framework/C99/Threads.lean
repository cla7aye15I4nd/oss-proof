import C99.Semantics

/-! Interleaving of C small steps over one memory. The call stack, environment and
OS state (errno slot, strerror slot and optional read budget) belong to the invoking
thread. The allocation counter and all blocks, including stack blocks, are shared. -/

namespace C99.Sem

open Machine

inductive ThreadControl where
  | running (ctrl : Control) (env : Env) (stackBlks : List BlockId) (os : OSState) (k : Cont)
  | returned (v : Val) (os : OSState)
  | ub

def ThreadControl.resume : ThreadControl → Mem → RunState
  | .running ctrl env bs os k, m => .running ctrl env bs m os k
  | .returned v os, m => .returned v m os
  | .ub, _ => .ub

def ThreadControl.suspend : RunState → ThreadControl
  | .running c e bs _ os k => .running c e bs os k
  | .returned v _ os => .returned v os
  | .ub => .ub

def threadMemory (s : RunState) (old : Mem) : Mem :=
  match s with
  | .running _ _ _ m _ _ | .returned _ m _ => m
  | .ub => old

structure ThreadPool (ι : Type) where
  memory : Mem
  threads : ι → ThreadControl

def ThreadPool.afterStep {ι : Type} [DecidableEq ι] (pool : ThreadPool ι) (i : ι)
    (out : RunState) : ThreadPool ι :=
  ⟨threadMemory out pool.memory, fun j => if j = i then .suspend out else pool.threads j⟩

inductive ThreadPool.Step {ι : Type} [DecidableEq ι] (p : Prog) (cfg : PointerConfig)
    (ext : ExtHandler) : ThreadPool ι → ThreadPool ι → Prop where
  | run (pool : ThreadPool ι) (i : ι) (out : RunState)
      (step : Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out) :
      ThreadPool.Step p cfg ext pool (pool.afterStep i out)

/-! ## C11 Byte-Granular Access Footprints & Data-Race Freedom (DRF) -/

/-- Byte-granular memory access footprint of one C small step (reads, explicit writes, frees). -/
structure AccessFootprint where
  reads  : BlockId → Nat → Prop
  writes : BlockId → Nat → Prop
  frees  : BlockId → Prop

namespace AccessFootprint

def empty : AccessFootprint := ⟨fun _ _ => False, fun _ _ => False, fun _ => False⟩
def all : AccessFootprint := ⟨fun _ _ => True, fun _ _ => True, fun _ => True⟩
def readRange (b : BlockId) (off n : Nat) : AccessFootprint :=
  ⟨fun x i => x = b ∧ off ≤ i ∧ i < off + n, fun _ _ => False, fun _ => False⟩
def writeRange (b : BlockId) (off n : Nat) : AccessFootprint :=
  ⟨fun _ _ => False, fun x i => x = b ∧ off ≤ i ∧ i < off + n, fun _ => False⟩
def freeBlock (b : BlockId) : AccessFootprint :=
  ⟨fun _ _ => False, fun _ _ => False, fun x => x = b⟩
def union (f1 f2 : AccessFootprint) : AccessFootprint :=
  ⟨fun b i => f1.reads b i ∨ f2.reads b i, fun b i => f1.writes b i ∨ f2.writes b i, fun b => f1.frees b ∨ f2.frees b⟩
def unionList : List AccessFootprint → AccessFootprint
  | [] => empty
  | f :: fs => union f (unionList fs)
def touchesBlock (f : AccessFootprint) (b : BlockId) : Prop :=
  (∃ off, f.reads b off) ∨ (∃ off, f.writes b off) ∨ f.frees b

/-- ISO C11 §5.1.2.4 data race: one writes a byte the other reads/writes, or one frees a block the other touches. -/
def racesWith (f1 f2 : AccessFootprint) : Prop :=
  (∃ b off, (f1.writes b off ∧ (f2.reads b off ∨ f2.writes b off)) ∨
            (f2.writes b off ∧ (f1.reads b off ∨ f1.writes b off))) ∨
  (∃ b, (f1.frees b ∧ f2.touchesBlock b) ∨ (f2.frees b ∧ f1.touchesBlock b))

end AccessFootprint

def readAt (b : BlockId) (off : Int64) (n : Nat) : AccessFootprint :=
  if 0 ≤ off.toInt then .readRange b off.toInt.toNat n else .empty
def writeAt (b : BlockId) (off : Int64) (n : Nat) : AccessFootprint :=
  if 0 ≤ off.toInt then .writeRange b off.toInt.toNat n else .empty
def rwAt (b : BlockId) (off : Int64) (n : Nat) : AccessFootprint :=
  (readAt b off n).union (writeAt b off n)
def freeList (bs : List BlockId) : AccessFootprint := .unionList (bs.map .freeBlock)
def readPlaceFp (tags : TypeEnv) (b : BlockId) (off : Int64) (ty : CTy) : AccessFootprint :=
  if ty.isArray then .empty else readAt b off (sizeofTy tags ty)
def readCStr (m : Mem) (b : BlockId) (off : Int64) : AccessFootprint :=
  match m.strlenAt b off with | some len => readAt b off (len + 1) | none => .empty
def readCStrN (m : Mem) (b : BlockId) (off : Int64) (n : Nat) : AccessFootprint :=
  match m.strlenAt b off with | some len => readAt b off (min (len + 1) n) | none => readAt b off n

def returnFreeBlks (blks : List BlockId) : Cont → Option (List BlockId)
  | .stmts _ rest | .loop _ _ _ _ rest | .switchCont rest => returnFreeBlks blks rest
  | .blockEnd _ sb rest => (returnFreeBlks sb rest).map (blks ++ ·)
  | .callFrame _ _ _ _ _ _ _ => some blks
  | .stop _ => none

def loopFreeBlks (stopSwitch : Bool) (blks : List BlockId) : Cont → Option (List BlockId)
  | .stmts _ rest => loopFreeBlks stopSwitch blks rest
  | .blockEnd _ sb rest => (loopFreeBlks stopSwitch sb rest).map (blks ++ ·)
  | .loop _ _ _ _ _ => some []
  | .switchCont rest => if stopSwitch then some [] else loopFreeBlks stopSwitch blks rest
  | _ => none

def gotoFreeBlks (lbl : String) (env : Env) (blks : List BlockId) : Cont → Option (List BlockId)
  | .stop _ => none
  | .stmts ss rest => if (findInStmts lbl env blks rest ss).isSome then some [] else gotoFreeBlks lbl env blks rest
  | .blockEnd se sb rest => (gotoFreeBlks lbl se sb rest).map (blks ++ ·)
  | .loop c? stp? b d rest =>
    if (findInStmt lbl env blks b (.loop c? stp? b d rest)).isSome then some [] else gotoFreeBlks lbl env blks rest
  | .switchCont rest => gotoFreeBlks lbl env blks rest
  | .callFrame re rb rt fb fs ctx rest =>
    if (findInStmt lbl env blks fb (.callFrame re rb rt fb fs ctx rest)).isSome then some [] else none

/-- Access footprint of a modeled external libc/POSIX call; unknown calls return `AccessFootprint.all`. -/
def extFootprint (m : Mem) (os : OSState) (sym : String) (args : List Val) : AccessFootprint :=
  let errnoWr := AccessFootprint.writeRange os.errnoBlk 0 4
  match sym, args with
  | "malloc", [.int .u64 _] | "calloc", [.int .u64 _, .int .u64 _]
  | "free", [.null] | "realloc", [.null, _] => .empty
  | "free", [.ptr b _] | "realloc", [.ptr b _, _] => .freeBlock b
  | "memcpy", [.ptr bd od, .ptr bs os_, .int .u64 n]
  | "memmove", [.ptr bd od, .ptr bs os_, .int .u64 n] => (readAt bs os_ n.toNat).union (writeAt bd od n.toNat)
  | "memset", [.ptr bd od, _, .int .u64 n] => writeAt bd od n.toNat
  | "memcmp", [.ptr b1 o1, .ptr b2 o2, .int .u64 n] => (readAt b1 o1 n.toNat).union (readAt b2 o2 n.toNat)
  | "strlen", [.ptr b off] | "strchr", [.ptr b off, _] => readCStr m b off
  | "strcmp", [.ptr b1 o1, .ptr b2 o2] | "strstr", [.ptr b1 o1, .ptr b2 o2] =>
    (readCStr m b1 o1).union (readCStr m b2 o2)
  | "strncmp", [.ptr b1 o1, .ptr b2 o2, .int .u64 n] =>
    (readCStrN m b1 o1 n.toNat).union (readCStrN m b2 o2 n.toNat)
  | "strcpy", [.ptr bd od, .ptr bs os_] =>
    match m.strlenAt bs os_ with
    | some len => (readAt bs os_ (len + 1)).union (writeAt bd od (len + 1)) | none => .empty
  | "memchr", [.ptr b off, _, .int .u64 n] => readAt b off n.toNat
  | "open", .ptr b off :: _ :: _ => (readCStr m b off).union errnoWr
  | "close", [_] | "fcntl", _ :: _ :: _ | "lseek", [_, _, _] | "lseek64", [_, _, _] => errnoWr
  | "read", [_, .ptr b off, .int .u64 n] => (writeAt b off n.toNat).union errnoWr
  | "write", [_, .ptr b off, .int .u64 n] => (readAt b off n.toNat).union errnoWr
  | "strerror", [_] => match os.strerrorBlk with | some old => .freeBlock old | none => .empty
  | "snprintf", buf :: .int .u64 sz :: .ptr bf of_ :: _
  | "vsnprintf", buf :: .int .u64 sz :: .ptr bf of_ :: _ =>
    let base := (readCStr m bf of_).union errnoWr
    match buf with | .ptr bb ob => if sz.toNat > 0 then base.union (writeAt bb ob sz.toNat) else base | _ => base
  | "stat64", [.ptr bp op, .ptr bs os_] => (readCStr m bp op).union ((writeAt bs os_ 144).union errnoWr)
  | _, _ => .all

def callFnFootprint (p : Prog) (m : Mem) (os : OSState)
    (sym : String) (fnTy : CTy) (argVals : List (Val × CTy)) : AccessFootprint :=
  if (p.fns sym).isSome then .empty
  else match fnTy.unqual with
    | .fnPtr _ paramTys variadic =>
      match coerceCallArgs m paramTys variadic argVals with
      | some coerced => extFootprint m os sym coerced | none => .empty
    | _ => .empty

/-- Interpret one pure expression redex as an access to an object. A value read
of an array decays to a pointer, so the interpreter receives the place type. -/
@[simp] def foldExprAccess {α : Type} (empty : α)
    (readPlace write modify : TypeEnv → BlockId → Int64 → CTy → α) (p : Prog) (cfg : PointerConfig)
    (env : Env) (m : Mem) : ExprState → α
  | .eval .rval (.var x) _ =>
    match env.lookup x with | some (b, ty) => readPlace p.tags b 0 ty | none => empty
  | .eval .rval (.vaStart ap _) _ | .eval .rval (.vaEnd ap) _ =>
    match env.lookup ap with
    | some (b, ty) => if ty.isVaList then write p.tags b 0 .vaList else empty | none => empty
  | .ret (.rval (.ptr b off) pty) (.derefF .rval :: _) =>
    match pty.unqual with | .ptr el => readPlace p.tags b off el | _ => empty
  | .ret (.rval iv _) (.indexIdxF .rval ptrVal pty :: _) =>
    match pty.unqual, valAsInt? iv with
    | .ptr el, some (_, idx) =>
      match evalPtrAdd cfg p.tags m ptrVal el idx with
      | some (.ptr b off) => readPlace p.tags b off el | _ => empty
    | _, _ => empty
  | .ret (.lval b off ty) (.memberF .rval fld :: _) =>
    match fieldLayout? p.tags ty fld with
    | some (foff, fty) => readPlace p.tags b (Int64.ofInt (off.toInt + foff)) fty | none => empty
  | .ret (.rval (.ptr b off) pty) (.arrowF .rval fld :: _) =>
    match pty.unqual with
    | .ptr sty => match fieldLayout? p.tags sty fld with
      | some (foff, fty) => readPlace p.tags b (Int64.ofInt (off.toInt + foff)) fty | none => empty
    | _ => empty
  | .ret _ (.assignRhsF op b off lty :: _) =>
    if op != .eq then modify p.tags b off lty
    else match lty.unqual with | .bitField _ _ _ => modify p.tags b off lty | _ => write p.tags b off lty
  | .ret (.lval b off lty) (.incDecF _ :: _) => modify p.tags b off lty
  | _ => empty

def stepExprFootprint (p : Prog) (cfg : PointerConfig) (env : Env) (m : Mem) :
    ExprState → AccessFootprint :=
  foldExprAccess .empty readPlaceFp
    (fun tags b off ty => writeAt b off (sizeofTy tags ty))
    (fun tags b off ty => rwAt b off (sizeofTy tags ty)) p cfg env m

/-- Access footprint of the next C small step from `s`. Fresh allocations (`strLit`,
`localDecl`, internal parameter slots, `malloc`/`calloc`) allocate disjoint blocks
and have empty conflict footprint on pre-existing memory. -/
def stepFootprint (p : Prog) (cfg : PointerConfig) : RunState → AccessFootprint
  | .returned _ _ _ | .ub => .empty
  | .running (.expr (.eval .rval (.strLit _) _) _ _) _ _ _ _ _ => .empty
  | .running (.expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: _)) _ _) _ _ m os _ =>
    callFnFootprint p m os sym fnTy []
  | .running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: _)) _ _) _ _ m os _ =>
    callFnFootprint p m os sym fnTy (done ++ [(v, ty)])
  | .running (.expr (.ret _ []) ctx _) _ blks _ _ k =>
    match ctx with | .returnVal => freeList ((returnFreeBlks blks k).getD blks) | _ => .empty
  | .running (.expr es _ _) env _ m _ _ => stepExprFootprint p cfg env m es
  | .running (.stmt .nop) _ blks _ _ k =>
    match k with | .blockEnd _ _ _ | .stop _ | .callFrame _ _ _ _ _ _ _ => freeList blks | _ => .empty
  | .running (.stmt s) env blks _ _ k =>
    match s with
    | .breakStmt => freeList ((loopFreeBlks true blks k).getD [])
    | .continueStmt => freeList ((loopFreeBlks false blks k).getD [])
    | .gotoStmt lbl => freeList ((gotoFreeBlks lbl env blks k).getD [])
    | .returnStmt none => if k.topRetTy.isVoid then freeList ((returnFreeBlks blks k).getD blks) else .empty
    | _ => .empty

/-- Two distinct threads in `pool` are about to execute conflicting memory accesses. -/
def ThreadPool.HasDataRace {ι : Type} (p : Prog) (cfg : PointerConfig) (pool : ThreadPool ι) : Prop :=
  ∃ i j, i ≠ j ∧
    (stepFootprint p cfg ((pool.threads i).resume pool.memory)).racesWith
      (stepFootprint p cfg ((pool.threads j).resume pool.memory))

/-- True C11 Data-Race Freedom (DRF): every reachable interleaving is UB-free and data-race-free. -/
def ThreadPool.DRFSafe {ι : Type} [DecidableEq ι] (p : Prog) (cfg : PointerConfig)
    (ext : ExtHandler) (start : ThreadPool ι) : Prop :=
  ∀ finish, Star (ThreadPool.Step p cfg ext) start finish →
    (∀ i, finish.threads i ≠ .ub) ∧ ¬ ThreadPool.HasDataRace p cfg finish

end C99.Sem
