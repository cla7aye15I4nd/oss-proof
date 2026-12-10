import Core.Unit
import Semantics.Step
import Libc

/-!
# Test Driver (`Tests.Run`)

Runs the trusted semantics itself: `runProgram` iterates `Semantics.step` with the external
model `Libc.call`. This file contains no semantic rules. It only builds the initial state
(globals, string literals, and `argc`/`argv` for a `main` that takes parameters) and
picks one `Oracle` per step (`refOracle`): fresh page-aligned block addresses, no failures, the
lowest free descriptor for `open`, and the format string as the output of `snprintf`. The oracle
delivers a signal only on the step after the program sends one to itself with `kill(getpid(), n)`
(`selfKill?`), or where a test asks for one (`sigAt`).
-/

namespace Tests.Run

open Core Semantics

/-- Result of running a program on `Semantics.step`. -/
inductive ExecResult where
  | ok (rv : Val)
  /-- An external call (`exit`, `abort`) ended the program with this status. -/
  | exited (code : Int)
  | ub (reason : String)
  | outOfFuel
  deriving DecidableEq, Repr

/-- The reference oracle for an external call `fn args` in memory `m`. -/
def extOracle (fn : String) (_args : List Val) (m : Mem) (os : OSState) : Oracle :=
  let base (idx : Nat) : UInt64 := UInt64.ofNat (m.freshBase 4096 + idx * 4096)
  match fn with
  | "open" | "open64" | "socket" | "dup" | "epoll_create1" | "eventfd" | "inotify_init1" =>
    let fd := ((List.range 256).map fun (i : Nat) => (i : Int) + 3).find? fun c => !os.openFds.contains (Int32.ofInt c)
    { base, num := fd.getD (-1) }
  | _ => { base }

private def emptyRefOracle : Oracle := {}

/-- The reference oracle for the next step of `s` (zero allocation on non-fd-allocating steps). -/
def refOracle (prog : Program) : RunState → Oracle
  | .running (.call _ (.addrOfFn ⟨none, name⟩ ..) _) _ _ _ os =>
    if name == "open" || name == "open64" || name == "socket" || name == "dup" ||
       name == "epoll_create1" || name == "eventfd" || name == "inotify_init1" then
      let fd := ((List.range 256).map fun (i : Nat) => (i : Int) + 3).find? fun c => !os.openFds.contains (Int32.ofInt c)
      { num := fd.getD (-1) }
    else emptyRefOracle
  | .running (.call _ callee _) (fr :: _) globals m os =>
    match Eval.evalExpr prog fr.locals fr.addrLocals globals m callee with
    | some (.fnPtr ⟨none, name⟩ _) =>
      if name == "open" || name == "open64" then
        let fd := ((List.range 256).map fun (i : Nat) => (i : Int) + 3).find? fun c => !os.openFds.contains (Int32.ofInt c)
        { num := fd.getD (-1) }
      else emptyRefOracle
    | _ => emptyRefOracle
  | _ => emptyRefOracle

/-- The process id `getpid` returns under the reference oracle (`Libc.getPosixId`). -/
def refPid : Int := 1000

/-- Executor policy, not a semantic rule: the signal the reference environment delivers before the
step after `s`. It is `n` exactly when `s` is the direct call `kill(selfPid, n)` of the external
`kill`; the semantics itself lets any signal arrive at any step. -/
def selfKill? (prog : Program) (selfPid : Int) : RunState → Option Int
  | .running (.call _ (.addrOfFn ⟨none, "kill"⟩ ..) [pidE, sigE]) (fr :: _) globals m _ =>
    let ev := Eval.evalExpr prog fr.locals fr.addrLocals globals m
    match prog.findFn? ⟨none, "kill"⟩, ev pidE, ev sigE with
    | none, some (.int _ pid), some (.int _ n) => if pid.toInt == selfPid then some n.toInt else none
    | _, _, _ => none
  | _ => none

/-- `Libc.call` under the reference oracle, as an `Except` for test harnesses. -/
def execExt (fn : String) (args : List Val) (m : Mem) (os : OSState) :
    Except String (Val × Mem × OSState) :=
  match Libc.call (extOracle fn args m os) fn args m os with
  | .ok rv m' os' => .ok (rv, m', os')
  | .ub => .error s!"undefined behaviour in external call `{fn}`"
  | .exit c _ _ => .error s!"external call `{fn}` ended the program with status {c}"
  | .callFn .. => .error s!"external call `{fn}` requested a callback"

private def ubLocOfState (prog : Program) : RunState → UInt8 × String
  | .running stmt frs globals m _ =>
    match stmt with
    | .skip => (0, "") | .seq .. => (1, "") | .scope .. => (2, "")
    | .setLocal name _ => (3, name) | .load dst .. => (4, dst)
    | .store .. => (5, "") | .loadBitfield dst .. => (6, dst)
    | .storeBitfield .. => (7, "") | .sealLocal name => (20, name) | .call _ (.addrOfFn sym ..) _ => (8, sym.name)
    | .call _ callee _ =>
      match frs with
      | fr :: _ =>
        match Eval.evalExpr prog fr.locals fr.addrLocals globals m callee with
        | some (.fnPtr sym _) => (8, sym.name)
        | _ => (9, "")
      | [] => (9, "")
    | .ifElse .. => (10, "") | .switchStmt .. => (11, "") | .switchCase .. => (12, "")
    | .whileLoop .. => (13, "") | .breakStmt => (14, "") | .continueStmt => (15, "")
    | .gotoStmt l => (16, l) | .labelStmt .. => (17, "") | .returnStmt _ => (18, "")
  | _ => (19, "")

private def formatUbLoc (tag : UInt8) (arg : String) : String :=
  match tag with
  | 0 => "function end" | 1 => "seq" | 2 => "scope entry"
  | 3 => s!"assignment to `{arg}`" | 4 => s!"load into `{arg}`"
  | 5 => "store" | 6 => s!"bit-field load into `{arg}`"
  | 7 => "bit-field store" | 8 => s!"call `{arg}`" | 9 => "indirect call"
  | 10 => "if condition" | 11 => "switch condition" | 12 => "case outside switch"
  | 13 => "loop condition" | 14 => "break" | 15 => "continue"
  | 16 => s!"goto `{arg}`" | 17 => "label" | 18 => "return" | 20 => s!"seal `{arg}`"
  | _ => "finished state"

/-- Which statement a state is about to execute, for the message of a UB result. -/
def describe (prog : Program) (s : RunState) : String :=
  let (tag, arg) := ubLocOfState prog s
  formatUbLoc tag arg

/-- Populate `.rodata` string pool in `m` for every string literal in `prog`. -/
def initStrPool (m : Mem) : List (List UInt8) → Mem
  | [] => m
  | bs :: rest =>
    if (m.strPool bs).isSome then initStrPool m rest
    else
      let arr := (bs.map MemByte.byte).toArray.push (.byte 0)
      if hsz : arr.size < ptrDiffLimit then
        let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase 0 arr.size 1 (by decide)
        let (bid, m1) := m.allocArr arr.size 1 .ro .global ba arr rfl hsz (by decide) hpos hba hdisj
        let m2 : Mem := { m1 with strPoolMap := m1.strPoolMap.insert bs bid }
        initStrPool m2 rest
      else initStrPool m rest

/-- Allocate and zero-initialize program + `<stdio.h>` globals into `(globals, m)`. -/
def initGlobals (tags : TypeEnv) (m : Mem) (env : GlobalAddrEnv) :
    List GlobalDef → GlobalAddrEnv × Mem
  | [] => (env, m)
  | g :: rest =>
    let sz := max 1 (sizeofTy tags g.ty)
    let al := max 1 (alignofTy tags g.ty)
    if hsz : sz < ptrDiffLimit then
      if hal : 0 < al then
        let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase 0 sz al hal
        let perm : Perm := if g.isConst then .ro else .rw
        let (bid, m1) := match g.initBytes? with
          | none => m.allocArr sz al perm .global ba (Array.replicate sz (.byte 0)) Array.size_replicate hsz hal hpos hba hdisj
          | some bs =>
            let bArr := bs.toArray
            m.allocArr sz al perm .global ba (Array.ofFn (n := sz) (fun i => .byte (bArr.getD i.val 0))) Array.size_ofFn hsz hal hpos hba hdisj
        initGlobals tags m1 (env.insert g.sym (bid, g.ty)) rest
      else initGlobals tags m env rest
    else initGlobals tags m env rest

/-- Overwrite initial bytes of an already-allocated global block (preserving `hiAddrInv`). -/
def setBlockInitBytes (m : Mem) (bid : BlockId) (bs : List MemByte) : Option Mem :=
  match h : m.blocks bid with
  | none => none
  | some blk =>
    let bArr := bs.toArray
    let blk' : Block := {
      blk with
      byteArr := Array.ofFn (n := blk.size) (fun i => bArr.getD i.val (.byte 0))
      bytesLen := Array.size_ofFn
    }
    have hle : blk'.baseAddr + max 1 blk'.size ≤ m.hiAddr := by
      simp only [Mem.blocks, Array.getD] at h
      split at h
      · exact m.hiAddrInv bid ‹_› blk h
      · cases h
    some { m with
      blockArr := m.blockArr.setIfInBounds bid (some blk')
      hiAddrInv := by
        intro i hi' b hget
        have hi0 : i < m.blockArr.size := by simpa [Array.size_setIfInBounds] using hi'
        rw [Array.getElem_setIfInBounds] at hget
        · split at hget
          · cases hget; exact hle
          · exact m.hiAddrInv i hi0 b hget
        · exact hi0 }

/-- Seal `const` fields inside non-const globals after static initialization. -/
def sealGlobalConsts (tags : TypeEnv) (globals : GlobalAddrEnv) (m : Mem) : List GlobalDef → Mem
  | [] => m
  | g :: rest =>
    let m' :=
      if g.isConst then m
      else match globals[g.sym]? with
        | some (bid, _) => (m.sealConst tags bid g.ty).getD m
        | none => m
    sealGlobalConsts tags globals m' rest

/-- Pass 2 of global initialization: populate structured `GlobalInit` bytes (including const globals). -/
def applyGlobalInits (prog : Program) (globals : GlobalAddrEnv) (m : Mem) : List GlobalDef → Except String Mem
  | [] => .ok m
  | g :: rest =>
    match g.init?, globals[g.sym]? with
    | some gi, some (bid, _) =>
      match Eval.evalGlobalInit prog globals m g.ty gi with
      | some bs =>
        match setBlockInitBytes m bid bs with
        | some m' => applyGlobalInits prog globals m' rest
        | none => .error s!"global initializer UB (setBlockInitBytes): {repr g.sym}"
      | none => .error s!"global initializer UB (evalGlobalInit): {repr g.sym} : {repr g.ty}"
    | _, _ => applyGlobalInits prog globals m rest

/-- Full execution trace including stdout/stderr capture (G7) and live heap-block leak count (G6). -/
structure ExecTrace where
  result : ExecResult
  stdout : List UInt8 := []
  stderr : List UInt8 := []
  leakedHeap : Nat := 0
  deriving DecidableEq, Repr

/-- Count still-live `.libcHeap` allocations at normal program exit (G6). -/
def countLiveHeap (m : Mem) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    if i < m.nextBlock then
      let acc' := match m.blocks i with
        | some blk => if blk.domain == .libcHeap then acc + 1 else acc
        | none => acc
      go (i + 1) acc'
    else acc
  termination_by m.nextBlock - i
  go 0 0

/-- Build POSIX `argc`/`argv` `.stack` blocks for arbitrary CLI argument strings. -/
def buildArgv (argv : List String) (m : Mem) : List Val × Mem :=
  let rec allocStrs (mCur : Mem) : List String → List (BlockId × Nat) × Mem
    | [] => ([], mCur)
    | s :: rest =>
      let bs := s.toUTF8.data.toList
      let sz := bs.length + 1
      if hsz : sz < ptrDiffLimit then
        let ⟨ba, hpos, hba, hdisj⟩ := mCur.pickBase 0 sz 1 (by decide)
        let (bid, m1) := mCur.alloc sz 1 .rw .stack ba
          (fun i => .byte (bs.getD i 0)) hsz (by decide) hpos hba hdisj
        let (restIds, m2) := allocStrs m1 rest
        ((bid, sz) :: restIds, m2)
      else allocStrs mCur rest
  let (strBlks, m1) := allocStrs m argv
  let slots : List MemByte :=
    strBlks.flatMap (fun (bid, sz) => Mem.encodePtr bid 0 ⟨0, sz, Nat.zero_le _⟩) ++ Mem.encodeNull
  let arrSz := slots.length
  if hsz : arrSz < ptrDiffLimit then
    let ⟨ba, hpos, hba, hdisj⟩ := m1.pickBase 0 arrSz 8 (by decide)
    let (ab, m2) := m1.alloc arrSz 8 .rw .stack ba
      (fun i => slots.getD i (.byte 0)) hsz (by decide) hpos hba hdisj
    ([Val.int .i32 (BitVec.ofInt 32 strBlks.length), .ptr ab 0 ⟨0, arrSz, Nat.zero_le _⟩], m2)
  else ([Val.int .i32 0, .null], m1)

/-- Arguments for the entry function `fn` when the caller gives none. A function without
parameters gets none. Any other is started as a hosted `main`: `argc = 1` and
`argv = {"prog", NULL}`, two `.stack` blocks in the shape `SpecProp.posixArgv` describes,
cut to the number of parameters. A function with more
than two parameters therefore still fails `entryState`. -/
def hostedArgs (fn : FnDef) (m : Mem) : List Val × Mem :=
  if fn.params.isEmpty then ([], m) else
    let (av, m') := buildArgv ["prog"] m
    (av.take fn.params.length, m')

/-- Ensure `in6addr_any` exists when not provided by compiled `Musl`.
(`stdin`/`stdout`/`stderr` are real compiled `Musl` globals initialized by `applyGlobalInits`.) -/
def initStdioStreams (globals : GlobalAddrEnv) (m : Mem) (os : OSState) :
    GlobalAddrEnv × Mem × OSState :=
  if globals[(⟨none, "in6addr_any"⟩ : SymRef)]?.isSome then (globals, m, os)
  else
    let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase 0 16 4 (by decide)
    let (ib, m') := m.alloc 16 4 .ro .global ba (fun _ => .byte 0)
      (by decide) (by decide) hpos hba hdisj
    (globals.insert ⟨none, "in6addr_any"⟩ (ib, .array (.int .u8) 16), m', os)

/-- Run a Core-IR program for up to `fuel` steps of `Semantics.step` under the reference oracle,
returning the full `ExecTrace` (exit result, captured stdout/stderr, and leaked heap count).
`sigAt i` is a signal a test has the environment deliver before step `i` (none by default). -/
def runProgramFull (fuel : Nat) (prog : Program) (fnSym : SymRef)
    (args : List Val) (argv : List String := ["prog"]) (maxStackDepth : Nat := 128)
    (sigAt : Nat → Option Int := fun _ => none) : ExecTrace :=
  match prog.findFn? fnSym with
  | none => { result := .ub s!"entry function `{fnSym.name}` not found" }
  | some fn =>
    let m0 := Mem.empty maxStackDepth
    let ⟨eba, ehpos, ehba, ehdisj⟩ := m0.pickBase 0x1000 4 4 (by decide)
    let (ebid, m1) := m0.alloc 4 4 .rw .global eba (fun _ => .byte 0) (by decide) (by decide) ehpos ehba ehdisj
    let m2 := initStrPool m1 (Core.collectProgStrs prog)
    let allG := Core.allInitGlobals prog
    let (globals0, m3a) := initGlobals prog.tags m2 {} allG
    match applyGlobalInits prog globals0 m3a allG with
    | .error err => { result := .ub err }
    | .ok m3i =>
      let m3 := sealGlobalConsts prog.tags globals0 m3i allG
      let os0 : OSState := { errnoBlk := ebid }
      let (globals, m3b, os1) := initStdioStreams globals0 m3 os0
      let (args, m4) :=
        if !args.isEmpty then (args, m3b)
        else if fn.params.isEmpty then ([], m3b)
        else let (av, m') := buildArgv argv m3b; (av.take fn.params.length, m')
      match entryState prog fn globals m4 os1 args with
      | none => { result := .ub "entryState failed" }
      | some s0 => go globals fuel none s0
where
  flushExit (globals : GlobalAddrEnv) (m : Mem) (os : OSState) : Mem × OSState :=
    let exitCall? :=
      match prog.findFn? ⟨none, "exit"⟩ with
      | some exitFn => entryState prog exitFn globals m os [.int .i32 (BitVec.ofInt 32 0)]
      | none =>
        match prog.findFn? ⟨none, "__stdio_exit"⟩ with
        | some flushFn => entryState prog flushFn globals m os []
        | none => none
    match exitCall? with
    | none => (m, os)
    | some sf => runFlush 200000 sf (m, os)
  runFlush : Nat → RunState → Mem × OSState → Mem × OSState
    | 0, _, fallback => fallback
    | _, .returned _ m' os', _ => (m', os')
    | _, .exited _ m' os', _ => (m', os')
    | _, .ub, fallback => fallback
    | n + 1, s, fallback => runFlush n (step prog Libc.call (refOracle prog s) s) fallback
  go (globals : GlobalAddrEnv) : Nat → Option Int → RunState → ExecTrace
    | 0, _, _ => { result := .outOfFuel }
    | _, _, .returned rv m os =>
      let (m', os') := flushExit globals m os
      { result := .ok rv, stdout := os'.stdoutBuf, stderr := os'.stderrBuf, leakedHeap := countLiveHeap m' }
    | _, _, .exited c m os =>
      { result := .exited c, stdout := os.stdoutBuf, stderr := os.stderrBuf, leakedHeap := countLiveHeap m }
    | _, _, .ub => { result := .ub "reached ub" }
    | n + 1, sent, s =>
      let o := match sent <|> sigAt (fuel - (n + 1)) with
        | none => refOracle prog s
        | sig => { refOracle prog s with sig }
      let (ubTag, ubArg) := ubLocOfState prog s
      let sent' := selfKill? prog refPid s
      match step prog Libc.call o s with
      | .ub => { result := .ub s!"undefined behaviour at {formatUbLoc ubTag ubArg}" }
      | s' => go globals n sent' s'

/-- Run a Core-IR program for up to `fuel` steps of `Semantics.step` under the reference oracle.
With `args = []` the entry function gets `hostedArgs`. -/
def runProgram (fuel : Nat) (prog : Program) (fnSym : SymRef)
    (args : List Val) (maxStackDepth : Nat := 128) : ExecResult :=
  (runProgramFull fuel prog fnSym args ["prog"] maxStackDepth).result

end Tests.Run
