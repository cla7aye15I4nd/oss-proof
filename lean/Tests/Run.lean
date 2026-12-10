import Core.Unit
import Semantics.Step
import Libc

/-!
# Test Driver (`Tests.Run`)

Runs the trusted semantics itself: `runProgram` iterates `Semantics.step` with the external
model `Libc.call`. This file contains no semantic rules. It only builds the initial state
(globals, string literals, and `argc`/`argv` for a `main` that takes parameters) and
picks one `Oracle` per step (`refOracle`): fresh page-aligned block addresses, no failures, the
lowest free descriptor for `open`, and the format string as the output of `snprintf`.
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
def extOracle (fn : String) (args : List Val) (m : Mem) (os : OSState) : Oracle :=
  let base (idx : Nat) : UInt64 := UInt64.ofNat (m.freshBase 4096 + idx * 4096)
  match fn, args with
  | "open", _ =>
    let fd := ((List.range 256).map fun (i : Nat) => (i : Int) + 3).find? fun c => !os.openFds.contains (Int32.ofInt c)
    { base, num := fd.getD (-1) }
  | "snprintf", _ :: _ :: .ptr bf of_ sf :: _ =>
    let fmt := (Libc.cstrBytes m bf of_ sf false).getD []
    { base, num := fmt.length, bytes := fmt }
  | _, _ => { base }

/-- The reference oracle for the next step of `s`. -/
def refOracle (prog : Program) : RunState → Oracle
  | .running (.call _ callee argExprs) (fr :: _) globals m os =>
    let name := match Eval.evalExpr prog fr.locals fr.addrLocals globals m callee with
      | some (.fnPtr sym _) => sym.name
      | _ => ""
    extOracle name ((Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs).getD []) m os
  | .running _ _ _ m os => extOracle "" [] m os
  | _ => {}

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

/-- Initialize real `stdin`/`stdout`/`stderr` `FILE*` streams (fds 0/1/2) and `in6addr_any`. -/
def initStdioStreams (globals : GlobalAddrEnv) (m : Mem) (os : OSState) :
    GlobalAddrEnv × Mem × OSState :=
  let initOne (name : String) (fd : Int) (mCur : Mem) (osCur : OSState) : Mem × OSState :=
    let ⟨ba, hpos, hba, hdisj⟩ := mCur.pickBase 0 8 8 (by decide)
    let (fbid, m1) := mCur.alloc 8 8 .rw .global ba (fun _ => .byte 0)
      (by decide) (by decide) hpos hba hdisj
    let os1 := Libc.storeFileMeta osCur fbid fd 0 0 0 0 (-1)
    match globals[(⟨none, name⟩ : SymRef)]? with
    | some (gbid, _) =>
      match m1.blocks gbid with
      | some blk =>
        let ptrBs := Mem.encodePtr fbid 0 ⟨0, 8, by decide⟩
        match m1.writeBytes gbid 0 (Mem.fullSubObj blk) ptrBs with
        | some m2 => (m2, os1)
        | none => (m1, os1)
      | none => (m1, os1)
    | none => (m1, os1)
  let (m1, os1) := initOne "stdin" 0 m os
  let (m2, os2) := initOne "stdout" 1 m1 os1
  let (m3, os3) := initOne "stderr" 2 m2 os2
  let (globals', m4) :=
    if globals[(⟨none, "in6addr_any"⟩ : SymRef)]?.isSome then (globals, m3)
    else
      let ⟨ba, hpos, hba, hdisj⟩ := m3.pickBase 0 16 4 (by decide)
      let (ib, m4') := m3.alloc 16 4 .ro .global ba (fun _ => .byte 0)
        (by decide) (by decide) hpos hba hdisj
      (globals.insert ⟨none, "in6addr_any"⟩ (ib, .array (.int .u8) 16), m4')
  (globals', m4, os3)

/-- Run a Core-IR program for up to `fuel` steps of `Semantics.step` under the reference oracle,
returning the full `ExecTrace` (exit result, captured stdout/stderr, and leaked heap count). -/
def runProgramFull (fuel : Nat) (prog : Program) (fnSym : SymRef)
    (args : List Val) (argv : List String := ["prog"]) (maxStackDepth : Nat := 128) : ExecTrace :=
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
      | some s0 => go fuel s0
where
  go : Nat → RunState → ExecTrace
    | 0, _ => { result := .outOfFuel }
    | _, .returned rv m os =>
      let os' := Libc.flushStdioStdout os
      { result := .ok rv, stdout := os'.stdoutBuf, stderr := os'.stderrBuf, leakedHeap := countLiveHeap m }
    | _, .exited c m os =>
      { result := .exited c, stdout := os.stdoutBuf, stderr := os.stderrBuf, leakedHeap := countLiveHeap m }
    | _, .ub => { result := .ub "reached ub" }
    | n + 1, s =>
      let o := refOracle prog s
      let (ubTag, ubArg) := ubLocOfState prog s
      match step prog Libc.call o s with
      | .ub => { result := .ub s!"undefined behaviour at {formatUbLoc ubTag ubArg}" }
      | s' => go n s'

/-- Run a Core-IR program for up to `fuel` steps of `Semantics.step` under the reference oracle.
With `args = []` the entry function gets `hostedArgs`. -/
def runProgram (fuel : Nat) (prog : Program) (fnSym : SymRef)
    (args : List Val) (maxStackDepth : Nat := 128) : ExecResult :=
  (runProgramFull fuel prog fnSym args ["prog"] maxStackDepth).result

end Tests.Run
