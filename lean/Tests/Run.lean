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
  let base (idx : Nat) : UInt64 := UInt64.ofNat ((m.nextBlock + idx + 1) * 4096)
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
  | .exit c => .error s!"external call `{fn}` ended the program with status {c}"

/-- Which statement a state is about to execute, for the message of a UB result. -/
def describe : RunState → String
  | .running stmt _ _ _ _ =>
    match stmt with
    | .skip => "function end" | .seq .. => "seq" | .scope .. => "scope entry"
    | .setLocal name _ => s!"assignment to `{name}`" | .load dst .. => s!"load into `{dst}`"
    | .store .. => "store" | .loadBitfield dst .. => s!"bit-field load into `{dst}`"
    | .storeBitfield .. => "bit-field store"
    | .call _ (.addrOfFn sym ..) _ => s!"call `{sym.name}`" | .call .. => "indirect call"
    | .ifElse .. => "if condition" | .switchStmt .. => "switch condition" | .switchCase .. => "case outside switch"
    | .whileLoop .. => "loop condition" | .breakStmt => "break" | .continueStmt => "continue"
    | .gotoStmt l => s!"goto `{l}`" | .labelStmt .. => "label" | .returnStmt _ => "return"
  | _ => "finished state"

/-- Populate `.rodata` string pool in `m` for every string literal in `prog`. -/
def initStrPool (m : Mem) : List (List UInt8) → Mem
  | [] => m
  | bs :: rest =>
    if (m.strPool bs).isSome then initStrPool m rest
    else if hsz : bs.length + 1 < ptrDiffLimit then
      let ba : UInt64 := UInt64.ofNat ((m.nextBlock + 1) * 4096)
      have hba : ba.toNat % 1 = 0 := Nat.mod_one _
      let bytesFn : Nat → MemByte := fun i =>
        if h : i < bs.length then .byte (bs[i]'h)
        else if i == bs.length then .byte 0 else .undef
      let (bid, m1) := m.alloc (bs.length + 1) 1 .ro .global ba bytesFn hsz (by decide) hba
      let m2 : Mem := { m1 with strPool := fun s => if s == bs then some bid else m1.strPool s }
      initStrPool m2 rest
    else initStrPool m rest

/-- Allocate and zero-initialize program + `<stdio.h>` globals into `(globals, m)`. -/
def initGlobals (tags : TypeEnv) (m : Mem) (env : GlobalAddrEnv) :
    List GlobalDef → GlobalAddrEnv × Mem
  | [] => (env, m)
  | g :: rest =>
    let sz := max 1 (sizeofTy tags g.ty)
    let al := max 1 (alignofTy tags g.ty)
    let ba : UInt64 := UInt64.ofNat ((m.nextBlock + 1) * 4096)
    if hsz : sz < ptrDiffLimit then
      if hal : 0 < al then
        if hba : ba.toNat % al = 0 then
          let perm : Perm := if g.isConst then .ro else .rw
          let initFn : Nat → MemByte := match g.initBytes? with
            | none => fun _ => .byte 0
            | some bs => fun i => .byte (bs.getD i 0)
          let (bid, m1) := m.alloc sz al perm .global ba initFn hsz hal hba
          initGlobals tags m1 ((g.sym, bid, g.ty) :: env) rest
        else initGlobals tags m env rest
      else initGlobals tags m env rest
    else initGlobals tags m env rest

/-- Pass 2 of global initialization: populate structured `GlobalInit` bytes (including const globals). -/
def applyGlobalInits (prog : Program) (globals : GlobalAddrEnv) (m : Mem) : List GlobalDef → Option Mem
  | [] => some m
  | g :: rest =>
    match g.init?, globals.lookup g.sym with
    | some gi, some (bid, _) =>
      match Eval.evalGlobalInit prog globals m g.ty gi, hblk : m.blocks bid with
      | some bs, some blk =>
        let blk' : Block := { blk with bytes := fun i => if i < blk.size then bs.getD i (.byte 0) else blk.bytes i }
        let m' : Mem := {
          blocks := fun x => if x == bid then some blk' else m.blocks x
          nextBlock := m.nextBlock
          fresh := by
            intro x hx
            have hne : (x == bid) = false := beq_false_of_ne (by
              intro hxb; subst hxb; rw [m.fresh x hx] at hblk; cases hblk)
            simp [hne, m.fresh x hx]
          stackDepth := m.stackDepth
          maxStackDepth := m.maxStackDepth
          strPool := m.strPool }
        applyGlobalInits prog globals m' rest
      | _, _ => none
    | _, _ => applyGlobalInits prog globals m rest

private theorem pageBase_aligned (k : Nat) : (UInt64.ofNat (k * 4096)).toNat % 8 = 0 := by
  rw [UInt64.toNat_ofNat']; omega

/-- Arguments for the entry function `fn` when the caller gives none. A function without
parameters gets none. Any other is started as a hosted `main`: `argc = 1` and
`argv = {"prog", NULL}`, two `.stack` blocks in the shape `SpecProp.posixArgv` describes,
cut to the number of parameters. A function with more
than two parameters therefore still fails `entryState`. -/
def hostedArgs (fn : FnDef) (m : Mem) : List Val × Mem :=
  if fn.params.isEmpty then ([], m) else
    let name : List UInt8 := "prog".toUTF8.data.toList
    let (sb, m1) := m.alloc 5 1 .rw .stack (UInt64.ofNat ((m.nextBlock + 1) * 4096))
      (fun i => .byte (name.getD i 0)) (by decide) (by decide) (Nat.mod_one _)
    let slots := Mem.encodePtr sb 0 ⟨0, 5, by decide⟩ ++ Mem.encodeNull
    let (ab, m2) := m1.alloc 16 8 .rw .stack (UInt64.ofNat ((m1.nextBlock + 1) * 4096))
      (fun i => slots.getD i (.byte 0)) (by decide) (by decide) (pageBase_aligned _)
    ([Val.int .i32 1, .ptr ab 0 ⟨0, 16, by decide⟩].take fn.params.length, m2)

/-- Run a Core-IR program for up to `fuel` steps of `Semantics.step` under the reference oracle.
With `args = []` the entry function gets `hostedArgs`. -/
def runProgram (fuel : Nat) (prog : Program) (fnSym : SymRef)
    (args : List Val) (maxStackDepth : Nat := 128) : ExecResult :=
  match prog.findFn? fnSym with
  | none => .ub s!"entry function `{fnSym.name}` not found"
  | some fn =>
    let m0 := Mem.empty maxStackDepth
    let (ebid, m1) := m0.alloc 4 4 .rw .global 0x1000 (fun _ => .byte 0) (by decide) (by decide) (by decide)
    let m2 := initStrPool m1 (Core.collectProgStrs prog)
    let allG := Core.allInitGlobals prog
    let (globals, m3a) := initGlobals prog.tags m2 [] allG
    match applyGlobalInits prog globals m3a allG with
    | none => .ub "global initializer UB"
    | some m3 =>
      let os0 : OSState := { errnoBlk := ebid }
      let (args, m4) := if args.isEmpty then hostedArgs fn m3 else (args, m3)
      match entryState prog fn globals m4 os0 args with
      | none => .ub "entryState failed"
      | some s0 => go fuel s0
where
  go : Nat → RunState → ExecResult
    | 0, _ => .outOfFuel
    | _, .returned rv _ _ => .ok rv
    | _, .exited c => .exited c
    | _, .ub => .ub "reached ub"
    | n + 1, s =>
      match step prog Libc.call (refOracle prog s) s with
      | .ub => .ub s!"undefined behaviour at {describe s}"
      | s' => go n s'

end Tests.Run
