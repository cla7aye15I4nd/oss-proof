import X86_64.AST
import C99.Mem

/-!
# x86-64 Operational Semantics over Shared `C99.Mem` (`X86_64.Semantics`)

Deterministic instruction-level small-step semantics operating directly on
`C99.Mem` byte blocks, tracking register provenance (`.int` vs `.ptr`), CPU flags,
and System V AMD64 callee-saved / return-address invariants.
-/

namespace X86_64

/-- Runtime value held in a 64-bit x86-64 register. -/
inductive AsmVal where
  | undef
  | int (v : BitVec 64)
  | ptr (b : C99.BlockId) (off : Int64)
  | retSentinel
  deriving DecidableEq, Repr, Inhabited

/-- x86-64 RFLAGS subset needed for integer/pointer control flow. -/
structure Flags where
  zf : Bool := false
  cf : Bool := false
  sf : Bool := false
  of : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev RegFile := Reg64 → AsmVal

namespace RegFile

def set (rf : RegFile) (r : Reg64) (v : AsmVal) : RegFile :=
  fun x => if x == r then v else rf x

@[simp] theorem set_same (rf : RegFile) (r : Reg64) (v : AsmVal) :
    (rf.set r v) r = v := by
  simp [set]

@[simp] theorem set_ne (rf : RegFile) {r r' : Reg64} (v : AsmVal) (h : r' ≠ r) :
    (rf.set r v) r' = rf r' := by
  simp [set, h]

end RegFile

namespace AsmFn

def instrList (fn : AsmFn) : List Instr :=
  fn.items.filterMap fun
    | .instr i => some i
    | _ => none

private def labelPcAux (lbl : String) (pc : Nat) : List AsmItem → Option Nat
  | [] => none
  | .label name :: rest => if name == lbl then some pc else labelPcAux lbl pc rest
  | .align _ :: rest => labelPcAux lbl pc rest
  | .instr _ :: rest => labelPcAux lbl (pc + 1) rest

def labelPc (fn : AsmFn) (lbl : String) : Option Nat :=
  labelPcAux lbl 0 fn.items

end AsmFn

/-- Machine execution state for a single x86-64 assembly function call. -/
inductive AsmState where
  | running (fn : AsmFn) (pc : Nat) (regs : RegFile) (flags : Flags) (mem : C99.Mem) (initRegs : RegFile)
  | returned (retVal : AsmVal) (mem : C99.Mem)
  | ub

namespace Sem

def subFlags (a b : BitVec 64) : Flags :=
  let res := a - b
  { zf := res == 0
    cf := decide (a.toNat < b.toNat)
    sf := res.msb
    of := (a.msb != b.msb) && (res.msb != a.msb) }

def addFlags (a b : BitVec 64) : Flags :=
  let res := a + b
  { zf := res == 0
    cf := decide (res.toNat < a.toNat)
    sf := res.msb
    of := (a.msb == b.msb) && (res.msb != a.msb) }

def logicFlags (res : BitVec 64) : Flags :=
  { zf := res == 0, cf := false, sf := res.msb, of := false }

def calleeSavedOk (regs initRegs : RegFile) : Bool :=
  regs .rsp == initRegs .rsp && Reg64.calleeSaved.all fun r => regs r == initRegs r

/-- Single deterministic step of `AsmState`. Any invalid pointer, OOB memory
access, uninitialized operand, missing label, or clobbered callee-saved
register transitions to `AsmState.ub`. -/
def stepDet : AsmState → AsmState
  | .ub => .ub
  | .returned r m => .returned r m
  | .running fn pc regs flags mem initRegs =>
    match fn.instrList[pc]? with
    | none => .ub
    | some ins =>
      let adv (regs' : RegFile := regs) (flags' : Flags := flags) (mem' : C99.Mem := mem) : AsmState :=
        .running fn (pc + 1) regs' flags' mem' initRegs
      let jump (lbl : String) : AsmState :=
        match fn.labelPc lbl with
        | some npc => .running fn npc regs flags mem initRegs
        | none => .ub
      match ins with
      | .endbr64 => adv
      | .xor64 src dst =>
        if src == dst then
          adv (regs.set dst (.int 0)) (logicFlags 0)
        else
          match regs src, regs dst with
          | .int vs, .int vd =>
            let res := vd ^^^ vs
            adv (regs.set dst (.int res)) (logicFlags res)
          | _, _ => .ub
      | .movReg64 src dst =>
        match regs src with
        | .undef => .ub
        | v => adv (regs.set dst v)
      | .movImm64 imm dst =>
        adv (regs.set dst (.int (BitVec.ofInt 64 imm.toInt)))
      | .movStore8 src base disp =>
        match regs src.parent, regs base with
        | .int v, .ptr b off =>
          let newOff := off.toInt + disp.toInt
          if 0 ≤ newOff then
            match mem.writeBytes b (Int64.ofInt newOff) [.byte (UInt8.ofNat (v.toNat % 256))] with
            | some mem' => adv regs flags mem'
            | none => .ub
          else .ub
        | _, _ => .ub
      | .movStore64 src base disp =>
        match regs src, regs base with
        | .int v, .ptr b off =>
          let newOff := off.toInt + disp.toInt
          if 0 ≤ newOff then
            match mem.writeBytes b (Int64.ofInt newOff) (C99.Mem.encodeInt .u64 v) with
            | some mem' => adv regs flags mem'
            | none => .ub
          else .ub
        | .ptr pb po, .ptr b off =>
          let newOff := off.toInt + disp.toInt
          if 0 ≤ newOff then
            match mem.writeBytes b (Int64.ofInt newOff) (C99.Mem.encodePtr pb po) with
            | some mem' => adv regs flags mem'
            | none => .ub
          else .ub
        | _, _ => .ub
      | .movLoad8 base disp dst =>
        match regs base with
        | .ptr b off =>
          let newOff := off.toInt + disp.toInt
          if 0 ≤ newOff then
            match mem.readBytes b (Int64.ofInt newOff) 1 with
            | some [.byte byte] =>
              let cur := match regs dst.parent with | .int v => v | _ => 0
              let cleared := cur &&& (~~~(0xff#64))
              adv (regs.set dst.parent (.int (cleared ||| BitVec.ofNat 64 byte.toNat)))
            | _ => .ub
          else .ub
        | _ => .ub
      | .movLoad64 base disp dst =>
        match regs base with
        | .ptr b off =>
          let newOff := off.toInt + disp.toInt
          if 0 ≤ newOff then
            match mem.readBytes b (Int64.ofInt newOff) 8 with
            | some bs =>
              match C99.Mem.decodePtr bs with
              | some (.ptr pb po) => adv (regs.set dst (.ptr pb po))
              | _ =>
                match C99.Mem.decodeInt .u64 bs with
                | some v => adv (regs.set dst (.int v))
                | none => .ub
            | none => .ub
          else .ub
        | _ => .ub
      | .addImm64 imm dst =>
        match regs dst with
        | .int v =>
          let immBV := BitVec.ofInt 64 imm.toInt
          adv (regs.set dst (.int (v + immBV))) (addFlags v immBV)
        | _ => .ub
      | .subImm64 imm dst =>
        match regs dst with
        | .int v =>
          let immBV := BitVec.ofInt 64 imm.toInt
          adv (regs.set dst (.int (v - immBV))) (subFlags v immBV)
        | _ => .ub
      | .cmpImm64 imm reg =>
        match regs reg with
        | .int v =>
          let immBV := BitVec.ofInt 64 imm.toInt
          adv regs (subFlags v immBV)
        | _ => .ub
      | .testImm64 imm reg =>
        let immBV := BitVec.ofInt 64 imm.toInt
        match regs reg with
        | .int v => adv regs (logicFlags (v &&& immBV))
        | .ptr b off =>
          match mem.addrOf b off with
          | some addr => adv regs (logicFlags (BitVec.ofNat 64 addr.toNat &&& immBV))
          | none => .ub
        | _ => .ub
      | .lea disp base dst =>
        match regs base with
        | .int v =>
          adv (regs.set dst (.int (v + BitVec.ofInt 64 disp.toInt)))
        | .ptr b off =>
          match mem.blocks b with
          | some blk =>
            let newOff := off.toInt + disp.toInt
            if 0 ≤ newOff && newOff ≤ (blk.size : Int) then
              adv (regs.set dst (.ptr b (Int64.ofInt newOff)))
            else .ub
          | none => .ub
        | _ => .ub
      | .jmp lbl => jump lbl
      | .je lbl | .jz lbl => if flags.zf then jump lbl else adv
      | .jne lbl | .jnz lbl => if !flags.zf then jump lbl else adv
      | .jae lbl => if !flags.cf then jump lbl else adv
      | .jb lbl => if flags.cf then jump lbl else adv
      | .ret _ =>
        if calleeSavedOk regs initRegs then .returned (regs .rax) mem else .ub

def AsmStep (s s' : AsmState) : Prop :=
  (∃ fn pc regs fl mem ir, s = .running fn pc regs fl mem ir) ∧ stepDet s = s'

inductive AsmStar : AsmState → AsmState → Prop where
  | refl (s : AsmState) : AsmStar s s
  | tail {s s' s'' : AsmState} : AsmStar s s' → AsmStep s' s'' → AsmStar s s''

def AsmSafe (s : AsmState) : Prop :=
  ∀ s', AsmStar s s' → match s' with | .ub => False | _ => True

def AsmTerminatesSafely (s : AsmState) : Prop :=
  AsmSafe s ∧ ∃ rv m', AsmStar s (.returned rv m')

def runN : Nat → AsmState → AsmState
  | 0, s => s
  | n + 1, s => runN n (stepDet s)

end Sem
end X86_64
