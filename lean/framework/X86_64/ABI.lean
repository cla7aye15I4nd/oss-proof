import X86_64.Semantics
import C99.Semantics

/-!
# System V AMD64 C99 ↔ Assembly ABI Bridge (`X86_64.ABI`)

Connects `C99.Sem.ExtHandler` calls to verified `X86_64.AsmProg` routines
over the shared `C99.Mem` memory model, and defines Verus-style assembly
safety contracts (`AsmContract`, `AsmContractSafe`).
-/

namespace X86_64.ABI

open C99 X86_64.Sem

def cValToAsmVal : C99.Val → Option AsmVal
  | .null => some (.int 0)
  | .int k bv =>
    let iv := if k.signed then bv.toInt else (bv.toNat : Int)
    some (.int (BitVec.ofInt 64 iv))
  | .ptr b off => some (.ptr b off)
  | _ => none

def asmValToCVal (retTy : C99.CTy) (v : AsmVal) : Option C99.Val :=
  let ut := retTy.unqual
  if ut.isVoid then some .void
  else if let some k := ut.intKind? then
    match v with
    | .int bv => some (.int k (BitVec.ofNat k.bits bv.toNat))
    | _ => none
  else match ut, v with
    | .ptr _, .ptr b off => some (.ptr b off)
    | .ptr _, .int bv => if bv == 0 then some .null else none
    | _, _ => none

def bindSysvArgs : List Reg64 → List AsmVal → RegFile → RegFile
  | [], _, rf => rf
  | _, [], rf => rf
  | r :: rs, v :: vs, rf => bindSysvArgs rs vs (rf.set r v)

def initRegFileValid (args : List AsmVal) (initRegs : RegFile) : Prop :=
  initRegs .rsp = .retSentinel ∧
  (∀ r ∈ Reg64.calleeSaved, ∃ v : BitVec 64, initRegs r = .int v) ∧
  (bindSysvArgs Reg64.sysvArgs args initRegs) .rsp = .retSentinel ∧
  ∀ r ∈ Reg64.calleeSaved, (bindSysvArgs Reg64.sysvArgs args initRegs) r = initRegs r

def asmCallInit (fn : AsmFn) (args : List C99.Val) (m : C99.Mem) (initRegs : RegFile) :
    Option AsmState := do
  guard (args.length ≤ Reg64.sysvArgs.length)
  let asmArgs ← args.mapM cValToAsmVal
  let regs0 := bindSysvArgs Reg64.sysvArgs asmArgs initRegs
  return .running fn 0 regs0 {} m initRegs

/-- Relational System V AMD64 external call semantics for verified assembly functions.
Requires every valid initial callee-saved register assignment to behave consistently
without UB. -/
def AsmExtOk (prog : AsmProg) (sigs : String → Option C99.FnSig)
    (sym : String) (args : List C99.Val) (m : C99.Mem) (os : C99.OSState)
    (ret : C99.Val) (m' : C99.Mem) (os' : C99.OSState) : Prop :=
  ∃ fn retTy paramTys asmArgs,
    prog.fns sym = some fn ∧
    sigs sym = some (retTy, paramTys, false) ∧
    args.length = paramTys.length ∧
    args.mapM cValToAsmVal = some asmArgs ∧
    os' = os ∧
    ∀ initRegs, initRegFileValid asmArgs initRegs →
      ∃ s0 rv,
        asmCallInit fn args m initRegs = some s0 ∧
        AsmStar s0 (.returned rv m') ∧
        asmValToCVal retTy rv = some ret

/-- Composes an `AsmProg` into any `C99.ExtHandler` (e.g. `C99.Libc.ExtStep`). -/
def asmExt (prog : AsmProg) (sigs : String → Option C99.FnSig)
    (fallback : C99.ExtHandler) : C99.ExtHandler :=
  fun sym args m os out =>
    if (prog.fns sym).isSome then
      match out with
      | .ok ret m' os' => AsmExtOk prog sigs sym args m os ret m' os'
      | .ub => ¬ ∃ ret m' os', AsmExtOk prog sigs sym args m os ret m' os'
    else
      fallback sym args m os out

/-- Verus-style safety contract for an assembly routine operating on `C99.Mem`. -/
structure AsmContract where
  fnName : String
  retTy : C99.CTy
  paramTys : List C99.CTy
  pre : C99.Mem → List C99.Val → Prop
  modSet : C99.Mem → List C99.Val → C99.BlockId → Prop
  post : C99.Mem → List C99.Val → C99.Val → C99.Mem → Prop

def AsmContractSafe (prog : AsmProg) (sigs : String → Option C99.FnSig) (c : AsmContract) : Prop :=
  ∃ fn,
    prog.fns c.fnName = some fn ∧
    sigs c.fnName = some (c.retTy, c.paramTys, false) ∧
    ∀ m args asmArgs,
      args.length = c.paramTys.length →
      c.pre m args →
      args.mapM cValToAsmVal = some asmArgs →
      ∃ rv m' ret,
        asmValToCVal c.retTy rv = some ret ∧
        c.post m args ret m' ∧
        ∀ initRegs, initRegFileValid asmArgs initRegs →
          ∃ s0,
            asmCallInit fn args m initRegs = some s0 ∧
            AsmTerminatesSafely s0 ∧
            AsmStar s0 (.returned rv m')

end X86_64.ABI
