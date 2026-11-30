import C99.AST

/-!
# x86-64 System V Assembly AST (`X86_64.AST`)

Application-agnostic x86-64 GAS/ELF abstract syntax tree for verifying
native assembly routines (e.g. crypto and compression primitives) alongside
C99 translation units over the shared `C99.Mem` model.
-/

namespace X86_64

/-- 64-bit general-purpose x86-64 registers. -/
inductive Reg64 where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, Inhabited

/-- 8-bit low-byte general-purpose registers. -/
inductive Reg8 where
  | al | cl | dl | bl | sil | dil | r8b | r9b | r10b | r11b
  deriving DecidableEq, Repr, Inhabited

namespace Reg64

def render : Reg64 → String
  | .rax => "%rax" | .rcx => "%rcx" | .rdx => "%rdx" | .rbx => "%rbx"
  | .rsp => "%rsp" | .rbp => "%rbp" | .rsi => "%rsi" | .rdi => "%rdi"
  | .r8  => "%r8"  | .r9  => "%r9"  | .r10 => "%r10" | .r11 => "%r11"
  | .r12 => "%r12" | .r13 => "%r13" | .r14 => "%r14" | .r15 => "%r15"

/-- System V AMD64 ABI callee-saved general-purpose registers (plus `rsp`). -/
def calleeSaved : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- System V AMD64 ABI integer argument registers. -/
def sysvArgs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

end Reg64

namespace Reg8

def parent : Reg8 → Reg64
  | .al => .rax | .cl => .rcx | .dl => .rdx | .bl => .rbx
  | .sil => .rsi | .dil => .rdi
  | .r8b => .r8 | .r9b => .r9 | .r10b => .r10 | .r11b => .r11

def render : Reg8 → String
  | .al => "%al" | .cl => "%cl" | .dl => "%dl" | .bl => "%bl"
  | .sil => "%sil" | .dil => "%dil"
  | .r8b => "%r8b" | .r9b => "%r9b" | .r10b => "%r10b" | .r11b => "%r11b"

end Reg8

/-- Core x86-64 instruction set (AT&T operand order: source, destination). -/
inductive Instr where
  | endbr64
  | xor64 (src dst : Reg64)
  | movReg64 (src dst : Reg64)
  | movImm64 (imm : Int64) (dst : Reg64)
  | movStore8 (src : Reg8) (base : Reg64) (disp : Int64 := 0)
  | movStore64 (src : Reg64) (base : Reg64) (disp : Int64 := 0)
  | movLoad8 (base : Reg64) (disp : Int64 := 0) (dst : Reg8)
  | movLoad64 (base : Reg64) (disp : Int64 := 0) (dst : Reg64)
  | addImm64 (imm : Int64) (dst : Reg64)
  | subImm64 (imm : Int64) (dst : Reg64)
  | cmpImm64 (imm : Int64) (reg : Reg64)
  | testImm64 (imm : Int64) (reg : Reg64)
  | lea (disp : Int64) (base : Reg64) (dst : Reg64)
  | jmp (lbl : String)
  | je (lbl : String)
  | jz (lbl : String)
  | jne (lbl : String)
  | jnz (lbl : String)
  | jae (lbl : String)
  | jb (lbl : String)
  | ret (rep : Bool := false)
  deriving DecidableEq, Repr, Inhabited

/-- Item inside an assembly function body (local label, alignment directive, or instruction). -/
inductive AsmItem where
  | label (name : String)
  | align (bytes : Nat)
  | instr (i : Instr)
  deriving DecidableEq, Repr, Inhabited

/-- ELF assembly function definition. -/
structure AsmFn where
  name : String
  isGlobal : Bool := true
  align : Option Nat := some 16
  emitCfi : Bool := true
  items : List AsmItem
  deriving DecidableEq, Repr, Inhabited

/-- Assembly translation unit emitted to a standalone `.s` file. -/
structure AsmTU where
  fileName : String
  fns : List AsmFn
  deriving DecidableEq, Repr, Inhabited

/-- Linked assembly program mapping symbol names to definitions. -/
structure AsmProg where
  fns : String → Option AsmFn

namespace AsmProg

def empty : AsmProg := ⟨fun _ => none⟩

def ofTUs (tus : List AsmTU) : AsmProg :=
  let allFns := tus.flatMap fun tu => tu.fns.map fun f => (f.name, f)
  ⟨fun sym => allFns.lookup sym⟩

end AsmProg

end X86_64
