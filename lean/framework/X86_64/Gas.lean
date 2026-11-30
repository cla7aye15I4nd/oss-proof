import X86_64.AST

/-! Typed GNU assembly syntax for importing x86-64 source. Instruction execution is
defined separately in `X86_64.Semantics` for the instructions supported there. -/

namespace X86_64.Gas

inductive Width where
  | byte | word | dword | qword
  deriving DecidableEq, Repr

def renderRegister (base : Reg64) (width : Width) : String := Id.run do
  if width == .qword then return base.render
  let suffix := match width with
    | .byte => "b" | .word => "w" | .dword => "d" | .qword => ""
  let (name, byteName) := match base with
    | .rax => ("ax", "al") | .rbx => ("bx", "bl")
    | .rcx => ("cx", "cl") | .rdx => ("dx", "dl")
    | .rsi => ("si", "sil") | .rdi => ("di", "dil")
    | .rsp => ("sp", "spl") | .rbp => ("bp", "bpl")
    | _ => ("", "")
  if name.isEmpty then return base.render ++ suffix
  return "%" ++ (match width with
    | .byte => byteName | .word => name | .dword => "e" ++ name | .qword => "r" ++ name)

inductive Scale where
  | one | two | four | eight
  deriving DecidableEq, Repr

def Scale.render : Scale → String
  | .one => "1" | .two => "2" | .four => "4" | .eight => "8"

inductive Operand where
  | reg (base : Reg64) (width : Width)
  | immediate (value : Int)
  | label (name : String)
  | memory (disp : Int) (base : Option Reg64) (index : Option (Reg64 × Scale))
  deriving Repr

def Operand.render : Operand → String
  | .reg r w => renderRegister r w
  | .immediate i => "$" ++ toString i
  | .label n => n
  | .memory d base index =>
    let offset := if d == 0 then "" else toString d
    let baseReg := (base.map Reg64.render).getD ""
    let indexed := match index with
      | none => ""
      | some (i, s) => "," ++ i.render ++ (if s == .one then "" else "," ++ s.render)
    offset ++ "(" ++ baseReg ++ indexed ++ ")"

inductive Opcode where
  | adcq | addq | andl | andq | cmovgel | cmovlel | cmpl | cmpw | decl
  | jbe | je | jg | jge | jl | jmp | jne | js | leaq | movl | movq | movzwl
  | negq | orl | orw | prefetcht1 | retq | shll | shrl | shrq | subb | subl
  | subq | testl | xorl | xorq
  deriving Repr

def Opcode.render : Opcode → String
  | .adcq => "adcq" | .addq => "addq" | .andl => "andl" | .andq => "andq"
  | .cmovgel => "cmovgel" | .cmovlel => "cmovlel" | .cmpl => "cmpl" | .cmpw => "cmpw"
  | .decl => "decl" | .jbe => "jbe" | .je => "je" | .jg => "jg" | .jge => "jge"
  | .jl => "jl" | .jmp => "jmp" | .jne => "jne" | .js => "js" | .leaq => "leaq"
  | .movl => "movl" | .movq => "movq" | .movzwl => "movzwl" | .negq => "negq"
  | .orl => "orl" | .orw => "orw" | .prefetcht1 => "prefetcht1" | .retq => "retq"
  | .shll => "shll" | .shrl => "shrl" | .shrq => "shrq" | .subb => "subb"
  | .subl => "subl" | .subq => "subq" | .testl => "testl" | .xorl => "xorl" | .xorq => "xorq"

inductive Statement where
  | text
  | global (symbol : String)
  | label (symbol : String)
  | p2align (log2 : Nat)
  | instr (opcode : Opcode) (operands : List Operand)
  deriving Repr

def Statement.render : Statement → String
  | .text => ".text"
  | .global n => ".globl " ++ n
  | .label n => n ++ ":"
  | .p2align n => ".p2align " ++ toString n
  | .instr op args => "\t" ++ op.render ++ "\t" ++ String.intercalate ", " (args.map Operand.render)

def emit (program : List Statement) : String :=
  String.intercalate "\n" (program.map Statement.render) ++ "\n"

end X86_64.Gas
