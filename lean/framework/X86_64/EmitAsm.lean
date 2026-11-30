import X86_64.AST

/-!
# 1-to-1 GAS AT&T Assembly Emitter (`X86_64.EmitAsm`)

Pure structural printer from `X86_64.AsmTU` to GNU Assembler AT&T syntax
matching ELF x86-64 object code byte-for-byte under Clang/GAS.
-/

namespace X86_64.EmitAsm

private def fmtMem (disp : Int64) (base : Reg64) : String :=
  if disp.toInt == 0 then s!"({base.render})"
  else s!"{disp.toInt}({base.render})"

def emitInstr : Instr → String
  | .endbr64 => "\tendbr64"
  | .xor64 src dst => s!"\txorq\t{src.render},{dst.render}"
  | .movReg64 src dst => s!"\tmovq\t{src.render},{dst.render}"
  | .movImm64 imm dst => s!"\tmovq\t${imm.toInt},{dst.render}"
  | .movStore8 src base disp => s!"\tmovb\t{src.render},{fmtMem disp base}"
  | .movStore64 src base disp => s!"\tmovq\t{src.render},{fmtMem disp base}"
  | .movLoad8 base disp dst => s!"\tmovb\t{fmtMem disp base},{dst.render}"
  | .movLoad64 base disp dst => s!"\tmovq\t{fmtMem disp base},{dst.render}"
  | .addImm64 imm dst => s!"\taddq\t${imm.toInt},{dst.render}"
  | .subImm64 imm dst => s!"\tsubq\t${imm.toInt},{dst.render}"
  | .cmpImm64 imm reg => s!"\tcmpq\t${imm.toInt},{reg.render}"
  | .testImm64 imm reg => s!"\ttestq\t${imm.toInt},{reg.render}"
  | .lea disp base dst => s!"\tleaq\t{fmtMem disp base},{dst.render}"
  | .jmp lbl => s!"\tjmp\t{lbl}"
  | .je lbl => s!"\tje\t{lbl}"
  | .jz lbl => s!"\tjz\t{lbl}"
  | .jne lbl => s!"\tjne\t{lbl}"
  | .jnz lbl => s!"\tjnz\t{lbl}"
  | .jae lbl => s!"\tjae\t{lbl}"
  | .jb lbl => s!"\tjb\t{lbl}"
  | .ret false => "\tret"
  | .ret true => "\trep ret"

def emitItem : AsmItem → String
  | .label name => s!"{name}:"
  | .align n => s!".align\t{n}"
  | .instr i => emitInstr i

def emitFn (fn : AsmFn) : String :=
  let hdr :=
    (if fn.isGlobal then [s!".globl\t{fn.name}"] else []) ++
    [s!".type\t{fn.name},@function"] ++
    (match fn.align with | some n => [s!".align\t{n}"] | none => []) ++
    [s!"{fn.name}:"] ++
    (if fn.emitCfi then [".cfi_startproc"] else [])
  let body := fn.items.map emitItem
  let ftr :=
    (if fn.emitCfi then [".cfi_endproc"] else []) ++
    [s!".size\t{fn.name},.-{fn.name}"]
  String.intercalate "\n" (hdr ++ body ++ ftr)

def emitAsmTU (tu : AsmTU) : String :=
  let parts := ".text" :: tu.fns.map emitFn
  String.intercalate "\n" parts ++ "\n"

end X86_64.EmitAsm
