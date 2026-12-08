import Core.IR
import Core.Contract

/-!
# Translation Unit, Surface C Printer, and Unified C DSL (`Core.DSL`)

Provides:
- `TranslationUnit`: bundles Core-IR functions, globals, tags, contracts, and
  optional surface C printing metadata;
- `EmitC`: prints valid C source + `_Static_assert` ABI/constant checks;
- Verus-style DSL macros for declaring C functions with optional
  `requires` / `modifies` / `ensures` clauses directly in Lean.
-/

namespace Core

/-- A single compiled C translation unit with its optional DSL contracts. -/
structure TranslationUnit where
  tuId : TUId
  cFile : String
  includes : List String := []
  tags : TypeEnv := []
  globals : List GlobalDef := []
  fns : List FnDef := []
  extProtos : List FnProto := []
  contracts : List FnContract := []
  /-- Compile-time constant assertions `(cExpr, expectedVal)` emitted as `_Static_assert`. -/
  constAsserts : List (String × Int) := []
  deriving DecidableEq, Repr, Inhabited

def linkTUs (tus : List TranslationUnit) : Program × List FnContract :=
  let prog : Program := {
    tags := tus.flatMap (·.tags)
    globals := tus.flatMap (·.globals)
    fns := tus.flatMap (·.fns)
    extProtos := tus.flatMap (·.extProtos)
  }
  let contracts := tus.flatMap (·.contracts)
  (prog, contracts)

namespace EmitC

def emitIntKind : IntKind → String
  | .i8  => "char"
  | .u8  => "unsigned char"
  | .i16 => "short"
  | .u16 => "unsigned short"
  | .i32 => "int"
  | .u32 => "unsigned int"
  | .i64 => "long"
  | .u64 => "unsigned long"
  | .i128 => "__int128"
  | .u128 => "unsigned __int128"

def emitFloatKind : FloatKind → String
  | .f32 => "float"
  | .f64 => "double"

partial def emitType : CTy → String
  | .void => "void"
  | .bool => "_Bool"
  | .int k => emitIntKind k
  | .flt k => emitFloatKind k
  | .ptr (.structTy "__va_list_tag") => "__builtin_va_list"
  | .ptr t => s!"{emitType t} *"
  | .fnPtr r ps v =>
    let pStr := if ps.isEmpty then "void" else String.intercalate ", " (ps.map emitType)
    let vStr := if v then ", ..." else ""
    s!"{emitType r} (*)({pStr}{vStr})"
  | .array t n => s!"{emitType t}[{n}]"
  | .structTy tag => s!"struct {tag}"
  | .unionTy tag => s!"union {tag}"
  | .const_ t => s!"const {emitType t}"

def emitUnOp : UnOp → String
  | .neg => "-"
  | .bitNot => "~"
  | .logNot => "!"

def emitBinOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .bitAnd => "&" | .bitOr => "|" | .bitXor => "^" | .shl => "<<" | .shr => ">>"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def escapeByte (b : UInt8) : String :=
  if b == 92 then "\\\\"
  else if b == 34 then "\\\""
  else if b == 63 then "\\077"
  else if b == 10 then "\\n"
  else if b == 13 then "\\r"
  else if b == 9 then "\\t"
  else if 32 ≤ b.toNat ∧ b.toNat < 127 then String.singleton (Char.ofNat b.toNat)
  else
    let n := b.toNat
    let d (x : Nat) : Char := Char.ofNat (48 + x)
    s!"\\{d (n / 64)}{d ((n / 8) % 8)}{d (n % 8)}"

def hexDigits (n : Nat) (val : Nat) : String :=
  let hex (d : Nat) : Char := Char.ofNat (if d < 10 then 48 + d else 87 + d)
  String.ofList ((List.range n).map fun i => hex ((val >>> (4 * (n - 1 - i))) &&& 0xF))

def emitFloatLit (k : FloatKind) (bits : UInt64) : String :=
  match k with
  | .f64 =>
    let b := bits.toNat
    let pfx := if (b >>> 63) &&& 1 == 1 then "-" else ""
    let exp := (b >>> 52) &&& 0x7FF
    let frac := b &&& 0xFFFFFFFFFFFFF
    if exp == 0x7FF then if frac == 0 then s!"({pfx}__builtin_inf())" else "(__builtin_nan(\"\"))"
    else if exp == 0 && frac == 0 then s!"({pfx}0.0)"
    else if exp == 0 then s!"({pfx}0x0.{hexDigits 13 frac}p-1022)"
    else s!"({pfx}0x1.{hexDigits 13 frac}p{(exp : Int) - 1023})"
  | .f32 =>
    let b := bits.toNat &&& 0xFFFFFFFF
    let pfx := if (b >>> 31) &&& 1 == 1 then "-" else ""
    let exp := (b >>> 23) &&& 0xFF
    let frac := b &&& 0x7FFFFF
    if exp == 0xFF then if frac == 0 then s!"({pfx}__builtin_inff())" else "(__builtin_nanf(\"\"))"
    else if exp == 0 && frac == 0 then s!"({pfx}0.0f)"
    else if exp == 0 then s!"({pfx}0x0.{hexDigits 6 (frac <<< 1)}p-126f)"
    else s!"({pfx}0x1.{hexDigits 6 (frac <<< 1)}p{(exp : Int) - 127}f)"

partial def emitExpr : Expr → String
  | .intLit .u128 v =>
    let n : Nat := (BitVec.ofInt 128 v).toNat
    s!"((((unsigned __int128){n >>> 64}ULL) << 64) | ((unsigned __int128){n &&& 0xFFFFFFFFFFFFFFFF}ULL))"
  | .intLit .i128 v =>
    if v ≥ 0 then
      let n : Nat := v.toNat
      s!"((__int128)((((unsigned __int128){n >>> 64}ULL) << 64) | ((unsigned __int128){n &&& 0xFFFFFFFFFFFFFFFF}ULL)))"
    else
      let m : Nat := (-v - 1).toNat
      s!"(-((__int128)((((unsigned __int128){m >>> 64}ULL) << 64) | ((unsigned __int128){m &&& 0xFFFFFFFFFFFFFFFF}ULL))) - 1)"
  | .intLit .u64 v => s!"({v}ULL)"
  | .intLit .i64 v => s!"({v}LL)"
  | .intLit .u32 v => s!"({v}U)"
  | .intLit _ v => s!"({v})"
  | .fltLit k bits => emitFloatLit k bits
  | .nullPtr t => s!"(({emitType (.ptr t)})0)"
  | .var name _ => name
  | .addrOfLocal name (.array _ _) => s!"(&({name}[0]))"
  | .addrOfLocal name _ => s!"(&{name})"
  | .addrOfGlobal sym _ => s!"(&{sym.name})"
  | .addrOfFn sym _ _ _ => sym.name
  | .strLit bs => "\"" ++ String.join (bs.map escapeByte) ++ "\""
  | .unary op a _ => s!"({emitUnOp op}({emitExpr a}))"
  | .binary op l r _ => s!"(({emitExpr l}) {emitBinOp op} ({emitExpr r}))"
  | .ptrAdd b _ i => s!"(({emitExpr b}) + ({emitExpr i}))"
  | .ptrDiff l r _ => s!"(({emitExpr l}) - ({emitExpr r}))"
  | .fieldAddr b _ f => s!"(&(({emitExpr b})->{f}))"
  | .cast t a => s!"(({emitType t})({emitExpr a}))"
  | .vaArg ap t => s!"__builtin_va_arg({emitExpr ap}, {emitType t})"

partial def emitDecl (ty : CTy) (name : String) : String :=
  match ty with
  | .array (.structTy "__va_list_tag") 1 => s!"__builtin_va_list {name}"
  | .array elem n => emitDecl elem s!"{name}[{n}]"
  | .fnPtr r ps v =>
    let pStr := if ps.isEmpty then "void" else String.intercalate ", " (ps.map emitType)
    let vStr := if v then ", ..." else ""
    s!"{emitType r} (*{name})({pStr}{vStr})"
  | t => s!"{emitType t} {name}"

partial def emitStmt (indent : String) : Stmt → String
  | .skip => s!"{indent};"
  | .seq s1 s2 => s!"{emitStmt indent s1}\n{emitStmt indent s2}"
  | .scope decls body =>
    let ds := String.join (decls.map fun d => s!"{indent}  {emitDecl d.ty d.name};\n")
    s!"{indent}\{\n{ds}{emitStmt (indent ++ "  ") body}\n{indent}}"
  | .setLocal name rhs => s!"{indent}{name} = {emitExpr rhs};"
  | .load dst addr _ => s!"{indent}{dst} = *({emitExpr addr});"
  | .store addr _ val => s!"{indent}*({emitExpr addr}) = {emitExpr val};"
  | .loadBitfield dst base _ f => s!"{indent}{dst} = ({emitExpr base})->{f};"
  | .storeBitfield base _ f val => s!"{indent}({emitExpr base})->{f} = {emitExpr val};"
  | .call none (.addrOfFn sym _ _ _) args =>
    s!"{indent}{sym.name}({String.intercalate ", " (args.map emitExpr)});"
  | .call none callee args =>
    s!"{indent}({emitExpr callee})({String.intercalate ", " (args.map emitExpr)});"
  | .call (some dst) (.addrOfFn sym _ _ _) args =>
    s!"{indent}{dst} = {sym.name}({String.intercalate ", " (args.map emitExpr)});"
  | .call (some dst) callee args =>
    s!"{indent}{dst} = ({emitExpr callee})({String.intercalate ", " (args.map emitExpr)});"
  | .ifElse c t .skip =>
    s!"{indent}if ({emitExpr c}) \{\n{emitStmt (indent ++ "  ") t}\n{indent}}"
  | .ifElse c t e =>
    s!"{indent}if ({emitExpr c}) \{\n{emitStmt (indent ++ "  ") t}\n{indent}} else \{\n{emitStmt (indent ++ "  ") e}\n{indent}}"
  | .switchStmt c cs =>
    let rec emitCases : Stmt → String
      | .switchCase k? b next =>
        let hdr := match k? with | some k => s!"{indent}case {k}:" | none => s!"{indent}default:"
        let cur := match b with | .skip => hdr | _ => s!"{hdr}\n{emitStmt (indent ++ "  ") b}"
        let rest := emitCases next
        if rest.isEmpty then cur else s!"{cur}\n{rest}"
      | .skip => ""
      | other => emitStmt (indent ++ "  ") other
    s!"{indent}switch ({emitExpr c}) \{\n{emitCases cs}\n{indent}}"
  | .switchCase k? b next =>
    let hdr := match k? with | some k => s!"{indent}case {k}:" | none => s!"{indent}default:"
    s!"{hdr}\n{emitStmt (indent ++ "  ") b}\n{emitStmt indent next}"
  | .whileLoop c b =>
    s!"{indent}while ({emitExpr c}) \{\n{emitStmt (indent ++ "  ") b}\n{indent}}"
  | .breakStmt => s!"{indent}break;"
  | .continueStmt => s!"{indent}continue;"
  | .gotoStmt lbl => s!"{indent}goto {lbl};"
  | .labelStmt lbl b => s!"{indent}{lbl}:\n{emitStmt indent b}"
  | .returnStmt none => s!"{indent}return;"
  | .returnStmt (some e) => s!"{indent}return {emitExpr e};"

def globalInitToList : GlobalInit → List GlobalInit
  | .nil => [] | .cons h t => h :: globalInitToList t | x => [x]

partial def emitGlobalInit : GlobalInit → String
  | .zero | .nil => "{0}"
  | .expr e => emitExpr e
  | .cons h t => "{" ++ String.intercalate ", " ((h :: globalInitToList t).map emitGlobalInit) ++ "}"
  | .unionField f v => s!"\{ .{f} = {emitGlobalInit v} }"

def emitGlobal (g : GlobalDef) : String :=
  let link := if g.sym.tu?.isSome then "static " else ""
  let qual := if g.isConst && !g.ty.isConst then "const " else ""
  let initStr := match g.init? with
    | none => ""
    | some (.zero) =>
      match g.ty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ => " = {0}"
      | _ => " = 0"
    | some gi => s!" = {emitGlobalInit gi}"
  s!"{link}{qual}{emitDecl g.ty g.sym.name}{initStr};"

def emitFn (f : FnDef) : String :=
  let link := if f.sym.tu?.isSome then "static " else ""
  let params :=
    if f.params.isEmpty then "void"
    else
      let base := String.intercalate ", " (f.params.map fun (n, t) => emitDecl t n)
      if f.variadic then s!"{base}, ..." else base
  let locals := String.join (f.locals.map fun d => s!"  {emitDecl d.ty d.name};\n")
  s!"{link}{emitType f.retTy} {f.sym.name}({params}) \{\n{locals}{emitStmt "  " f.body}\n}"

def emitLayoutAsserts (tu : TranslationUnit) : String :=
  let hasAnon (s : String) : Bool := (s.splitOn "__anon_").length > 1
  let recAsserts := tu.tags.flatMap fun r =>
    if hasAnon r.tag then []
    else
      let kw := if r.isUnion then "union" else "struct"
      let szA := s!"_Static_assert(sizeof({kw} {r.tag}) == {r.size}, \"size mismatch: {r.tag}\");"
      let alA := s!"_Static_assert(_Alignof({kw} {r.tag}) == {r.align}, \"align mismatch: {r.tag}\");"
      let fAs := r.fields.filterMap fun f =>
        if f.bitOffset?.isSome || hasAnon f.name then none
        else some s!"_Static_assert(__builtin_offsetof({kw} {r.tag}, {f.name}) == {f.offset}, \"offset mismatch: {r.tag}.{f.name}\");"
      szA :: alA :: fAs
  let cAsserts := tu.constAsserts.map fun (expr, val) =>
    s!"_Static_assert((long long)({expr}) == {val}LL, \"const mismatch: {expr}\");"
  String.intercalate "\n" (recAsserts ++ cAsserts)

def emitTU (tu : TranslationUnit) : String :=
  let incs := String.intercalate "\n" (tu.includes.map fun h => s!"#include {h}")
  let asserts := emitLayoutAsserts tu
  let globs := String.intercalate "\n" (tu.globals.map emitGlobal)
  let fns := String.intercalate "\n\n" (tu.fns.map emitFn)
  String.intercalate "\n\n" ([incs, asserts, globs, fns].filter (!·.isEmpty)) ++ "\n"

end EmitC

end Core
