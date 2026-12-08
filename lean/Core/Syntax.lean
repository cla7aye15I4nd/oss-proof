import Lean
import Core.Types
import Core.IR
import Core.Contract
import Core.DSL

/-!
# Verus-Style Unified C DSL Syntax (`Core.Syntax`)

0 TCB surface syntax elaborating directly into `Core.TranslationUnit`, `Core.FnDef`,
and `Core.FnContract`. All grammar rules are `scoped` inside `namespace Core.DSL`
so C keywords (`true`, `false`, `requires`, `modifies`, `ensures`, `return`, ...)
never pollute Lean's global parser outside C translation units.
-/

namespace Core.DSL

open Lean Core

declare_syntax_cat c_ty
declare_syntax_cat c_spec_term
declare_syntax_cat c_spec_prop
declare_syntax_cat c_clause
declare_syntax_cat c_expr
declare_syntax_cat c_stmt
declare_syntax_cat c_param
declare_syntax_cat c_tu_item
declare_syntax_cat c_fn_decl

-- Types
scoped syntax "void" : c_ty
scoped syntax "bool" : c_ty
scoped syntax "char" : c_ty
scoped syntax "schar" : c_ty
scoped syntax "uchar" : c_ty
scoped syntax "short" : c_ty
scoped syntax "ushort" : c_ty
scoped syntax "int" : c_ty
scoped syntax "uint" : c_ty
scoped syntax "long" : c_ty
scoped syntax "ulong" : c_ty
scoped syntax "size_t" : c_ty
scoped syntax "float" : c_ty
scoped syntax "double" : c_ty
scoped syntax:70 "const" c_ty:70 : c_ty
scoped syntax "struct" ident : c_ty
scoped syntax "union" ident : c_ty
scoped syntax:60 c_ty:60 "*" : c_ty
scoped syntax:60 c_ty:60 "**" : c_ty
scoped syntax:55 c_ty:60 "(" "*" ")" "(" c_ty,* ")" : c_ty

-- Contract specification terms
scoped syntax ident : c_spec_term
scoped syntax num : c_spec_term
scoped syntax "-" num : c_spec_term
scoped syntax "NULL" : c_spec_term
scoped syntax "ret" : c_spec_term
scoped syntax "(" c_spec_term ")" : c_spec_term
scoped syntax:65 c_spec_term:65 "+" c_spec_term:66 : c_spec_term
scoped syntax:65 c_spec_term:65 "-" c_spec_term:66 : c_spec_term
scoped syntax:70 c_spec_term:70 "*" c_spec_term:71 : c_spec_term

-- Contract specification propositions
scoped syntax "true" : c_spec_prop
scoped syntax "false" : c_spec_prop
scoped syntax "(" c_spec_prop ")" : c_spec_prop
scoped syntax:40 "!" c_spec_prop:40 : c_spec_prop
scoped syntax:35 c_spec_prop:35 "&&" c_spec_prop:36 : c_spec_prop
scoped syntax:30 c_spec_prop:30 "||" c_spec_prop:31 : c_spec_prop
scoped syntax:25 c_spec_prop:26 "==>" c_spec_prop:25 : c_spec_prop
scoped syntax:50 c_spec_term:51 "==" c_spec_term:51 : c_spec_prop
scoped syntax:50 c_spec_term:51 "!=" c_spec_term:51 : c_spec_prop
scoped syntax:50 c_spec_term:51 "<" c_spec_term:51 : c_spec_prop
scoped syntax:50 c_spec_term:51 "<=" c_spec_term:51 : c_spec_prop
scoped syntax:50 c_spec_term:51 ">" c_spec_term:51 : c_spec_prop
scoped syntax:50 c_spec_term:51 ">=" c_spec_term:51 : c_spec_prop
scoped syntax "readable" "(" c_spec_term "," c_spec_term ")" : c_spec_prop
scoped syntax "writable" "(" c_spec_term "," c_spec_term ")" : c_spec_prop
scoped syntax "cstr" "(" c_spec_term ")" : c_spec_prop
scoped syntax "posix_argv" "(" c_spec_term "," c_spec_term ")" : c_spec_prop
scoped syntax ident "(" c_spec_term,* ")" : c_spec_prop

-- Clauses on `c_fn`
scoped syntax "requires" c_spec_prop ";" : c_clause
scoped syntax "modifies" c_spec_term,* ";" : c_clause
scoped syntax "ensures" c_spec_prop ";" : c_clause

-- Core-IR expressions in C syntax
scoped syntax num : c_expr
scoped syntax "-" num : c_expr
scoped syntax str : c_expr
scoped syntax "NULL" : c_expr
scoped syntax ident : c_expr
scoped syntax "(" c_expr ")" : c_expr
scoped syntax "(" c_ty ")" c_expr:75 : c_expr
scoped syntax "&" ident : c_expr
scoped syntax "fn_ptr" ident : c_expr
scoped syntax:75 "!" c_expr:75 : c_expr
scoped syntax:75 "~" c_expr:75 : c_expr
scoped syntax:75 "neg" c_expr:75 : c_expr
scoped syntax:70 c_expr:70 "*" c_expr:71 : c_expr
scoped syntax:70 c_expr:70 "/" c_expr:71 : c_expr
scoped syntax:70 c_expr:70 "%" c_expr:71 : c_expr
scoped syntax:65 c_expr:65 "+" c_expr:66 : c_expr
scoped syntax:65 c_expr:65 "-" c_expr:66 : c_expr
scoped syntax:60 c_expr:60 "<<" c_expr:61 : c_expr
scoped syntax:60 c_expr:60 ">>" c_expr:61 : c_expr
scoped syntax:55 c_expr:55 "<" c_expr:56 : c_expr
scoped syntax:55 c_expr:55 "<=" c_expr:56 : c_expr
scoped syntax:55 c_expr:55 ">" c_expr:56 : c_expr
scoped syntax:55 c_expr:55 ">=" c_expr:56 : c_expr
scoped syntax:50 c_expr:50 "==" c_expr:51 : c_expr
scoped syntax:50 c_expr:50 "!=" c_expr:51 : c_expr
scoped syntax:45 c_expr:45 "&" c_expr:46 : c_expr
scoped syntax:43 c_expr:43 "^" c_expr:44 : c_expr
scoped syntax:40 c_expr:40 "|" c_expr:41 : c_expr
scoped syntax "ptr_add" "(" c_expr "," c_ty "," c_expr ")" : c_expr
scoped syntax "ptr_diff" "(" c_expr "," c_expr "," c_ty ")" : c_expr
scoped syntax "field_addr" "(" c_expr "," ident "," ident ")" : c_expr

-- Core-IR statements in C syntax
scoped syntax ";" : c_stmt
scoped syntax "{" c_stmt* "}" : c_stmt
scoped syntax ident "=" c_expr ";" : c_stmt
scoped syntax ident "=" "*" "(" c_ty ")" c_expr ";" : c_stmt
scoped syntax "*" "(" c_ty ")" c_expr "=" c_expr ";" : c_stmt
scoped syntax ident "=" ident "(" c_expr,* ")" ";" : c_stmt
scoped syntax ident "(" c_expr,* ")" ";" : c_stmt
scoped syntax "if" "(" c_expr ")" c_stmt "else" c_stmt : c_stmt
scoped syntax "if" "(" c_expr ")" c_stmt : c_stmt
scoped syntax "while" "(" c_expr ")" c_stmt : c_stmt
scoped syntax "break" ";" : c_stmt
scoped syntax "continue" ";" : c_stmt
scoped syntax "goto" ident ";" : c_stmt
scoped syntax ident ":" c_stmt : c_stmt
scoped syntax "return" ";" : c_stmt
scoped syntax "return" c_expr ";" : c_stmt
scoped syntax c_ty ident ";" : c_stmt
scoped syntax c_ty ident "=" c_expr ";" : c_stmt
scoped syntax c_ty ident "=" ident "(" c_expr,* ")" ";" : c_stmt
scoped syntax c_ty ident "=" "*" "(" c_ty ")" c_expr ";" : c_stmt

-- Translation unit header/assert/extern items
scoped syntax "include" str : c_tu_item
scoped syntax "const_assert" str "==" num : c_tu_item
scoped syntax "const_assert" str "==" "-" num : c_tu_item
scoped syntax "extern" c_ty ident "(" c_ty,* ")" ";" : c_tu_item
scoped syntax "extern_va" c_ty ident "(" c_ty,* ")" ";" : c_tu_item

-- Function parameters & declarations
scoped syntax c_ty ident : c_param
scoped syntax "c_fn" ("static")? c_ty ident "(" c_param,* ")" c_clause* "{" c_stmt* "}" : c_fn_decl

-- Translation unit declaration command
scoped syntax "c_tu" ident str c_tu_item* "{" c_fn_decl* "}" : command

/-! ## Pure Elaborators (0 TCB) -/

private partial def elabCTy : TSyntax `c_ty → MacroM CTy
  | `(c_ty| void) => pure .void
  | `(c_ty| bool) => pure .bool
  | `(c_ty| char) => pure (.int .i8)
  | `(c_ty| schar) => pure (.int .i8)
  | `(c_ty| uchar) => pure (.int .u8)
  | `(c_ty| short) => pure (.int .i16)
  | `(c_ty| ushort) => pure (.int .u16)
  | `(c_ty| int) => pure (.int .i32)
  | `(c_ty| uint) => pure (.int .u32)
  | `(c_ty| long) => pure (.int .i64)
  | `(c_ty| ulong) => pure (.int .u64)
  | `(c_ty| size_t) => pure (.int .u64)
  | `(c_ty| float) => pure (.flt .f32)
  | `(c_ty| double) => pure (.flt .f64)
  | `(c_ty| const $t:c_ty) => return .const_ (← elabCTy t)
  | `(c_ty| struct $id:ident) => pure (.structTy id.getId.toString)
  | `(c_ty| union $id:ident) => pure (.unionTy id.getId.toString)
  | `(c_ty| $t:c_ty *) => return .ptr (← elabCTy t)
  | `(c_ty| $t:c_ty **) => return .ptr (.ptr (← elabCTy t))
  | `(c_ty| $r:c_ty (*)($ps:c_ty,*)) => do
    let rty ← elabCTy r
    let ptys ← ps.getElems.toList.mapM elabCTy
    let ptys := if ptys == [.void] then [] else ptys
    pure (.fnPtr rty ptys Bool.false)
  | stx => Macro.throwErrorAt stx s!"unsupported C type syntax: {stx}"

private def lookupParamIdx (params : List (String × CTy)) (name : String) : Option Nat :=
  let rec go (i : Nat) : List (String × CTy) → Option Nat
    | [] => none
    | (n, _) :: rest => if n == name then some i else go (i + 1) rest
  go 0 params

private partial def elabSpecTerm (params : List (String × CTy)) : TSyntax `c_spec_term → MacroM SpecTerm
  | `(c_spec_term| NULL) => pure .nullPtr
  | `(c_spec_term| ret) => pure .ret
  | `(c_spec_term| $n:num) => pure (.intLit (n.getNat : Int))
  | `(c_spec_term| - $n:num) => pure (.intLit (-(n.getNat : Int)))
  | `(c_spec_term| ($t:c_spec_term)) => elabSpecTerm params t
  | `(c_spec_term| $a:c_spec_term + $b:c_spec_term) =>
    return .add (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_term| $a:c_spec_term - $b:c_spec_term) =>
    return .sub (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_term| $a:c_spec_term * $b:c_spec_term) =>
    return .mul (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_term| $id:ident) => do
    let name := id.getId.toString
    match lookupParamIdx params name with
    | some idx => pure (.param idx name)
    | none => Macro.throwErrorAt id s!"unknown parameter `{name}` in contract clause"
  | stx => Macro.throwErrorAt stx s!"unsupported spec term: {stx}"

private partial def elabSpecProp (params : List (String × CTy)) : TSyntax `c_spec_prop → MacroM SpecProp
  | `(c_spec_prop| true) => pure .tt
  | `(c_spec_prop| false) => pure .ff
  | `(c_spec_prop| ($p:c_spec_prop)) => elabSpecProp params p
  | `(c_spec_prop| ! $p:c_spec_prop) => return .not (← elabSpecProp params p)
  | `(c_spec_prop| $a:c_spec_prop && $b:c_spec_prop) =>
    return .and (← elabSpecProp params a) (← elabSpecProp params b)
  | `(c_spec_prop| $a:c_spec_prop || $b:c_spec_prop) =>
    return .or (← elabSpecProp params a) (← elabSpecProp params b)
  | `(c_spec_prop| $a:c_spec_prop ==> $b:c_spec_prop) =>
    return .imp (← elabSpecProp params a) (← elabSpecProp params b)
  | `(c_spec_prop| $a:c_spec_term == $b:c_spec_term) =>
    return .eq (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| $a:c_spec_term != $b:c_spec_term) =>
    return .ne (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| $a:c_spec_term < $b:c_spec_term) =>
    return .lt (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| $a:c_spec_term <= $b:c_spec_term) =>
    return .le (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| $a:c_spec_term > $b:c_spec_term) =>
    return .gt (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| $a:c_spec_term >= $b:c_spec_term) =>
    return .ge (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| readable($p:c_spec_term, $n:c_spec_term)) =>
    return .readable (← elabSpecTerm params p) (← elabSpecTerm params n)
  | `(c_spec_prop| writable($p:c_spec_term, $n:c_spec_term)) =>
    return .writable (← elabSpecTerm params p) (← elabSpecTerm params n)
  | `(c_spec_prop| cstr($p:c_spec_term)) =>
    return .cstr (← elabSpecTerm params p)
  | `(c_spec_prop| posix_argv($a:c_spec_term, $b:c_spec_term)) =>
    return .posixArgv (← elabSpecTerm params a) (← elabSpecTerm params b)
  | `(c_spec_prop| $id:ident($_args:c_spec_term,*)) =>
    Macro.throwErrorAt id s!"unknown specification predicate `{id.getId.toString}`"
  | stx => Macro.throwErrorAt stx s!"unsupported spec proposition: {stx}"

private partial def elabExpr (varTys : List (String × CTy)) : TSyntax `c_expr → MacroM Expr
  | `(c_expr| $n:num) => pure (.intLit .i32 (n.getNat : Int))
  | `(c_expr| - $n:num) => pure (.intLit .i32 (-(n.getNat : Int)))
  | `(c_expr| $s:str) => pure (.strLit s.getString.toUTF8.data.toList)
  | `(c_expr| NULL) => pure (.nullPtr .void)
  | `(c_expr| $id:ident) =>
    let name := id.getId.toString
    pure (.var name ((varTys.lookup name).getD (.int .i32)))
  | `(c_expr| ($e:c_expr)) => elabExpr varTys e
  | `(c_expr| ($t:c_ty) $e:c_expr) => return .cast (← elabCTy t) (← elabExpr varTys e)
  | `(c_expr| & $id:ident) =>
    let name := id.getId.toString
    pure (.addrOfLocal name ((varTys.lookup name).getD (.int .i32)))
  | `(c_expr| fn_ptr $id:ident) =>
    pure (.addrOfFn ⟨none, id.getId.toString⟩ (.int .i32) [] Bool.false)
  | `(c_expr| ! $e:c_expr) => return .unary .logNot (← elabExpr varTys e) (.int .i32)
  | `(c_expr| ~ $e:c_expr) => return .unary .bitNot (← elabExpr varTys e) (.int .i32)
  | `(c_expr| neg $e:c_expr) => return .unary .neg (← elabExpr varTys e) (.int .i32)
  | `(c_expr| $a:c_expr * $b:c_expr) => return .binary .mul (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr / $b:c_expr) => return .binary .div (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr % $b:c_expr) => return .binary .mod (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr + $b:c_expr) => return .binary .add (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr - $b:c_expr) => return .binary .sub (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr << $b:c_expr) => return .binary .shl (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr >> $b:c_expr) => return .binary .shr (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr < $b:c_expr) => return .binary .lt (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr <= $b:c_expr) => return .binary .le (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr > $b:c_expr) => return .binary .gt (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr >= $b:c_expr) => return .binary .ge (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr == $b:c_expr) => return .binary .eq (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr != $b:c_expr) => return .binary .ne (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr & $b:c_expr) => return .binary .bitAnd (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr ^ $b:c_expr) => return .binary .bitXor (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| $a:c_expr | $b:c_expr) => return .binary .bitOr (← elabExpr varTys a) (← elabExpr varTys b) (.int .i32)
  | `(c_expr| ptr_add($b:c_expr, $t:c_ty, $i:c_expr)) =>
    return .ptrAdd (← elabExpr varTys b) (← elabCTy t) (← elabExpr varTys i)
  | `(c_expr| ptr_diff($a:c_expr, $b:c_expr, $t:c_ty)) =>
    return .ptrDiff (← elabExpr varTys a) (← elabExpr varTys b) (← elabCTy t)
  | `(c_expr| field_addr($b:c_expr, $tag:ident, $fld:ident)) =>
    return .fieldAddr (← elabExpr varTys b) tag.getId.toString fld.getId.toString
  | stx => Macro.throwErrorAt stx s!"unsupported C expression: {stx}"

private def resolveCallee (fnSigs : List (String × SymRef × CTy × List CTy × Bool)) (name : String) : Expr :=
  match fnSigs.find? (·.1 == name) with
  | some (_, sym, rty, ptys, va) => .addrOfFn sym rty ptys va
  | none => .addrOfFn ⟨none, name⟩ (.int .i32) [] Bool.false

mutual
  private partial def elabStmts (tuId : String) (fnSigs : List (String × SymRef × CTy × List CTy × Bool))
      (varTys : List (String × CTy)) (locals : List LocalDecl) :
      List (TSyntax `c_stmt) → MacroM (Stmt × List (String × CTy) × List LocalDecl)
    | [] => pure (.skip, varTys, locals)
    | s :: rest => do
      let (s1, vt1, loc1) ← elabStmt tuId fnSigs varTys locals s
      if rest.isEmpty then
        pure (s1, vt1, loc1)
      else
        let (s2, vt2, loc2) ← elabStmts tuId fnSigs vt1 loc1 rest
        pure (.seq s1 s2, vt2, loc2)

  private partial def elabStmt (tuId : String) (fnSigs : List (String × SymRef × CTy × List CTy × Bool))
      (varTys : List (String × CTy)) (locals : List LocalDecl) :
      TSyntax `c_stmt → MacroM (Stmt × List (String × CTy) × List LocalDecl)
    | `(c_stmt| ;) => pure (.skip, varTys, locals)
    | `(c_stmt| { $ss:c_stmt* }) => elabStmts tuId fnSigs varTys locals ss.toList
    | `(c_stmt| $t:c_ty $id:ident ;) => do
      let ty ← elabCTy t
      let name := id.getId.toString
      pure (.skip, (name, ty) :: varTys, locals ++ [{ name, ty }])
    | `(c_stmt| $t:c_ty $id:ident = $e:c_expr ;) => do
      let ty ← elabCTy t
      let name := id.getId.toString
      let rhs ← elabExpr varTys e
      pure (.setLocal name rhs, (name, ty) :: varTys, locals ++ [{ name, ty }])
    | `(c_stmt| $t:c_ty $id:ident = $fn:ident($args:c_expr,*) ;) => do
      let ty ← elabCTy t
      let name := id.getId.toString
      let es ← args.getElems.toList.mapM (elabExpr varTys)
      pure (.call (some name) (resolveCallee fnSigs fn.getId.toString) es, (name, ty) :: varTys, locals ++ [{ name, ty }])
    | `(c_stmt| $t:c_ty $id:ident = *($lt:c_ty) $addr:c_expr ;) => do
      let ty ← elabCTy t
      let loadTy ← elabCTy lt
      let name := id.getId.toString
      let a ← elabExpr varTys addr
      pure (.load name a loadTy, (name, ty) :: varTys, locals ++ [{ name, ty }])
    | `(c_stmt| $id:ident = $e:c_expr ;) => do
      let rhs ← elabExpr varTys e
      pure (.setLocal id.getId.toString rhs, varTys, locals)
    | `(c_stmt| $id:ident = *($t:c_ty) $addr:c_expr ;) => do
      let ty ← elabCTy t
      let a ← elabExpr varTys addr
      pure (.load id.getId.toString a ty, varTys, locals)
    | `(c_stmt| *($t:c_ty) $addr:c_expr = $v:c_expr ;) => do
      let ty ← elabCTy t
      let a ← elabExpr varTys addr
      let val ← elabExpr varTys v
      pure (.store a ty val, varTys, locals)
    | `(c_stmt| $dst:ident = $fn:ident($args:c_expr,*) ;) => do
      let es ← args.getElems.toList.mapM (elabExpr varTys)
      pure (.call (some dst.getId.toString) (resolveCallee fnSigs fn.getId.toString) es, varTys, locals)
    | `(c_stmt| $fn:ident($args:c_expr,*) ;) => do
      let es ← args.getElems.toList.mapM (elabExpr varTys)
      pure (.call none (resolveCallee fnSigs fn.getId.toString) es, varTys, locals)
    | `(c_stmt| if ($c:c_expr) $t:c_stmt else $e:c_stmt) => do
      let cond ← elabExpr varTys c
      let (tb, vt1, loc1) ← elabStmt tuId fnSigs varTys locals t
      let (eb, _, loc2) ← elabStmt tuId fnSigs vt1 loc1 e
      pure (.ifElse cond tb eb, varTys, loc2)
    | `(c_stmt| if ($c:c_expr) $t:c_stmt) => do
      let cond ← elabExpr varTys c
      let (tb, _, loc1) ← elabStmt tuId fnSigs varTys locals t
      pure (.ifElse cond tb .skip, varTys, loc1)
    | `(c_stmt| while ($c:c_expr) $b:c_stmt) => do
      let cond ← elabExpr varTys c
      let (body, _, loc1) ← elabStmt tuId fnSigs varTys locals b
      pure (.whileLoop cond body, varTys, loc1)
    | `(c_stmt| break ;) => pure (.breakStmt, varTys, locals)
    | `(c_stmt| continue ;) => pure (.continueStmt, varTys, locals)
    | `(c_stmt| goto $lbl:ident ;) => pure (.gotoStmt lbl.getId.toString, varTys, locals)
    | `(c_stmt| $lbl:ident : $b:c_stmt) => do
      let (body, vt1, loc1) ← elabStmt tuId fnSigs varTys locals b
      pure (.labelStmt lbl.getId.toString body, vt1, loc1)
    | `(c_stmt| return ;) => pure (.returnStmt none, varTys, locals)
    | `(c_stmt| return $e:c_expr ;) => do
      let v ← elabExpr varTys e
      pure (.returnStmt (some v), varTys, locals)
    | stx => Macro.throwErrorAt stx s!"unsupported C statement: {stx}"
end

/-! ## Quote Instances for Clean Macro Emission -/

private def quoteBool (b : Bool) : Term :=
  if b then mkIdent ``Bool.true else mkIdent ``Bool.false

private def quoteIntKind : IntKind → MacroM Term
  | .i8 => `(Core.IntKind.i8) | .u8 => `(Core.IntKind.u8)
  | .i16 => `(Core.IntKind.i16) | .u16 => `(Core.IntKind.u16)
  | .i32 => `(Core.IntKind.i32) | .u32 => `(Core.IntKind.u32)
  | .i64 => `(Core.IntKind.i64) | .u64 => `(Core.IntKind.u64)
  | .i128 => `(Core.IntKind.i128) | .u128 => `(Core.IntKind.u128)

private def quoteFloatKind : FloatKind → MacroM Term
  | .f32 => `(Core.FloatKind.f32) | .f64 => `(Core.FloatKind.f64)

private def quoteInt (v : Int) : MacroM Term :=
  if v ≥ 0 then
    let n := Syntax.mkNumLit (toString v.toNat)
    `(($n : Int))
  else
    let n := Syntax.mkNumLit (toString (-v).toNat)
    `((-($n : Int)))

private def quoteList {α : Type} (f : α → MacroM Term) (xs : List α) : MacroM Term := do
  let ts ← xs.toArray.mapM f
  `([$ts,*])

private partial def quoteCTy : CTy → MacroM Term
  | .void => `(Core.CTy.void)
  | .bool => `(Core.CTy.bool)
  | .int k => return ← `(Core.CTy.int $(← quoteIntKind k))
  | .flt k => return ← `(Core.CTy.flt $(← quoteFloatKind k))
  | .ptr t => return ← `(Core.CTy.ptr $(← quoteCTy t))
  | .fnPtr r ps v => do
    let rq ← quoteCTy r
    let pq ← quoteList quoteCTy ps
    `(Core.CTy.fnPtr $rq $pq $(quoteBool v))
  | .array t n => do
    let tq ← quoteCTy t
    let nq := Syntax.mkNumLit (toString n)
    `(Core.CTy.array $tq $nq)
  | .structTy s => `(Core.CTy.structTy $(Syntax.mkStrLit s))
  | .unionTy s => `(Core.CTy.unionTy $(Syntax.mkStrLit s))
  | .const_ t => return ← `(Core.CTy.const_ $(← quoteCTy t))

private def quoteSymRef (s : SymRef) : MacroM Term := do
  let nq := Syntax.mkStrLit s.name
  match s.tu? with
  | none => `(Core.SymRef.mk none $nq)
  | some t => `(Core.SymRef.mk (some $(Syntax.mkStrLit t)) $nq)

private partial def quoteSpecTerm : SpecTerm → MacroM Term
  | .param idx name =>
    `(Core.SpecTerm.param $(Syntax.mkNumLit (toString idx)) $(Syntax.mkStrLit name))
  | .ret => `(Core.SpecTerm.ret)
  | .intLit v => return ← `(Core.SpecTerm.intLit $(← quoteInt v))
  | .nullPtr => `(Core.SpecTerm.nullPtr)
  | .add a b => return ← `(Core.SpecTerm.add $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .sub a b => return ← `(Core.SpecTerm.sub $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .mul a b => return ← `(Core.SpecTerm.mul $(← quoteSpecTerm a) $(← quoteSpecTerm b))

private partial def quoteSpecProp : SpecProp → MacroM Term
  | .tt => `(Core.SpecProp.tt)
  | .ff => `(Core.SpecProp.ff)
  | .and a b => return ← `(Core.SpecProp.and $(← quoteSpecProp a) $(← quoteSpecProp b))
  | .or a b => return ← `(Core.SpecProp.or $(← quoteSpecProp a) $(← quoteSpecProp b))
  | .not a => return ← `(Core.SpecProp.not $(← quoteSpecProp a))
  | .imp a b => return ← `(Core.SpecProp.imp $(← quoteSpecProp a) $(← quoteSpecProp b))
  | .eq a b => return ← `(Core.SpecProp.eq $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .ne a b => return ← `(Core.SpecProp.ne $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .lt a b => return ← `(Core.SpecProp.lt $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .le a b => return ← `(Core.SpecProp.le $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .gt a b => return ← `(Core.SpecProp.gt $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .ge a b => return ← `(Core.SpecProp.ge $(← quoteSpecTerm a) $(← quoteSpecTerm b))
  | .readable p n => return ← `(Core.SpecProp.readable $(← quoteSpecTerm p) $(← quoteSpecTerm n))
  | .writable p n => return ← `(Core.SpecProp.writable $(← quoteSpecTerm p) $(← quoteSpecTerm n))
  | .cstr p => return ← `(Core.SpecProp.cstr $(← quoteSpecTerm p))
  | .posixArgv a b => return ← `(Core.SpecProp.posixArgv $(← quoteSpecTerm a) $(← quoteSpecTerm b))

private def quoteUnOp : UnOp → MacroM Term
  | .neg => `(Core.UnOp.neg) | .bitNot => `(Core.UnOp.bitNot) | .logNot => `(Core.UnOp.logNot)

private def quoteBinOp : BinOp → MacroM Term
  | .add => `(Core.BinOp.add) | .sub => `(Core.BinOp.sub) | .mul => `(Core.BinOp.mul)
  | .div => `(Core.BinOp.div) | .mod => `(Core.BinOp.mod)
  | .bitAnd => `(Core.BinOp.bitAnd) | .bitOr => `(Core.BinOp.bitOr) | .bitXor => `(Core.BinOp.bitXor)
  | .shl => `(Core.BinOp.shl) | .shr => `(Core.BinOp.shr)
  | .eq => `(Core.BinOp.eq) | .ne => `(Core.BinOp.ne) | .lt => `(Core.BinOp.lt)
  | .le => `(Core.BinOp.le) | .gt => `(Core.BinOp.gt) | .ge => `(Core.BinOp.ge)

private partial def quoteExpr : Expr → MacroM Term
  | .intLit k v => return ← `(Core.Expr.intLit $(← quoteIntKind k) $(← quoteInt v))
  | .fltLit k b => return ← `(Core.Expr.fltLit $(← quoteFloatKind k) $(Syntax.mkNumLit (toString b.toNat)))
  | .nullPtr t => return ← `(Core.Expr.nullPtr $(← quoteCTy t))
  | .var n t => return ← `(Core.Expr.var $(Syntax.mkStrLit n) $(← quoteCTy t))
  | .addrOfLocal n t => return ← `(Core.Expr.addrOfLocal $(Syntax.mkStrLit n) $(← quoteCTy t))
  | .addrOfGlobal s t => return ← `(Core.Expr.addrOfGlobal $(← quoteSymRef s) $(← quoteCTy t))
  | .addrOfFn s r ps v => do
    `(Core.Expr.addrOfFn $(← quoteSymRef s) $(← quoteCTy r) $(← quoteList quoteCTy ps) $(quoteBool v))
  | .strLit bs => do
    let bq ← quoteList (fun (b : UInt8) => `(($(Syntax.mkNumLit (toString b.toNat)) : UInt8))) bs
    `(Core.Expr.strLit $bq)
  | .unary op a t => return ← `(Core.Expr.unary $(← quoteUnOp op) $(← quoteExpr a) $(← quoteCTy t))
  | .binary op l r t => return ← `(Core.Expr.binary $(← quoteBinOp op) $(← quoteExpr l) $(← quoteExpr r) $(← quoteCTy t))
  | .ptrAdd b t i => return ← `(Core.Expr.ptrAdd $(← quoteExpr b) $(← quoteCTy t) $(← quoteExpr i))
  | .ptrDiff l r t => return ← `(Core.Expr.ptrDiff $(← quoteExpr l) $(← quoteExpr r) $(← quoteCTy t))
  | .fieldAddr b tag fld =>
    return ← `(Core.Expr.fieldAddr $(← quoteExpr b) $(Syntax.mkStrLit tag) $(Syntax.mkStrLit fld))
  | .cast t a => return ← `(Core.Expr.cast $(← quoteCTy t) $(← quoteExpr a))
  | .vaArg ap t => return ← `(Core.Expr.vaArg $(← quoteExpr ap) $(← quoteCTy t))

private def quoteLocalDecl (d : LocalDecl) : MacroM Term := do
  `(Core.LocalDecl.mk $(Syntax.mkStrLit d.name) $(← quoteCTy d.ty) $(quoteBool d.isAddressTaken))

private partial def quoteStmt : Stmt → MacroM Term
  | .skip => `(Core.Stmt.skip)
  | .seq s1 s2 => return ← `(Core.Stmt.seq $(← quoteStmt s1) $(← quoteStmt s2))
  | .scope ds b => return ← `(Core.Stmt.scope $(← quoteList quoteLocalDecl ds) $(← quoteStmt b))
  | .setLocal n e => return ← `(Core.Stmt.setLocal $(Syntax.mkStrLit n) $(← quoteExpr e))
  | .load d a t => return ← `(Core.Stmt.load $(Syntax.mkStrLit d) $(← quoteExpr a) $(← quoteCTy t))
  | .store a t v => return ← `(Core.Stmt.store $(← quoteExpr a) $(← quoteCTy t) $(← quoteExpr v))
  | .loadBitfield d b tag f => return ← `(Core.Stmt.loadBitfield $(Syntax.mkStrLit d) $(← quoteExpr b) $(Syntax.mkStrLit tag) $(Syntax.mkStrLit f))
  | .storeBitfield b tag f v => return ← `(Core.Stmt.storeBitfield $(← quoteExpr b) $(Syntax.mkStrLit tag) $(Syntax.mkStrLit f) $(← quoteExpr v))
  | .call d? c args => do
    let dq ← match d? with | none => `(none) | some d => `(some $(Syntax.mkStrLit d))
    `(Core.Stmt.call $dq $(← quoteExpr c) $(← quoteList quoteExpr args))
  | .ifElse c t e => return ← `(Core.Stmt.ifElse $(← quoteExpr c) $(← quoteStmt t) $(← quoteStmt e))
  | .switchStmt c cs => return ← `(Core.Stmt.switchStmt $(← quoteExpr c) $(← quoteStmt cs))
  | .switchCase k? b next => do
    let kq ← match k? with | none => `(none) | some k => `(some $(← quoteInt k))
    `(Core.Stmt.switchCase $kq $(← quoteStmt b) $(← quoteStmt next))
  | .whileLoop c b => return ← `(Core.Stmt.whileLoop $(← quoteExpr c) $(← quoteStmt b))
  | .breakStmt => `(Core.Stmt.breakStmt)
  | .continueStmt => `(Core.Stmt.continueStmt)
  | .gotoStmt l => `(Core.Stmt.gotoStmt $(Syntax.mkStrLit l))
  | .labelStmt l b => return ← `(Core.Stmt.labelStmt $(Syntax.mkStrLit l) $(← quoteStmt b))
  | .returnStmt v? => do
    let vq ← match v? with | none => `(none) | some e => `(some $(← quoteExpr e))
    `(Core.Stmt.returnStmt $vq)

private def quoteFnDef (f : FnDef) : MacroM Term := do
  let ps ← quoteList (fun (n, t) => return ← `(($(Syntax.mkStrLit n), $(← quoteCTy t)))) f.params
  let ls ← quoteList quoteLocalDecl f.locals
  `(Core.FnDef.mk $(← quoteSymRef f.sym) $(← quoteCTy f.retTy) $ps $(quoteBool f.variadic) $ls $(← quoteStmt f.body))

private def quoteFnContract (c : FnContract) : MacroM Term := do
  let pns ← quoteList (fun s => pure (Syntax.mkStrLit s)) c.paramNames
  let pts ← quoteList quoteCTy c.paramTys
  let mods ← quoteList quoteSpecTerm c.modifies
  `(Core.FnContract.mk $(← quoteSymRef c.fnSym) $pns $pts $(← quoteCTy c.retTy)
      $(← quoteSpecProp c.pre) $mods $(← quoteSpecProp c.post))

private def quoteFnProto (p : FnProto) : MacroM Term := do
  `(Core.FnProto.mk $(← quoteSymRef p.sym) $(← quoteCTy p.retTy) $(← quoteList quoteCTy p.params) $(quoteBool p.variadic))

private def quoteConstAssert (ca : String × Int) : MacroM Term := do
  `(($(Syntax.mkStrLit ca.1), $(← quoteInt ca.2)))

private def elabParam : TSyntax `c_param → MacroM (String × CTy)
  | `(c_param| $t:c_ty $id:ident) => return (id.getId.toString, ← elabCTy t)
  | stx => Macro.throwErrorAt stx "invalid parameter"

private inductive TuItemRes where
  | inc (h : String)
  | constAssert (e : String) (v : Int)
  | extProto (p : FnProto)

private def elabTuItem : TSyntax `c_tu_item → MacroM TuItemRes
  | `(c_tu_item| include $s:str) => pure (.inc s.getString)
  | `(c_tu_item| const_assert $e:str == $n:num) => pure (.constAssert e.getString (n.getNat : Int))
  | `(c_tu_item| const_assert $e:str == - $n:num) => pure (.constAssert e.getString (-(n.getNat : Int)))
  | `(c_tu_item| extern $rty:c_ty $name:ident ($ps:c_ty,*) ;) => do
    let r ← elabCTy rty
    let pts ← ps.getElems.toList.mapM elabCTy
    let pts := if pts == [.void] then [] else pts
    pure (.extProto { sym := ⟨none, name.getId.toString⟩, retTy := r, params := pts, variadic := Bool.false })
  | `(c_tu_item| extern_va $rty:c_ty $name:ident ($ps:c_ty,*) ;) => do
    let r ← elabCTy rty
    let pts ← ps.getElems.toList.mapM elabCTy
    pure (.extProto { sym := ⟨none, name.getId.toString⟩, retTy := r, params := pts, variadic := Bool.true })
  | stx => Macro.throwErrorAt stx "invalid c_tu item"

private def extractFnSig (tuId : String) : TSyntax `c_fn_decl → MacroM (String × SymRef × CTy × List CTy × Bool)
  | `(c_fn_decl| c_fn $[static%$st?]? $rty:c_ty $name:ident ($ps:c_param,*) $_cls:c_clause* { $_ss:c_stmt* }) => do
    let retTy ← elabCTy rty
    let params ← ps.getElems.toList.mapM elabParam
    let fnName := name.getId.toString
    let sym : SymRef := ⟨if st?.isSome then some tuId else none, fnName⟩
    pure (fnName, sym, retTy, params.map (·.2), Bool.false)
  | stx => Macro.throwErrorAt stx "invalid c_fn declaration"

private def elabFnDecl (tuId : String) (fnSigs : List (String × SymRef × CTy × List CTy × Bool)) :
    TSyntax `c_fn_decl → MacroM (FnDef × Option FnContract)
  | `(c_fn_decl| c_fn $[static%$st?]? $rty:c_ty $name:ident ($ps:c_param,*) $cls:c_clause* { $ss:c_stmt* }) => do
    let retTy ← elabCTy rty
    let params ← ps.getElems.toList.mapM elabParam
    let fnName := name.getId.toString
    let sym : SymRef := ⟨if st?.isSome then some tuId else none, fnName⟩
    let (body, _, locals) ← elabStmts tuId fnSigs params [] ss.toList
    let fnDef : FnDef := { sym, retTy, params, locals, body }
    if cls.isEmpty then
      pure (fnDef, none)
    else
      let mut pre : SpecProp := .tt
      let mut mods : List SpecTerm := []
      let mut post : SpecProp := .tt
      for cl in cls do
        match cl with
        | `(c_clause| requires $p:c_spec_prop ;) =>
          let p' ← elabSpecProp params p
          pre := if pre == .tt then p' else .and pre p'
        | `(c_clause| modifies $ts:c_spec_term,* ;) =>
          let ms ← ts.getElems.toList.mapM (elabSpecTerm params)
          mods := mods ++ ms
        | `(c_clause| ensures $p:c_spec_prop ;) =>
          let p' ← elabSpecProp params p
          post := if post == .tt then p' else .and post p'
        | s => Macro.throwErrorAt s "invalid contract clause"
      let contract : FnContract :=
        FnContract.mk sym (params.map (·.1)) (params.map (·.2)) retTy pre mods post
      pure (fnDef, some contract)
  | stx => Macro.throwErrorAt stx "invalid c_fn declaration"

macro_rules
  | `(c_tu $tuIdent:ident $cFile:str $items:c_tu_item* { $fns:c_fn_decl* }) => do
    let tuId := cFile.getString
    let parsedItems ← items.toList.mapM elabTuItem
    let mut incs : List String := []
    let mut cAsserts : List (String × Int) := []
    let mut protos : List FnProto := []
    for it in parsedItems do
      match it with
      | .inc h => incs := incs ++ [h]
      | .constAssert e v => cAsserts := cAsserts ++ [(e, v)]
      | .extProto p => protos := protos ++ [p]
    let localSigs ← fns.toList.mapM (extractFnSig tuId)
    let protoSigs := protos.map fun p => (p.sym.name, p.sym, p.retTy, p.params, p.variadic)
    let fnSigs := localSigs ++ protoSigs
    let pairs ← fns.toList.mapM (elabFnDecl tuId fnSigs)
    let fnDefs := pairs.map (·.1)
    let contracts := pairs.filterMap (·.2)
    let incsQ ← quoteList (fun s => pure (Syntax.mkStrLit s)) incs
    let caQ ← quoteList quoteConstAssert cAsserts
    let protosQ ← quoteList quoteFnProto protos
    let fnsQ ← quoteList quoteFnDef fnDefs
    let csQ ← quoteList quoteFnContract contracts
    `(def $tuIdent : Core.TranslationUnit :=
        { tuId := $cFile, cFile := $cFile, includes := $incsQ,
          fns := $fnsQ, extProtos := $protosQ, contracts := $csQ, constAsserts := $caQ })

end Core.DSL
