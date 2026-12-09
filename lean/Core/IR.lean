import Core.Types

/-!
# Explicit Core-IR (`Core.IR`)

Minimal, explicitly typed intermediate representation (CompCert Clight / Cerberus Core style):
- Pure expressions (`Expr`) have **no side effects** and **no implicit casts**;
- All memory loads, stores, allocations, function calls, and control flow are explicit `Stmt`s;
- Every symbol carries linkage scoping (`SymRef`), preventing multi-TU `static` collisions (M10);
- Every constant has its exact resolved Clang target value (preventing macro/value drift M1).
-/

namespace Core

inductive UnOp where
  | neg | bitNot | logNot
  deriving DecidableEq, Repr, Inhabited, BEq

inductive BinOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Side-effect-free Core-IR expression. -/
inductive Expr where
  | intLit (k : IntKind) (v : Int)
  | fltLit (k : FloatKind) (bits : UInt64)
  | nullPtr (elem : CTy)
  | var (name : String) (ty : CTy)
  | addrOfLocal (name : String) (ty : CTy)
  | addrOfGlobal (sym : SymRef) (ty : CTy)
  | addrOfFn (sym : SymRef) (ret : CTy) (params : List CTy) (variadic : Bool)
  | strLit (bytes : List UInt8)
  | unary (op : UnOp) (arg : Expr) (ty : CTy)
  | binary (op : BinOp) (lhs rhs : Expr) (ty : CTy)
  | ptrAdd (base : Expr) (elemTy : CTy) (idx : Expr)
  | ptrDiff (lhs rhs : Expr) (elemTy : CTy)
  | fieldAddr (base : Expr) (structTag : String) (field : String)
  | cast (target : CTy) (arg : Expr)
  | vaArg (ap : Expr) (ty : CTy)
  deriving DecidableEq, Repr, Inhabited

structure LocalDecl where
  name : String
  ty : CTy
  isAddressTaken : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Core-IR statement: all side effects, lexical scopes, and sequencing are explicit. -/
inductive Stmt where
  | skip
  | seq (s1 s2 : Stmt)
  | scope (decls : List LocalDecl) (body : Stmt)
  | setLocal (name : String) (rhs : Expr)
  | load (dst : String) (addr : Expr) (ty : CTy)
  | store (addr : Expr) (ty : CTy) (val : Expr)
  | loadBitfield (dst : String) (base : Expr) (structTag : String) (field : String)
  | storeBitfield (base : Expr) (structTag : String) (field : String) (val : Expr)
  | sealLocal (name : String)
  | call (dst? : Option String) (callee : Expr) (args : List Expr)
  | ifElse (cond : Expr) (thenBr elseBr : Stmt)
  | switchStmt (cond : Expr) (cases : Stmt)
  | switchCase (val? : Option Int) (body : Stmt) (next : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | breakStmt
  | continueStmt
  | gotoStmt (label : String)
  | labelStmt (label : String) (body : Stmt)
  | returnStmt (val? : Option Expr)
  deriving DecidableEq, Repr, Inhabited

structure FnDef where
  sym : SymRef
  retTy : CTy
  params : List (String × CTy)
  variadic : Bool := false
  locals : List LocalDecl := []
  body : Stmt
  deriving DecidableEq, Repr, Inhabited

inductive GlobalInit where
  | zero | expr (e : Expr) | nil | cons (hd tl : GlobalInit) | unionField (field : String) (val : GlobalInit)
  deriving DecidableEq, Repr, Inhabited

structure GlobalDef where
  sym : SymRef
  ty : CTy
  isConst : Bool := false
  initBytes? : Option (List UInt8) := none
  init? : Option GlobalInit := none
  deriving DecidableEq, Repr, Inhabited

structure FnProto where
  sym : SymRef
  retTy : CTy
  params : List CTy
  variadic : Bool := false
  deriving DecidableEq, Repr, Inhabited

def buildFnIndex (fns : List FnDef) : Std.TreeMap SymRef FnDef :=
  fns.foldl (fun m f => m.insertIfNew f.sym f) {}

/-- Linked multi-TU Core-IR program. -/
structure Program where
  tags : TypeEnv := {}
  globals : List GlobalDef := []
  fns : List FnDef := []
  fnIndex : Std.TreeMap SymRef FnDef := {}
  extProtos : List FnProto := []
  deriving Inhabited

def Program.findFn? (prog : Program) (sym : SymRef) : Option FnDef :=
  prog.fnIndex[sym]?

def Program.findProto? (prog : Program) (sym : SymRef) : Option (CTy × List CTy × Bool) :=
  match prog.findFn? sym with
  | some f => some (f.retTy, f.params.map (·.2), f.variadic)
  | none =>
    (prog.extProtos.find? (·.sym == sym)).map fun p => (p.retTy, p.params, p.variadic)

def collectExprStrs : Expr → List (List UInt8)
  | .strLit bs => [bs]
  | .unary _ a _ => collectExprStrs a
  | .binary _ l r _ => collectExprStrs l ++ collectExprStrs r
  | .ptrAdd b _ i => collectExprStrs b ++ collectExprStrs i
  | .ptrDiff l r _ => collectExprStrs l ++ collectExprStrs r
  | .fieldAddr b _ _ => collectExprStrs b
  | .cast _ a | .vaArg a _ => collectExprStrs a
  | _ => []

def collectGlobalInitStrs : GlobalInit → List (List UInt8)
  | .zero | .nil => []
  | .expr e => collectExprStrs e
  | .cons h t => collectGlobalInitStrs h ++ collectGlobalInitStrs t
  | .unionField _ v => collectGlobalInitStrs v

def collectStmtStrs : Stmt → List (List UInt8)
  | .skip | .breakStmt | .continueStmt | .gotoStmt _ | .sealLocal _ => []
  | .seq s1 s2 => collectStmtStrs s1 ++ collectStmtStrs s2
  | .scope _ b | .labelStmt _ b => collectStmtStrs b
  | .setLocal _ e => collectExprStrs e
  | .load _ a _ | .loadBitfield _ a _ _ => collectExprStrs a
  | .store a _ v | .storeBitfield a _ _ v => collectExprStrs a ++ collectExprStrs v
  | .call _ c args => collectExprStrs c ++ args.flatMap collectExprStrs
  | .ifElse c t e => collectExprStrs c ++ collectStmtStrs t ++ collectStmtStrs e
  | .switchStmt c cs => collectExprStrs c ++ collectStmtStrs cs
  | .switchCase _ b next => collectStmtStrs b ++ collectStmtStrs next
  | .whileLoop c b => collectExprStrs c ++ collectStmtStrs b
  | .returnStmt none => [] | .returnStmt (some e) => collectExprStrs e

def collectProgStrs (prog : Program) : List (List UInt8) :=
  prog.fns.flatMap (fun f => collectStmtStrs f.body) ++
  prog.globals.flatMap (fun g => match g.init? with | some gi => collectGlobalInitStrs gi | none => [])

/-- Standard C99 `<stdio.h>` stream globals initialized by crt0/libc prior to `main`. -/
def libcStdioGlobals : List GlobalDef :=
  let filePtrTy : CTy := .ptr (.structTy "_IO_FILE")
  [ { sym := ⟨none, "stdin"⟩, ty := filePtrTy, isConst := false }
  , { sym := ⟨none, "stdout"⟩, ty := filePtrTy, isConst := false }
  , { sym := ⟨none, "stderr"⟩, ty := filePtrTy, isConst := false } ]

def allInitGlobals (prog : Program) : List GlobalDef :=
  prog.globals ++ libcStdioGlobals.filter (fun g => !(prog.globals.any (fun p => p.sym == g.sym)))

end Core
