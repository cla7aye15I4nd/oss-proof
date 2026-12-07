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
  | call (dst? : Option String) (callee : Expr) (args : List Expr)
  | ifElse (cond : Expr) (thenBr elseBr : Stmt)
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

structure GlobalDef where
  sym : SymRef
  ty : CTy
  isConst : Bool := false
  initBytes? : Option (List UInt8) := none
  deriving DecidableEq, Repr, Inhabited

structure FnProto where
  sym : SymRef
  retTy : CTy
  params : List CTy
  variadic : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Linked multi-TU Core-IR program. -/
structure Program where
  tags : TypeEnv := []
  globals : List GlobalDef := []
  fns : List FnDef := []
  extProtos : List FnProto := []
  deriving DecidableEq, Repr, Inhabited

def Program.findFn? (prog : Program) (sym : SymRef) : Option FnDef :=
  prog.fns.find? (·.sym == sym)

def Program.findProto? (prog : Program) (sym : SymRef) : Option (CTy × List CTy × Bool) :=
  match prog.findFn? sym with
  | some f => some (f.retTy, f.params.map (·.2), f.variadic)
  | none =>
    (prog.extProtos.find? (·.sym == sym)).map fun p => (p.retTy, p.params, p.variadic)

end Core
