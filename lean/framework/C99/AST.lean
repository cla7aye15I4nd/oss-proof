/-!
# C99 Core AST and LP64 Layout

Zlib-agnostic C99 abstract syntax tree targeting x86-64 LP64 (`char` = 1, `short` = 2,
`int` = 4, `long` = 8, pointers = 8). Both the operational semantics (`C99.Semantics`)
and the 1-to-1 C printer (`C99.EmitC`) operate directly on this single representation.
-/

namespace C99

/-- Fixed-width integer kinds on LP64. -/
inductive IntKind where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64
  deriving DecidableEq, Repr, Inhabited

namespace IntKind

def bits : IntKind → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

def bytes (k : IntKind) : Nat := k.bits / 8

def signed : IntKind → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

def align (k : IntKind) : Nat := k.bytes

def minVal (k : IntKind) : Int :=
  if k.signed then -(2 ^ (k.bits - 1) : Int) else 0

def maxVal (k : IntKind) : Int :=
  if k.signed then (2 ^ (k.bits - 1) : Int) - 1 else (2 ^ k.bits : Int) - 1

def inRange (k : IntKind) (v : Int) : Bool :=
  k.minVal ≤ v && v ≤ k.maxVal

def rank : IntKind → Nat
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 3
  | .i64 | .u64 => 4

/-- C99 §6.3.1.1 integer promotions (on LP64 all sub-int types fit in `int`). -/
def promote (k : IntKind) : IntKind :=
  if k.rank < 3 then .i32 else k

/-- C99 §6.3.1.8 usual arithmetic conversions after integer promotions. -/
def usualArith (a b : IntKind) : IntKind :=
  let a := a.promote
  let b := b.promote
  if a == b then a
  else if a.signed == b.signed then
    if a.rank ≥ b.rank then a else b
  else
    let (u, s) := if !a.signed then (a, b) else (b, a)
    if u.rank ≥ s.rank then u
    else if s.bits > u.bits then s
    else match s with
      | .i32 => .u32
      | .i64 => .u64
      | _ => u

def render : IntKind → String
  | .i8 => "char"
  | .u8 => "unsigned char"
  | .i16 => "short"
  | .u16 => "unsigned short"
  | .i32 => "int"
  | .u32 => "unsigned"
  | .i64 => "long"
  | .u64 => "unsigned long"

end IntKind

/-- `float`, `double`, `long double` (x86-64: 4, 8 and 16 bytes). -/
inductive FloatKind where
  | f32 | f64 | f80
  deriving DecidableEq, Repr, Inhabited

def FloatKind.bytes : FloatKind → Nat
  | .f32 => 4 | .f64 => 8 | .f80 => 16

/-- C99 types, preserving typedef and qualifier spelling for 1-to-1 emission. -/
inductive CTy where
  | void
  | int (k : IntKind)
  | const_ (to : CTy)
  | ptr (to : CTy)
  | array (elem : CTy) (len : Option Nat)
  | structTy (tag : String)
  | unionTy (tag : String)
  | anonStruct (fields : List (String × CTy))
  | anonUnion (fields : List (String × CTy))
  | enumTy (tag : String) (isUnsigned : Bool := true)
  | fnPtr (ret : CTy) (params : List CTy) (variadic : Bool := false)
  | vaList
  | typedef (name : String) (underlying : CTy)
  /-- A bit-field member `base name : width`. `shift` is 0 in a declaration; `fieldLayout?`
  sets it to the position of the field's first bit inside the byte it reports. -/
  | bitField (base : CTy) (width : Nat) (shift : Nat := 0)
  /-- `_Bool`. -/
  | bool
  /-- A floating-point type. -/
  | flt (k : FloatKind)
  /-- `to` with the alignment set by `__attribute__((aligned(n)))` on a typedef. -/
  | aligned (n : Nat) (to : CTy)
  /-- `_Atomic(to)`. -/
  | atomic (to : CTy)
  /-- `__int128` / `unsigned __int128`. Translated; no value model yet. -/
  | int128 (isSigned : Bool)
  /-- A GNU vector type, `elem __attribute__((vector_size(bytes)))`. Translated; no value model yet. -/
  | vector (elem : CTy) (bytes : Nat)
  deriving BEq, Inhabited

/-- Definition of a named struct, union, or enum tag in `TypeEnv`. -/
inductive TagDef where
  | structDef (fields : List (String × CTy)) (align : Nat := 1)
  | unionDef (fields : List (String × CTy)) (align : Nat := 1)
  | enumDef (items : List (String × Option Int)) (isUnsigned : Bool := true)
  deriving BEq, Inhabited

abbrev TypeEnv := List (String × TagDef)

namespace CTy

/-- Strip top-level `const` qualifiers and `typedef` aliases. -/
def unqual : CTy → CTy
  | .const_ t => t.unqual
  | .typedef _ t => t.unqual
  | t => t

def isConst : CTy → Bool
  | .const_ _ => true
  | .typedef _ t => t.isConst
  | _ => false

/-- True when the declared object (including multi-dimensional arrays of `const` elements) is read-only. -/
def isReadOnly : CTy → Bool
  | .const_ _ => true
  | .typedef _ t => t.isReadOnly
  | .array el _ => el.isReadOnly
  | _ => false

/-- Leaf `IntKind` of a scalar or (possibly multi-dimensional) integer array type. -/
def arrayLeafIntKind? : CTy → Option IntKind
  | .const_ t => t.arrayLeafIntKind?
  | .typedef _ t => t.arrayLeafIntKind?
  | .array el _ => el.arrayLeafIntKind?
  | .int k => some k
  | _ => none

/-- Total number of leaf elements in a statically-sized array type (`1` for non-arrays). -/
def flatElemCount : CTy → Nat
  | .const_ t => t.flatElemCount
  | .typedef _ t => t.flatElemCount
  | .array el (some n) => n * el.flatElemCount
  | .array _ none => 0
  | _ => 1

def stripConst : CTy → CTy
  | .const_ t => t.stripConst
  | .typedef n t => .typedef n t.stripConst
  | t => t

def isVoid (t : CTy) : Bool :=
  match t.unqual with | .void => true | _ => false

def isVaList (t : CTy) : Bool :=
  match t.unqual with | .vaList => true | _ => false

def isPtr (t : CTy) : Bool :=
  match t.unqual with
  | .ptr _ => true
  | _ => false

def isArray (t : CTy) : Bool :=
  match t.unqual with
  | .array _ _ => true
  | _ => false

def isIntLike (t : CTy) : Bool :=
  match t.unqual with
  | .int _ | .enumTy _ _ => true
  | _ => false

def intKind? (t : CTy) : Option IntKind :=
  match t.unqual with
  | .int k => some k
  | .enumTy _ isU => some (if isU then .u32 else .i32)
  | _ => none

def bitWidth? : CTy → Option Nat
  | .bitField _ w _ => some w
  | _ => none

/-- Array-to-pointer decay for expression typing. -/
def decay : CTy → CTy
  | .const_ t => t.decay
  | .typedef _ t => t.decay
  | .array elem _ => .ptr elem
  | t => t

end CTy

/-! ## LP64 Type Layout (`sizeof`, `alignof`, `offsetof`) -/

def alignUp (off align : Nat) : Nat :=
  if align ≤ 1 then off else ((off + align - 1) / align) * align

/-- The bit at which a struct member starts, given the bit `bo` after the members before it
(x86-64 SysV). An ordinary member (`none`) starts at the next byte aligned for it. A bit-field of
width `w` continues at `bo` unless it would then cross a boundary of its declared type (size `fsz`,
alignment `fa`); width 0 only aligns. -/
def memberBit (bo fsz fa : Nat) : Option Nat → Nat
  | some (w + 1) => if bo % (8 * fa) + (w + 1) ≤ 8 * fsz then bo else 8 * alignUp ((bo + 7) / 8) fa
  | _ => 8 * alignUp ((bo + 7) / 8) fa

mutual
def alignofAux (env : TypeEnv) : Nat → CTy → Nat
  | _, .void => 1
  | _, .int k => k.align
  | fuel, .const_ t => alignofAux env fuel t
  | _, .ptr _ => 8
  | fuel, .array elem _ => alignofAux env fuel elem
  | fuel, .anonStruct flds => alignofFields env fuel flds 1
  | fuel, .anonUnion flds => alignofFields env fuel flds 1
  | 0, .structTy _ => 1
  | n + 1, .structTy tag =>
    match env.lookup tag with
    | some (.structDef flds a) => alignofFields env n flds a
    | _ => 1
  | 0, .unionTy _ => 1
  | n + 1, .unionTy tag =>
    match env.lookup tag with
    | some (.unionDef flds a) => alignofFields env n flds a
    | _ => 1
  | _, .enumTy _ _ => 4
  | _, .fnPtr _ _ _ => 8
  | _, .vaList => 8
  | fuel, .typedef _ t => alignofAux env fuel t
  | fuel, .bitField t _ _ => alignofAux env fuel t
  | _, .bool => 1
  | _, .flt k => k.bytes
  | _, .aligned n _ => n
  | fuel, .atomic t => alignofAux env fuel t
  | _, .int128 _ => 16
  | _, .vector _ n => n

/-- An unnamed bit-field does not contribute to the alignment of its struct. -/
def alignofFields (env : TypeEnv) (fuel : Nat) : List (String × CTy) → Nat → Nat
  | [], acc => acc
  | (fname, fty) :: rest, acc => alignofFields env fuel rest
      (if fname == "" && fty.bitWidth?.isSome then acc else max acc (alignofAux env fuel fty))

def sizeofAux (env : TypeEnv) : Nat → CTy → Nat
  | _, .void => 0
  | _, .int k => k.bytes
  | fuel, .const_ t => sizeofAux env fuel t
  | _, .ptr _ => 8
  | fuel, .array elem (some n) => n * sizeofAux env fuel elem
  | _, .array _ none => 0
  | fuel, .anonStruct flds => sizeofStructFields env fuel 0 1 flds
  | fuel, .anonUnion flds => sizeofUnionFields env fuel 0 1 flds
  | 0, .structTy _ => 0
  | n + 1, .structTy tag =>
    match env.lookup tag with
    | some (.structDef flds a) => sizeofStructFields env n 0 a flds
    | _ => 0
  | 0, .unionTy _ => 0
  | n + 1, .unionTy tag =>
    match env.lookup tag with
    | some (.unionDef flds a) => sizeofUnionFields env n 0 a flds
    | _ => 0
  | _, .enumTy _ _ => 4
  | _, .fnPtr _ _ _ => 8
  | _, .vaList => 24
  | fuel, .typedef _ t => sizeofAux env fuel t
  | fuel, .bitField t _ _ => sizeofAux env fuel t
  | _, .bool => 1
  | _, .flt k => k.bytes
  | fuel, .aligned _ t => sizeofAux env fuel t
  | fuel, .atomic t => sizeofAux env fuel t
  | _, .int128 _ => 16
  | _, .vector _ n => n

/-- `bo` is the bit after the members laid out so far. -/
def sizeofStructFields (env : TypeEnv) (fuel bo align : Nat) : List (String × CTy) → Nat
  | [] => alignUp ((bo + 7) / 8) align
  | (fname, fty) :: rest =>
    let fa := max 1 (alignofAux env fuel fty)
    let fsz := sizeofAux env fuel fty
    let start := memberBit bo fsz fa fty.bitWidth?
    sizeofStructFields env fuel (start + fty.bitWidth?.getD (8 * fsz))
      (if fname == "" && fty.bitWidth?.isSome then align else max align fa) rest

def sizeofUnionFields (env : TypeEnv) (fuel sz align : Nat) : List (String × CTy) → Nat
  | [] => alignUp sz align
  | (fname, fty) :: rest =>
    let fsz := match fty.bitWidth? with | some w => (w + 7) / 8 | none => sizeofAux env fuel fty
    sizeofUnionFields env fuel (max sz fsz)
      (if fname == "" && fty.bitWidth?.isSome then align else max align (alignofAux env fuel fty)) rest
end

def alignofTy (env : TypeEnv) (ty : CTy) : Nat :=
  alignofAux env (env.length + 1) ty

def sizeofTy (env : TypeEnv) (ty : CTy) : Nat :=
  sizeofAux env (env.length + 1) ty

/-- `bo` is the bit after the members before the list. The result is the byte the member starts
in; a bit-field also gets the position of its first bit inside that byte. -/
private def findStructField (env : TypeEnv) (bo : Nat) (target : String) :
    List (String × CTy) → Option (Nat × CTy)
  | [] => none
  | (fname, fty) :: rest =>
    let fsz := sizeofTy env fty
    let start := memberBit bo fsz (max 1 (alignofTy env fty)) fty.bitWidth?
    if fname == target then
      some (start / 8, match fty with | .bitField t w _ => .bitField t w (start % 8) | t => t)
    else findStructField env (start + fty.bitWidth?.getD (8 * fsz)) target rest

private def findUnionField (target : String) : List (String × CTy) → Option (Nat × CTy)
  | [] => none
  | (fname, fty) :: rest =>
    if fname == target then some (0, fty) else findUnionField target rest

/-- Offset and field type for a member access on `ty`. -/
def fieldLayout? (env : TypeEnv) (ty : CTy) (field : String) : Option (Nat × CTy) :=
  match ty.unqual with
  | .anonStruct flds => findStructField env 0 field flds
  | .anonUnion flds => findUnionField field flds
  | .structTy tag =>
    match env.lookup tag with
    | some (.structDef flds _) => findStructField env 0 field flds
    | _ => none
  | .unionTy tag =>
    match env.lookup tag with
    | some (.unionDef flds _) => findUnionField field flds
    | _ => none
  | _ => none

/-- Offset and type of the member reached from `ty` by a path of member names. -/
def memberPath? (env : TypeEnv) (ty : CTy) : List String → Option (Nat × CTy)
  | [] => some (0, ty)
  | f :: rest => do
    let (o, t) ← fieldLayout? env ty f
    let (o', t') ← memberPath? env t rest
    return (o + o', t')

/-! ## Expressions, Initializers, Statements, and Translation Units -/

inductive LitRadix where | dec | hex | oct | char
  deriving DecidableEq, Repr, Inhabited

inductive LitSuffix where | none | U | L | UL | LL | ULL
  deriving DecidableEq, Repr, Inhabited

inductive UnOp where | neg | bitNot | logNot | plus
  deriving DecidableEq, Repr, Inhabited

inductive BinOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Inhabited

inductive AssignOp where
  | eq | addEq | subEq | mulEq | divEq | modEq | andEq | orEq | xorEq | shlEq | shrEq
  deriving DecidableEq, Repr, Inhabited

inductive IncDecOp where
  | preInc | preDec | postInc | postDec
  deriving DecidableEq, Repr, Inhabited

mutual
/-- C99 expressions. -/
inductive CExpr where
  | lit (val : Int) (ty : IntKind := .i32) (suffix : LitSuffix := .none) (radix : LitRadix := .dec)
      (sym? : Option String := none)
  | strLit (s : String)
  | var (name : String)
  | sizeOfTy (ty : CTy)
  | sizeOfExpr (e : CExpr)
  | unary (op : UnOp) (e : CExpr)
  | binary (op : BinOp) (l r : CExpr)
  | logAnd (l r : CExpr)
  | logOr (l r : CExpr)
  | cond (c t f : CExpr)
  | comma (l r : CExpr)
  | cast (ty : CTy) (e : CExpr)
  | deref (e : CExpr)
  | addrOf (e : CExpr)
  | index (base idx : CExpr)
  | member (base : CExpr) (field : String)
  | arrow (base : CExpr) (field : String)
  | assign (op : AssignOp) (lhs rhs : CExpr)
  | incDec (op : IncDecOp) (lhs : CExpr)
  | call (fn : CExpr) (args : List CExpr)
  | vaStart (ap lastParam : String)
  | vaEnd (ap : String)
  /-- `va_arg(ap, ty)`. -/
  | vaArg (ap : String) (ty : CTy)
  | paren (e : CExpr)
  /-- `(ty){ init }`: an unnamed object of type `ty`, initialised like a declaration. -/
  | compoundLit (ty : CTy) (init : InitVal)
  /-- GNU statement expression `({ ... })`; `body` is a `blockE` whose last statement is the value.
  The statements allowed inside are expressions, `ifE` and nested `blockE`. -/
  | stmtExpr (body : CExpr)
  /-- Inside a statement expression: a block `{ T1 x1 [= e1]; ...; s1; ...; }` with its
  declarations first. -/
  | blockE (decls : List (String × CTy × Option CExpr)) (stmts : List CExpr)
  /-- Inside a statement expression: the statement `if (c) t [else e]`. -/
  | ifE (c t : CExpr) (e : Option CExpr)
  /-- `__builtin_types_compatible_p(a, b)`. -/
  | typesCompat (a b : CTy)
  /-- Inside a statement expression: an inline-assembly statement (see `CStmt.asmStmt`). -/
  | asmE (template : String) (outs ins : List (String × CExpr)) (clobbers : List String)
  /-- A floating constant, as written in C (`1.5`, `1e-3f`, `0x1p-2`). -/
  | fltLit (text : String)
  /-- A string literal given by its bytes (without the final 0), for one that is not UTF-8 text. -/
  | bytesLit (bs : List UInt8)
  /-- `offsetof(ty, m1.m2...)`: the offset of a member, or of a member of a member. -/
  | offsetOf (ty : CTy) (path : List String)
  deriving BEq, Inhabited

/-- Declaration initializers, including a compact flattened scalar sequence for large numeric arrays. -/
inductive InitVal where
  | expr (e : CExpr)
  | list (xs : List InitVal)
  | intSeq (radix : LitRadix) (vals : Array Int)
  /-- `.name = v` inside a list: initialises the member `name`. -/
  | field (name : String) (v : InitVal)
  deriving BEq, Inhabited
end

structure VarDecl where
  name : String
  ty : CTy
  isStatic : Bool := false
  init? : Option InitVal := none
  deriving BEq, Inhabited

/-- C99 statements (including `switch` fallthrough, `goto`, and block-scoped `decl`). -/
inductive CStmt where
  | nop
  | expr (e : CExpr)
  | decl (d : VarDecl)
  | decls (ds : List VarDecl)
  | block (ss : List CStmt)
  | ifStmt (c : CExpr) (t : CStmt) (f? : Option CStmt)
  | whileStmt (c : CExpr) (body : CStmt)
  | doWhileStmt (body : CStmt) (c : CExpr)
  | forStmt (init? : Option CExpr) (cond? : Option CExpr) (step? : Option CExpr) (body : CStmt)
  | switchStmt (scrut : CExpr) (body : CStmt)
  | caseStmt (val : Int) (body : CStmt)
  | defaultStmt (body : CStmt)
  | breakStmt
  | continueStmt
  | returnStmt (val? : Option CExpr)
  | labelStmt (lbl : String) (body : CStmt)
  | gotoStmt (lbl : String)
  /-- GCC inline assembly `__asm__(template : outputs : inputs : clobbers)`; each operand is a
  constraint and a C expression. -/
  | asmStmt (template : String) (outs ins : List (String × CExpr)) (clobbers : List String)
  deriving BEq, Inhabited

inductive Linkage where
  | export_
  | hidden
  | static_
  | staticInline
  | extern_
  | externHidden
  | dllImport
  deriving DecidableEq, Repr, Inhabited

/-- Declarations that refer to storage defined in another translation unit or DLL. -/
def Linkage.isExternDecl (link : Linkage) : Bool :=
  link == .extern_ || link == .externHidden || link == .dllImport

structure Param where
  name : String
  ty : CTy
  deriving BEq, Inhabited

structure FnDef where
  linkage : Linkage := .export_
  retTy : CTy
  name : String
  params : List Param
  variadic : Bool := false
  body : CStmt
  deriving BEq, Inhabited

/-- Top-level items inside a C translation unit or header. -/
inductive TopItem where
  | includeSys (path : String)
  | includeLocal (path : String)
  | ppRaw (text : String)
  | typedefDecl (name : String) (ty : CTy)
  | fwdTag (isUnion : Bool := false) (tag : String)
  | tagDecl (isUnion : Bool := false) (tag? : Option String) (typedefName? : Option String)
      (fields : List (String × CTy)) (align : Nat := 1)
  | enumDecl (tag? : Option String) (typedefName? : Option String)
      (items : List (String × Option Int))
  | globalDecl (linkage : Linkage) (decl : VarDecl)
  | fnProto (linkage : Linkage) (retTy : CTy) (name : String)
      (params : List Param) (variadic : Bool := false)
  | fnDef (fn : FnDef)
  deriving BEq, Inhabited

structure TU where
  fileName : String
  items : List TopItem
  deriving BEq, Inhabited

/-- Extract tag definitions in declaration order. An enumeration with neither a tag nor a typedef
name still declares its constants: it is entered under the empty name. -/
def collectTagEnv (items : List TopItem) : TypeEnv :=
  items.filterMap fun
    | .tagDecl isUnion tag? td? flds al =>
      let defn := if isUnion then TagDef.unionDef flds al else TagDef.structDef flds al
      (tag?.orElse (fun _ => td?)).map (·, defn)
    | .enumDecl tag? td? items =>
      let isU := items.all fun (_, v?) => match v? with | some v => v ≥ 0 | none => true
      some ((tag?.orElse (fun _ => td?)).getD "", TagDef.enumDef items isU)
    | _ => none

end C99
