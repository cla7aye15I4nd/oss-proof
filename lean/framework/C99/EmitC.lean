import C99.Semantics

/-!
# Pure 1-to-1 Structural C99 Pretty-Printer (`C99.EmitC`)

Translates `C99.AST` translation units directly into standard C99 text.
100% zlib-agnostic with zero metaprogramming or proof-state inspection.
-/

namespace C99.EmitC

open Machine

private def indentStr (n : Nat) : String :=
  String.ofList (List.replicate (n * 2) ' ')

private def oct3 (b : UInt8) : String :=
  "\\" ++ String.ofList ((Nat.toDigits 8 b.toNat).leftpad 3 '0')

private def escapeByte (inStr : Bool) (b : UInt8) : String :=
  match b with
  | 0 => if inStr then "\\000" else "\\0"
  | 9 => "\\t"
  | 10 => "\\n"
  | 13 => "\\r"
  | 34 => if inStr then "\\\"" else "\""
  | 39 => if inStr then "'" else "\\'"
  | 92 => "\\\\"
  | _ =>
    if 32 ≤ b.toNat && b.toNat ≤ 126 then
      String.singleton (Char.ofNat b.toNat)
    else oct3 b

/-- Fixed-width octal escapes keep adjacent digits separate. Splitting adjacent
question marks also preserves their bytes during C99 trigraph replacement. -/
private def emitStringBytes (bytes : List UInt8) : String :=
  let body := (String.join (bytes.map (escapeByte true))).replace "??" "?\\077"
  s!"\"{body}\""

def emitStrLit (s : String) : String := emitStringBytes s.toUTF8.toList

def emitSuffix : LitSuffix → String
  | .none => "" | .U => "U" | .L => "L" | .UL => "UL" | .LL => "LL" | .ULL => "ULL"

def emitIntLit (v : Int) (_k : IntKind) (suf : LitSuffix) (rad : LitRadix) (sym? : Option String := none) :
    String :=
  match sym? with
  | some sym => sym
  | none =>
    let s := emitSuffix suf
    match rad with
    | .char =>
      let b := UInt8.ofNat (v.toNat % 256)
      s!"'{escapeByte false b}'"
    | .hex | .oct =>
      let (base, radixPrefix) := if rad == .hex then (16, "0x") else (8, "0")
      let digits := String.ofList (Nat.toDigits base v.natAbs)
      (if v < 0 then "-" else "") ++ radixPrefix ++ digits ++ s
    | .dec => s!"{v}{s}"

private def parameterList (params : List String) (variadic : Bool) : String :=
  if params.isEmpty then (if variadic then "" else "void")
  else ", ".intercalate params ++ (if variadic then ", ..." else "")

mutual
partial def emitDecl (name : String) (ty : CTy) : String :=
  match ty with
  | .bitField base w _ => s!"{emitDeclarator name false base} : {w}"
  | _ => emitDeclarator name false ty

partial def emitDeclarator (inner : String) (isPtrInner : Bool) (ty : CTy) : String :=
  let suffix := if inner.isEmpty then "" else " " ++ inner
  let aggregate (keyword : String) (fields : List (String × CTy)) :=
    let members := fields.map fun (name, ty) => emitDecl name ty ++ ";"
    s!"{keyword} \{ {" ".intercalate members} }" ++ suffix
  match ty with
  | .void => "void" ++ suffix
  | .typedef "volatile" t@(.ptr _) => emitDeclarator ("volatile" ++ suffix) isPtrInner t
  | .typedef "volatile" t => "volatile " ++ emitDeclarator inner isPtrInner t
  | .typedef "restrict" t => emitDeclarator ("restrict" ++ suffix) isPtrInner t
  | .typedef "__c_fn_type" t => (emitDeclarator "\x01" false t).replace "(*\x01)" inner
  | .bitField base _ _ => emitDeclarator inner isPtrInner base
  | .bool => "_Bool" ++ suffix
  | .flt k => (match k with | .f32 => "float" | .f64 => "double" | .f80 => "long double") ++ suffix
  | .aligned n t => s!"__attribute__((aligned({n}))) " ++ emitDeclarator inner isPtrInner t
  | .atomic t => s!"_Atomic({emitDeclarator "" false t})" ++ suffix
  | .int128 s => (if s then "__int128" else "unsigned __int128") ++ suffix
  | .vector t n => s!"__attribute__((vector_size({n}))) " ++ emitDeclarator inner isPtrInner t
  | .int k => k.render ++ suffix
  | .typedef n _ => n ++ suffix
  | .structTy tag => s!"struct {tag}" ++ suffix
  | .unionTy tag => s!"union {tag}" ++ suffix
  | .enumTy tag _ => s!"enum {tag}" ++ suffix
  | .vaList => "va_list" ++ suffix
  | .anonStruct fields => aggregate "struct" fields
  | .anonUnion fields => aggregate "union" fields
  | .const_ t@(.ptr _) | .const_ t@(.fnPtr ..) => emitDeclarator ("const" ++ suffix) isPtrInner t
  | .const_ (.array el len?) =>
    emitDeclarator inner isPtrInner (.array (.const_ el) len?)
  | .const_ t => "const " ++ emitDeclarator inner isPtrInner t
  | .ptr to => emitDeclarator ("*" ++ inner) true to
  | .array el len? =>
    let base := if isPtrInner then s!"({inner})" else inner
    let suf := match len? with | some n => s!"[{n}]" | none => "[]"
    emitDeclarator (base ++ suf) false el
  | .fnPtr ret params variadic =>
    let params := parameterList (params.map (emitDecl "")) variadic
    emitDeclarator s!"(*{inner})({params})" false ret
end

def emitUnOp : UnOp → String
  | .neg => "-" | .bitNot => "~" | .logNot => "!" | .plus => "+"

def emitBinOp : BinOp → String × Nat
  | .mul => ("*", 13) | .div => ("/", 13) | .mod => ("%", 13)
  | .add => ("+", 12) | .sub => ("-", 12)
  | .shl => ("<<", 11) | .shr => (">>", 11)
  | .lt => ("<", 10) | .le => ("<=", 10) | .gt => (">", 10) | .ge => (">=", 10)
  | .eq => ("==", 9) | .ne => ("!=", 9)
  | .bitAnd => ("&", 8) | .bitXor => ("^", 7) | .bitOr => ("|", 6)

def emitAssignOp : AssignOp → String
  | .eq => "=" | .addEq => "+=" | .subEq => "-=" | .mulEq => "*=" | .divEq => "/="
  | .modEq => "%=" | .andEq => "&=" | .orEq => "|=" | .xorEq => "^=" | .shlEq => "<<=" | .shrEq => ">>="

def exprPrec : CExpr → Nat
  | .comma _ _ => 1
  | .assign _ _ _ => 2
  | .cond _ _ _ => 3
  | .logOr _ _ => 4
  | .logAnd _ _ => 5
  | .binary op _ _ => (emitBinOp op).2
  | .cast _ _ | .unary _ _ | .deref _ | .addrOf _ | .sizeOfTy _ | .sizeOfExpr _ => 14
  | .incDec .preInc _ | .incDec .preDec _ => 14
  | _ => 15

private def splitRows (stride : Nat) (xs : List α) : List (List α) :=
  if h : stride > 0 ∧ !xs.isEmpty then
    have : (xs.drop stride).length < xs.length := by
      cases xs with | nil => simp at h | cons _ _ => simp; omega
    xs.take stride :: splitRows stride (xs.drop stride)
  else []
termination_by xs.length

private def chunkLines (ind : String) (items : List String) (perLine : Nat := 8) : String :=
  let rows := splitRows (max 1 perLine) items
  String.intercalate ",\n" (rows.map fun row => ind ++ String.intercalate ", " row)

private def fmtArrayInt (k : IntKind) (rad : LitRadix) (v : Int) : String :=
  let suf := match k, rad with
    | .u64, _ => LitSuffix.ULL
    | .i64, _ => LitSuffix.LL
    | .u32, .hex => LitSuffix.U
    | .u32, _ => if v ≥ 2147483648 then LitSuffix.U else LitSuffix.none
    | _, _ => LitSuffix.none
  emitIntLit v k suf rad

partial def emitIntSeq (ind : Nat) (k : IntKind) (rad : LitRadix) : CTy → List Int → String
  | .const_ t, vs => emitIntSeq ind k rad t vs
  | .typedef _ t, vs => emitIntSeq ind k rad t vs
  | .array el _, vs =>
    if el.isArray then
      let stride := max 1 el.flatElemCount
      let rows := splitRows stride vs
      let rowStrs := rows.map fun r => indentStr (ind + 1) ++ emitIntSeq (ind + 1) k rad el r
      "{\n" ++ String.intercalate ",\n" rowStrs ++ "\n" ++ indentStr ind ++ "}"
    else
      if vs.isEmpty then "{ 0 }"
      else
        let items := vs.map (fmtArrayInt k rad)
        "{\n" ++ chunkLines (indentStr (ind + 1)) items ++ "\n" ++ indentStr ind ++ "}"
  | _, _ => "{ 0 }"

private def stripParen : CExpr → CExpr
  | .paren e => stripParen e | e => e

private def isNullPtrLit (e : CExpr) : Bool :=
  match stripParen e with
  | .cast (.ptr .void) inner => match stripParen inner with | .lit 0 .. => true | _ => false
  | _ => false

private def mayBeAddrOrArray (e : CExpr) : Bool :=
  match stripParen e with
  | .addrOf _ | .var _ | .member .. | .arrow .. | .index .. => true | _ => false

private def isCmpOp : BinOp → Bool
  | .lt | .le | .gt | .ge | .eq | .ne => true | _ => false

/-- Whether a pure constant expression contains a wide limit literal. -/
private def constantLimit : CExpr → Option Bool
  | .lit v _ suf _ _ => some ((suf == .L || suf == .UL || suf == .LL || suf == .ULL) &&
      (v ≥ 9223372036854775807 || v ≤ -9223372036854775807))
  | .paren e | .unary _ e | .cast _ e => constantLimit e
  | .binary _ l r => return (← constantLimit l) || (← constantLimit r)
  | _ => none

mutual
partial def emitExprP (minPrec : Nat) (e : CExpr) : String :=
  let s := emitExpr e
  if exprPrec e < minPrec then s!"({s})" else s

private partial def emitCondP (minPrec : Nat) (e : CExpr) : String :=
  match e with | .lit .. => s!"({emitExpr e})" | _ => emitExprP minPrec e

private partial def emitOverlapRhs (l r : CExpr) (minPrec : Nat) : String :=
  let lhsVar? (e : CExpr) := match stripParen e with
    | .binary op x _ => if isCmpOp op then some (emitExpr (stripParen x)) else none | _ => none
  match lhsVar? l, stripParen r with
  | some lv, .binary op x y =>
    if isCmpOp op && emitExpr (stripParen x) == lv then
      let (opStr, p) := emitBinOp op; let xs := emitExprP 3 x
      let s := s!"((1) ? {xs} : {xs}) {opStr} {emitExprP (p + 1) y}"
      if p < minPrec then s!"({s})" else s
    else emitCondP minPrec r
  | _, _ => emitCondP minPrec r

private partial def emitCommaVoid (e : CExpr) : String :=
  match stripParen e with
  | .comma a b => s!"{emitCommaVoid a}, {emitCommaVoid b}"
  | .assign .. | .strLit _ | .lit .. => s!"(void)({emitExpr e})"
  | .cast ty _ => if ty == CTy.void then emitExpr e else s!"(void)({emitExpr e})"
  | _ => emitExprP 1 e

partial def emitExpr : CExpr → String
  | .lit v k suf rad sym? => emitIntLit v k suf rad sym?
  | .strLit s => emitStrLit s
  | .bytesLit bs => emitStringBytes bs
  | .fltLit t => t
  | .typesCompat a b => s!"__builtin_types_compatible_p({emitDecl "" a}, {emitDecl "" b})"
  | .stmtExpr b => s!"({emitStmtE b})"
  | e@(.blockE ..) | e@(.ifE ..) => emitStmtE e
  | .asmE t outs ins clob => emitAsm t outs ins clob
  | .var name => name
  | .sizeOfTy ty => s!"sizeof({emitDecl "" ty})"
  | .sizeOfExpr e => match stripParen e with
    | .cond _ (.lit _ .i32 ..) (.lit _ .i32 ..) => "sizeof(int)"
    | _ => s!"sizeof({emitExpr e})"
  | .unary op e =>
    let token := emitUnOp op
    let operand := emitExprP 14 e
    if (op == .neg || op == .plus) && operand.startsWith token then
      token ++ " " ++ operand
    else token ++ operand
  | .binary op l r =>
    let (opStr, p) := emitBinOp op
    if isCmpOp op && emitExpr (stripParen l) == emitExpr (stripParen r) then
      let rs := emitExprP 3 r; s!"{emitExprP p l} {opStr} ((1) ? {rs} : {rs})"
    else
      let renderSide (prec : Nat) (e other : CExpr) :=
        if (op matches .eq | .ne) && mayBeAddrOrArray e && isNullPtrLit other then
          s!"((1) ? {emitExprP 3 e} : ((void *)0))"
        else if (op matches .lt | .le | .gt | .ge) && constantLimit e == some true && (constantLimit other).isNone then
          s!"((void)0, {emitExprP prec e})"
        else emitExprP prec e
      s!"{renderSide p l r} {opStr} {renderSide (p + 1) r l}"
  | .logAnd l r => s!"{emitCondP 5 l} && {emitOverlapRhs l r 6}"
  | .logOr l r => s!"{emitCondP 4 l} || {emitOverlapRhs l r 5}"
  | .cond c t f => s!"{emitExprP 4 c} ? {emitExprP 3 t} : {emitExprP 3 f}"
  | .comma l r =>
    let ls := match stripParen l with
      | .strLit _ | .lit .. => s!"(void)({emitExprP 1 l})"
      | .cast ty _ => if ty == CTy.void then emitExprP 1 l else s!"(void)({emitExprP 1 l})"
      | _ => emitExprP 1 l
    s!"{ls}, {emitExprP 2 r}"
  | .cast ty e => s!"({emitDecl "" ty}){emitExprP 14 e}"
  | .deref e => s!"*{emitExprP 14 e}"
  | .addrOf e => s!"&{emitExprP 14 e}"
  | .index b i => s!"{emitExprP 15 b}[{emitExpr i}]"
  | .member b fld => s!"{emitExprP 15 b}.{fld}"
  | .arrow b fld => s!"{emitExprP 15 b}->{fld}"
  | .assign op l r => s!"{emitExprP 14 l} {emitAssignOp op} {emitExprP 2 r}"
  | .incDec .preInc l => s!"++{emitExprP 14 l}"
  | .incDec .preDec l => s!"--{emitExprP 14 l}"
  | .incDec .postInc l => s!"{emitExprP 15 l}++"
  | .incDec .postDec l => s!"{emitExprP 15 l}--"
  | .call fn args =>
    let argStr := String.intercalate ", " (args.map emitExpr)
    s!"{emitExprP 15 fn}({argStr})"
  | .vaStart ap last => s!"va_start({ap}, {last})"
  | .vaEnd ap => s!"va_end({ap})"
  | .vaArg ap ty => s!"va_arg({ap}, {emitDecl "" ty})"
  | .paren e => s!"({emitExpr e})"
  | .compoundLit ty iv => s!"({emitDecl "" ty}){emitInit 0 ty iv}"
  | .offsetOf ty path => s!"__builtin_offsetof({emitDecl "" ty}, {".".intercalate path})"

partial def emitAsm (t : String) (outs ins : List (String × CExpr)) (clob : List String) : String :=
  let ops (xs : List (String × CExpr)) :=
    String.intercalate ", " (xs.map fun (c, e) => s!"{emitStrLit c}({emitExpr e})")
  let cl := if clob.isEmpty then "" else " : " ++ String.intercalate ", " (clob.map emitStrLit)
  s!"__asm__({emitStrLit t} : {ops outs} : {ops ins}{cl});"

partial def emitStmtE : CExpr → String
  | .asmE t outs ins clob => emitAsm t outs ins clob
  | .blockE ds ss =>
    let decls := ds.map fun (n, t, e?) =>
      emitDecl n t ++ (match e? with | some e => s!" = {emitExprP 2 e}" | none => "") ++ "; "
    "{ " ++ String.join decls ++ String.join (ss.map fun s => emitStmtE s ++ " ") ++ "}"
  | .ifE c t e? =>
    s!"if ({emitCondP 0 c}) {emitStmtE t}" ++ (match e? with | some e => s!" else {emitStmtE e}" | none => "")
  | e => emitExpr e ++ ";"

partial def emitInit (ind : Nat) (ty : CTy) : InitVal → String
  | .expr e => emitExpr e
  | .list xs =>
    if xs.isEmpty then "{ 0 }"
    else
      let elemTy := match ty.unqual with | .array el _ => el | _ => .void
      if xs.length > 16 then
        let items := xs.map (emitInit (ind + 1) elemTy)
        "{\n" ++ chunkLines (indentStr (ind + 1)) items 6 ++ "\n" ++ indentStr ind ++ "}"
      else
        "{ " ++ String.intercalate ", " (xs.map (emitInit ind elemTy)) ++ " }"
  | .intSeq rad vals =>
    emitIntSeq ind (ty.arrayLeafIntKind?.getD .i32) rad ty vals.toList
  | .field n v => s!".{n} = {emitInit ind .void v}"
end

def emitVarDecl (ind : Nat) (d : VarDecl) (skipStatic : Bool := false) : String :=
  let statPfx := if d.isStatic && !skipStatic then "static " else ""
  let lhs := statPfx ++ emitDecl d.name d.ty
  match d.init? with
  | none => lhs
  | some iv => s!"{lhs} = {emitInit ind d.ty iv}"

private def emitArm (ind : Nat) (pfx : String) (body : CStmt) (emitS : Nat → CStmt → String) : String :=
  match body with
  | .caseStmt _ _ | .defaultStmt _ | .labelStmt _ _ | .block _ => s!"{indentStr ind}{pfx}\n{emitS ind body}"
  | .nop => s!"{indentStr ind}{pfx} ;"
  | _ => s!"{indentStr ind}{pfx}\n{emitS (ind + 1) body}"

private def isLbl : CStmt → Bool
  | .caseStmt .. | .defaultStmt .. | .labelStmt .. => true
  | _ => false

private def joinCaseLabels (stmts : List CStmt) : List CStmt :=
  stmts.foldr (init := []) fun stmt rest =>
    match stmt, rest with
    | .caseStmt v .nop, lbl :: tail => if isLbl lbl then .caseStmt v lbl :: tail else stmt :: rest
    | .defaultStmt .nop, lbl :: tail => if isLbl lbl then .defaultStmt lbl :: tail else stmt :: rest
    | .labelStmt l .nop, lbl :: tail => if isLbl lbl then .labelStmt l lbl :: tail else stmt :: rest
    | _, _ => stmt :: rest

partial def emitStmt (ind : Nat) (stmt : CStmt) : String :=
  let branch (s : CStmt) := "\n" ++ emitStmt (if s matches .block _ then ind else ind + 1) s
  match stmt with
  | .nop => indentStr ind ++ ";"
  | .fallthrough => indentStr ind ++ "__attribute__((fallthrough));"
  | .expr e =>
    let s := match stripParen e with
      | .cast ty _ => if ty == CTy.void then emitExpr e else s!"(void)({emitExpr e})"
      | .comma a b => s!"{emitCommaVoid a}, {emitExprP 2 b}"
      | _ => emitExpr e
    indentStr ind ++ s ++ ";"
  | .decl d => indentStr ind ++ emitVarDecl ind d ++ ";"
  | .decls ds => String.intercalate "\n" (ds.map fun d => indentStr ind ++ emitVarDecl ind d ++ ";")
  | .block ss =>
    let ss' := (joinCaseLabels ss).filter fun | .nop => false | _ => true
    let body := String.intercalate "\n" (ss'.map (emitStmt (ind + 1)))
    if ss'.isEmpty then indentStr ind ++ "{}"
    else indentStr ind ++ "{\n" ++ body ++ "\n" ++ indentStr ind ++ "}"
  | .ifStmt c t f? =>
    let head := s!"{indentStr ind}if ({emitCondP 0 c}){branch t}"
    match f? with
    | none => head
    | some els@(.ifStmt _ _ _) => s!"{head}\n{indentStr ind}else {((emitStmt ind els).trimAsciiStart).toString}"
    | some f => s!"{head}\n{indentStr ind}else{branch f}"
  | .whileStmt c b => s!"{indentStr ind}while ({emitExpr c}){branch b}"
  | .doWhileStmt b c =>
    let bstr := match b with
      | .block _ => (emitStmt ind b).trimAsciiStart.toString
      | _ => "\n" ++ emitStmt (ind + 1) b ++ "\n" ++ indentStr ind
    s!"{indentStr ind}do {bstr} while ({emitExpr c});"
  | .forStmt init cond step b =>
    let header := "; ".intercalate ([init, cond, step].map fun e => (e.map emitExpr).getD "")
    s!"{indentStr ind}for ({header}){branch b}"
  | .switchStmt e b => s!"{indentStr ind}switch ({emitExpr e}){branch b}"
  | .caseStmt v b =>
    let suffix := if v > (2^63 - 1 : Int) then "ULL" else ""
    emitArm ind s!"case {v}{suffix}:" b emitStmt
  | .defaultStmt b => emitArm ind "default:" b emitStmt
  | .labelStmt l b =>
    let lblInd := if ind > 0 then ind - 1 else 0
    emitArm lblInd s!"{l}:" b emitStmt
  | .breakStmt => indentStr ind ++ "break;"
  | .continueStmt => indentStr ind ++ "continue;"
  | .gotoStmt l => indentStr ind ++ s!"goto {l};"
  | .asmStmt t outs ins clob => indentStr ind ++ emitAsm t outs ins clob
  | .returnStmt none => indentStr ind ++ "return;"
  | .returnStmt (some e) => indentStr ind ++ s!"return {emitExpr e};"

def emitLinkage : Linkage → String
  | .export_ => ""
  | .hidden => "C99_HIDDEN "
  | .static_ => "static "
  | .staticInline => "static inline "
  | .extern_ => "extern "
  | .externHidden => "extern C99_HIDDEN "
  | .dllImport => "extern __attribute__((dllimport)) "

private def emitFnSig (name : String) (ret : CTy) (params : List Param) (variadic : Bool) : String :=
  let ps := parameterList (params.map fun p => emitDecl p.name p.ty) variadic
  emitDecl s!"{name}({ps})" ret

def emitTopItem : TopItem → String
  | .includeSys p => s!"#include <{p}>"
  | .includeLocal p => s!"#include \"{p}\""
  | .ppRaw txt => txt
  | .typedefDecl name ty => s!"typedef {emitDecl name ty};"
  | .fwdTag isUnion tag => s!"{if isUnion then "union" else "struct"} {tag};"
  | .tagDecl isUnion tag? td? flds al =>
    let packed := !flds.isEmpty && flds.all fun (_, t) => t matches .aligned 1 _
    let flds := if packed then flds.map fun (n, t) => (n, match t with | .aligned 1 u => u | u => u) else flds
    let kw := (if isUnion then "union" else "struct") ++
      (if packed then " __attribute__((packed))" else "") ++
      (if al > 1 then s!" __attribute__((aligned({al})))" else "")
    let tagPart := tag?.map (" " ++ ·) |>.getD ""
    let body := String.intercalate "\n" (flds.map fun (n, t) => s!"  {emitDecl n t};")
    let core := s!"{kw}{tagPart} \{\n{body}\n}"
    match td? with | some td => s!"typedef {core} {td};" | none => s!"{core};"
  | .enumDecl tag? td? items =>
    let tagPart := tag?.map (" " ++ ·) |>.getD ""
    let body := String.intercalate ",\n" (items.map fun (n, v?) => match v? with
      | some v => s!"  {n} = {v}" | none => s!"  {n}")
    let core := s!"enum{tagPart} \{\n{body}\n}"
    match td? with | some td => s!"typedef {core} {td};" | none => s!"{core};"
  | .globalDecl link d =>
    let skipStatic := link == .static_ || link.isExternDecl
    s!"{emitLinkage link}{emitVarDecl 0 d skipStatic};"
  | .fnProto link ret name ps v => s!"{emitLinkage link}{emitFnSig name ret ps v};"
  | .fnDef fn =>
    let head := s!"{emitLinkage fn.linkage}{emitFnSig fn.name fn.retTy fn.params fn.variadic}"
    let body := match fn.body with | .block _ => emitStmt 0 fn.body | s => "{\n" ++ emitStmt 1 s ++ "\n}"
    s!"{head}\n{body}"

private def usesHidden (tu : TU) : Bool :=
  tu.items.any fun
    | .globalDecl l _ | .fnProto l _ _ _ _ => l == .hidden || l == .externHidden
    | .fnDef f => f.linkage == .hidden
    | _ => false

private def hiddenPrelude : String :=
  "#ifndef C99_HIDDEN\n#  ifdef HAVE_HIDDEN\n#    define C99_HIDDEN __attribute__((visibility(\"hidden\")))\n#  else\n#    define C99_HIDDEN\n#  endif\n#endif\n\n"

def emitTU (tu : TU) : String :=
  (if usesHidden tu then hiddenPrelude else "") ++
  String.intercalate "\n\n" (tu.items.map emitTopItem) ++ "\n"

end C99.EmitC
