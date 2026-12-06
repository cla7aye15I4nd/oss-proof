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
  let v := b.toNat
  let d0 := v / 64
  let d1 := (v / 8) % 8
  let d2 := v % 8
  s!"\\{d0}{d1}{d2}"

private def escapeByte (inStr : Bool) (b : UInt8) : String :=
  match b with
  | 0 => "\\0"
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

def emitStrLit (s : String) : String :=
  let body := String.join (s.toUTF8.toList.map (escapeByte true))
  s!"\"{body}\""

private def toRadix (base : Nat) (n : Nat) : String :=
  if h : 1 < base then
    let rec go (k : Nat) (acc : List Char) : List Char :=
      if hk : k == 0 then acc
      else
        let d := k % base
        let ch := Char.ofNat (if d < 10 then '0'.toNat + d else 'a'.toNat + (d - 10))
        have : k / base < k := Nat.div_lt_self (Nat.pos_of_ne_zero (by simpa using hk)) h
        go (k / base) (ch :: acc)
      termination_by k
    if n == 0 then "0" else String.ofList (go n [])
  else toString n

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
    | .hex =>
      if v < 0 then s!"-0x{toRadix 16 (-v).toNat}{s}" else s!"0x{toRadix 16 v.toNat}{s}"
    | .oct =>
      if v < 0 then s!"-0{toRadix 8 (-v).toNat}{s}" else s!"0{toRadix 8 v.toNat}{s}"
    | .dec => s!"{v}{s}"

mutual
partial def emitDecl (name : String) (ty : CTy) : String :=
  match ty with
  | .bitField base w _ => s!"{emitDeclarator name false base} : {w}"
  | _ => emitDeclarator name false ty

partial def emitDeclarator (inner : String) (isPtrInner : Bool) (ty : CTy) : String :=
  let sp (s : String) := if s == "" then "" else " " ++ s
  match ty with
  | .void => "void" ++ sp inner
  | .typedef "volatile" (.ptr to) =>
    emitDeclarator (if inner == "" then "volatile" else "volatile " ++ inner) isPtrInner (.ptr to)
  | .typedef "volatile" t => "volatile " ++ emitDeclarator inner isPtrInner t
  | .typedef "restrict" t => emitDeclarator (if inner == "" then "restrict" else "restrict " ++ inner) isPtrInner t
  | .typedef "__c_fn_type" t => (emitDeclarator "\x01" false t).replace "(*\x01)" inner
  | .bitField base _ _ => emitDeclarator inner isPtrInner base
  | .bool => "_Bool" ++ sp inner
  | .flt k => (match k with | .f32 => "float" | .f64 => "double" | .f80 => "long double") ++ sp inner
  | .aligned n t => s!"__attribute__((aligned({n}))) " ++ emitDeclarator inner isPtrInner t
  | .atomic t => s!"_Atomic({emitDeclarator "" false t})" ++ sp inner
  | .int128 s => (if s then "__int128" else "unsigned __int128") ++ sp inner
  | .vector t n => s!"__attribute__((vector_size({n}))) " ++ emitDeclarator inner isPtrInner t
  | .int k => k.render ++ sp inner
  | .typedef n _ => n ++ sp inner
  | .structTy tag => s!"struct {tag}" ++ sp inner
  | .unionTy tag => s!"union {tag}" ++ sp inner
  | .enumTy tag _ => s!"enum {tag}" ++ sp inner
  | .vaList => "va_list" ++ sp inner
  | .anonStruct flds =>
    let fs := String.intercalate " " (flds.map fun (n, t) => emitDecl n t ++ ";")
    s!"struct \{ {fs} }" ++ sp inner
  | .anonUnion flds =>
    let fs := String.intercalate " " (flds.map fun (n, t) => emitDecl n t ++ ";")
    s!"union \{ {fs} }" ++ sp inner
  | .const_ (.ptr to) =>
    let m := if inner == "" then "const" else "const " ++ inner
    emitDeclarator m isPtrInner (.ptr to)
  | .const_ (.fnPtr ret ps v) =>
    let m := if inner == "" then "const" else "const " ++ inner
    emitDeclarator m isPtrInner (.fnPtr ret ps v)
  | .const_ (.array el len?) =>
    emitDeclarator inner isPtrInner (.array (.const_ el) len?)
  | .const_ t => "const " ++ emitDeclarator inner isPtrInner t
  | .ptr to => emitDeclarator ("*" ++ inner) true to
  | .array el len? =>
    let base := if isPtrInner then s!"({inner})" else inner
    let suf := match len? with | some n => s!"[{n}]" | none => "[]"
    emitDeclarator (base ++ suf) false el
  | .fnPtr ret params variadic =>
    let pstr :=
      if params.isEmpty then (if variadic then "" else "void")
      else String.intercalate ", " (params.map (emitDecl "")) ++ (if variadic then ", ..." else "")
    let mid := s!"(*{inner})({pstr})"
    emitDeclarator mid false ret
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

private def chunkLines (ind : String) (items : List String) (perLine : Nat := 8) : String :=
  let lim := max 1 perLine
  let rec go (cur : List String) (cnt : Nat) : List String → List String
    | [] => if cur.isEmpty then [] else [ind ++ String.intercalate ", " cur.reverse]
    | x :: xs =>
      let cur' := x :: cur
      if cnt + 1 ≥ lim then
        (ind ++ String.intercalate ", " cur'.reverse) :: go [] 0 xs
      else
        go cur' (cnt + 1) xs
  String.intercalate ",\n" (go [] 0 items)

private def fmtArrayInt (k : IntKind) (rad : LitRadix) (v : Int) : String :=
  let suf := match k, rad with
    | .u64, _ => LitSuffix.ULL
    | .i64, _ => LitSuffix.LL
    | .u32, .hex => LitSuffix.U
    | .u32, _ => if v ≥ 2147483648 then LitSuffix.U else LitSuffix.none
    | _, _ => LitSuffix.none
  emitIntLit v k suf rad

private def splitRows (stride : Nat) (xs : List Int) : List (List Int) :=
  if h : stride > 0 ∧ xs ≠ [] then
    have : (xs.drop stride).length < xs.length := by
      cases xs with | nil => exact absurd rfl h.2 | cons _ _ => simp; omega
    xs.take stride :: splitRows stride (xs.drop stride)
  else []
termination_by xs.length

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

private partial def isPureConst : CExpr → Bool
  | .lit .. => true
  | .paren e | .unary _ e | .cast _ e => isPureConst e
  | .binary _ l r => isPureConst l && isPureConst r
  | _ => false

private partial def hasLimit64 : CExpr → Bool
  | .lit v _ suf _ _ => (suf == .L || suf == .UL || suf == .LL || suf == .ULL) &&
      (v ≥ 9223372036854775807 || v ≤ -9223372036854775807)
  | .paren e | .unary _ e | .cast _ e => hasLimit64 e
  | .binary _ l r => hasLimit64 l || hasLimit64 r
  | _ => false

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
  | .bytesLit bs => "\"" ++ String.join (bs.map fun b => if b == 0 then "\\000" else escapeByte true b) ++ "\""
  | .fltLit t => t
  | .typesCompat a b => s!"__builtin_types_compatible_p({emitDecl "" a}, {emitDecl "" b})"
  | .stmtExpr b => s!"({emitStmtE b})"
  | .blockE ds ss => emitStmtE (.blockE ds ss)
  | .ifE c t e => emitStmtE (.ifE c t e)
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
    else if (op == .eq || op == .ne) && isNullPtrLit r && mayBeAddrOrArray l then
      s!"((1) ? {emitExprP 3 l} : ((void *)0)) {opStr} {emitExprP (p + 1) r}"
    else if (op == .eq || op == .ne) && isNullPtrLit l && mayBeAddrOrArray r then
      s!"{emitExprP p l} {opStr} ((1) ? {emitExprP 3 r} : ((void *)0))"
    else if (op == .lt || op == .le || op == .gt || op == .ge) && !isPureConst l && isPureConst r && hasLimit64 r then
      s!"{emitExprP p l} {opStr} ((void)0, {emitExprP (p + 1) r})"
    else if (op == .lt || op == .le || op == .gt || op == .ge) && !isPureConst r && isPureConst l && hasLimit64 l then
      s!"((void)0, {emitExprP p l}) {opStr} {emitExprP (p + 1) r}"
    else s!"{emitExprP p l} {opStr} {emitExprP (p + 1) r}"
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
    let test := match c with | .lit .. => s!"({emitExpr c})" | _ => emitExpr c
    s!"if ({test}) {emitStmtE t}" ++ (match e? with | some e => s!" else {emitStmtE e}" | none => "")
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
  | .caseStmt _ _ | .defaultStmt _ | .labelStmt _ _ => s!"{indentStr ind}{pfx}\n{emitS ind body}"
  | .nop => s!"{indentStr ind}{pfx} ;"
  | .block _ => s!"{indentStr ind}{pfx}\n{emitS ind body}"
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

partial def emitStmt (ind : Nat) : CStmt → String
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
    let emitBranch (s : CStmt) := match s with
      | .block _ => "\n" ++ emitStmt ind s
      | _ => "\n" ++ emitStmt (ind + 1) s
    let test := match c with | .lit .. => s!"({emitExpr c})" | _ => emitExpr c
    let head := s!"{indentStr ind}if ({test}){emitBranch t}"
    match f? with
    | none => head
    | some els@(.ifStmt _ _ _) => s!"{head}\n{indentStr ind}else {((emitStmt ind els).trimAsciiStart).toString}"
    | some f => s!"{head}\n{indentStr ind}else{emitBranch f}"
  | .whileStmt c b =>
    let bstr := match b with | .block _ => "\n" ++ emitStmt ind b | _ => "\n" ++ emitStmt (ind + 1) b
    s!"{indentStr ind}while ({emitExpr c}){bstr}"
  | .doWhileStmt b c =>
    let bstr := match b with
      | .block _ => (emitStmt ind b).trimAsciiStart.toString
      | _ => "\n" ++ emitStmt (ind + 1) b ++ "\n" ++ indentStr ind
    s!"{indentStr ind}do {bstr} while ({emitExpr c});"
  | .forStmt i? c? stp? b =>
    let istr := i?.map emitExpr |>.getD ""
    let cstr := c?.map emitExpr |>.getD ""
    let sstr := stp?.map emitExpr |>.getD ""
    let bstr := match b with | .block _ => "\n" ++ emitStmt ind b | _ => "\n" ++ emitStmt (ind + 1) b
    s!"{indentStr ind}for ({istr}; {cstr}; {sstr}){bstr}"
  | .switchStmt scrut b =>
    let bstr := match b with | .block _ => "\n" ++ emitStmt ind b | _ => "\n" ++ emitStmt (ind + 1) b
    s!"{indentStr ind}switch ({emitExpr scrut}){bstr}"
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
  let pstr :=
    if params.isEmpty then (if variadic then "" else "void")
    else String.intercalate ", " (params.map fun p => emitDecl p.name p.ty) ++ (if variadic then ", ..." else "")
  emitDecl s!"{name}({pstr})" ret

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
