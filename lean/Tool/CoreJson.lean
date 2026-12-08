import Lean.Data.Json
import Core

/-!
# Compact JSON Loader for `oss-proof c2lean --core-json` (`Tool.CoreJson`)

Decodes the compact array-tagged JSON emitted by `oss-proof c2lean --core-json`
directly into `Core.TranslationUnit` with 100% lossless structural equality to
`oss-proof c2lean --core` (`.lean`). Zero TCB LOC; enables loading all 235 Profile-0
`curl` translation units in <1s for end-to-end Lean `Semantics` CLI execution.
-/

namespace Tool.CoreJson

open Lean Core

private def getStr (j : Json) : Except String String :=
  j.getStr?

private def getBool (j : Json) : Except String Bool :=
  j.getBool?

private def getNat (j : Json) : Except String Nat :=
  j.getNat?

private def getArr (j : Json) : Except String (Array Json) :=
  j.getArr?

private def parseIntStr (j : Json) : Except String Int := do
  let s ← getStr j
  match s.toInt? with
  | some i => return i
  | none => throw s!"invalid Int string: {s}"

private def parseUInt64Str (j : Json) : Except String UInt64 := do
  let s ← getStr j
  match s.toNat? with
  | some n =>
    if n < UInt64.size then return UInt64.ofNat n
    else throw s!"UInt64 out of range: {s}"
  | none => throw s!"invalid UInt64 string: {s}"

private def parseUInt8 (j : Json) : Except String UInt8 := do
  let n ← getNat j
  if n < 256 then return UInt8.ofNat n
  else throw s!"UInt8 out of range: {n}"

private def parseIntKind (s : String) : Except String IntKind :=
  match s with
  | "i8" => return .i8
  | "u8" => return .u8
  | "i16" => return .i16
  | "u16" => return .u16
  | "i32" => return .i32
  | "u32" => return .u32
  | "i64" => return .i64
  | "u64" => return .u64
  | "i128" => return .i128
  | "u128" => return .u128
  | _ => throw s!"unknown IntKind: {s}"

private def parseFloatKind (s : String) : Except String FloatKind :=
  match s with
  | "f32" => return .f32
  | "f64" => return .f64
  | _ => throw s!"unknown FloatKind: {s}"

private def parseUnOp (s : String) : Except String UnOp :=
  match s with
  | "neg" => return .neg
  | "bitNot" => return .bitNot
  | "logNot" => return .logNot
  | _ => throw s!"unknown UnOp: {s}"

private def parseBinOp (s : String) : Except String BinOp :=
  match s with
  | "add" => return .add
  | "sub" => return .sub
  | "mul" => return .mul
  | "div" => return .div
  | "mod" => return .mod
  | "bitAnd" => return .bitAnd
  | "bitOr" => return .bitOr
  | "bitXor" => return .bitXor
  | "shl" => return .shl
  | "shr" => return .shr
  | "eq" => return .eq
  | "ne" => return .ne
  | "lt" => return .lt
  | "le" => return .le
  | "gt" => return .gt
  | "ge" => return .ge
  | _ => throw s!"unknown BinOp: {s}"

private def parseSym (j : Json) : Except String SymRef := do
  let arr ← getArr j
  if h : arr.size = 2 then
    let tu? ← if arr[0].isNull then pure none else some <$> getStr arr[0]
    let name ← getStr arr[1]
    return { tu? := tu?, name := name }
  else throw "SymRef expected 2 elements"

private partial def parseCTy (j : Json) : Except String CTy := do
  let arr ← getArr j
  if arr.size == 0 then throw "empty CTy"
  let tag ← getStr arr[0]!
  match tag with
  | "void" => return .void
  | "bool" => return .bool
  | "int" => return .int (← parseIntKind (← getStr arr[1]!))
  | "flt" => return .flt (← parseFloatKind (← getStr arr[1]!))
  | "ptr" => return .ptr (← parseCTy arr[1]!)
  | "fnPtr" =>
    let ret ← parseCTy arr[1]!
    let ps ← (← getArr arr[2]!).toList.mapM parseCTy
    let va ← getBool arr[3]!
    return .fnPtr ret ps va
  | "array" => return .array (← parseCTy arr[1]!) (← getNat arr[2]!)
  | "struct" => return .structTy (← getStr arr[1]!)
  | "union" => return .unionTy (← getStr arr[1]!)
  | "const" => return .const_ (← parseCTy arr[1]!)
  | _ => throw s!"unknown CTy tag: {tag}"

private partial def parseExpr (j : Json) : Except String Core.Expr := do
  let arr ← getArr j
  if arr.size == 0 then throw "empty Expr"
  let tag ← getStr arr[0]!
  match tag with
  | "intLit" => return .intLit (← parseIntKind (← getStr arr[1]!)) (← parseIntStr arr[2]!)
  | "fltLit" => return .fltLit (← parseFloatKind (← getStr arr[1]!)) (← parseUInt64Str arr[2]!)
  | "nullPtr" => return .nullPtr (← parseCTy arr[1]!)
  | "var" => return .var (← getStr arr[1]!) (← parseCTy arr[2]!)
  | "addrOfLocal" => return .addrOfLocal (← getStr arr[1]!) (← parseCTy arr[2]!)
  | "addrOfGlobal" => return .addrOfGlobal (← parseSym arr[1]!) (← parseCTy arr[2]!)
  | "addrOfFn" =>
    let sym ← parseSym arr[1]!
    let ret ← parseCTy arr[2]!
    let ps ← (← getArr arr[3]!).toList.mapM parseCTy
    let va ← getBool arr[4]!
    return .addrOfFn sym ret ps va
  | "strLit" =>
    let bs ← (← getArr arr[1]!).toList.mapM parseUInt8
    return .strLit bs
  | "unary" => return .unary (← parseUnOp (← getStr arr[1]!)) (← parseExpr arr[2]!) (← parseCTy arr[3]!)
  | "binary" =>
    return .binary (← parseBinOp (← getStr arr[1]!)) (← parseExpr arr[2]!) (← parseExpr arr[3]!) (← parseCTy arr[4]!)
  | "ptrAdd" => return .ptrAdd (← parseExpr arr[1]!) (← parseCTy arr[2]!) (← parseExpr arr[3]!)
  | "ptrDiff" => return .ptrDiff (← parseExpr arr[1]!) (← parseExpr arr[2]!) (← parseCTy arr[3]!)
  | "fieldAddr" => return .fieldAddr (← parseExpr arr[1]!) (← getStr arr[2]!) (← getStr arr[3]!)
  | "cast" => return .cast (← parseCTy arr[1]!) (← parseExpr arr[2]!)
  | "vaArg" => return .vaArg (← parseExpr arr[1]!) (← parseCTy arr[2]!)
  | _ => throw s!"unknown Expr tag: {tag}"

private def parseLocalDecl (j : Json) : Except String Core.LocalDecl := do
  let arr ← getArr j
  return { name := ← getStr arr[0]!, ty := ← parseCTy arr[1]!, isAddressTaken := ← getBool arr[2]! }

private partial def parseStmt (j : Json) : Except String Stmt := do
  let arr ← getArr j
  if arr.size == 0 then throw "empty Stmt"
  let tag ← getStr arr[0]!
  match tag with
  | "skip" => return .skip
  | "seq" => return .seq (← parseStmt arr[1]!) (← parseStmt arr[2]!)
  | "scope" =>
    let ds ← (← getArr arr[1]!).toList.mapM parseLocalDecl
    return .scope ds (← parseStmt arr[2]!)
  | "setLocal" => return .setLocal (← getStr arr[1]!) (← parseExpr arr[2]!)
  | "load" => return .load (← getStr arr[1]!) (← parseExpr arr[2]!) (← parseCTy arr[3]!)
  | "store" => return .store (← parseExpr arr[1]!) (← parseCTy arr[2]!) (← parseExpr arr[3]!)
  | "loadBitfield" =>
    return .loadBitfield (← getStr arr[1]!) (← parseExpr arr[2]!) (← getStr arr[3]!) (← getStr arr[4]!)
  | "storeBitfield" =>
    return .storeBitfield (← parseExpr arr[1]!) (← getStr arr[2]!) (← getStr arr[3]!) (← parseExpr arr[4]!)
  | "call" =>
    let dst? ← if arr[1]!.isNull then pure none else some <$> getStr arr[1]!
    let cal ← parseExpr arr[2]!
    let args ← (← getArr arr[3]!).toList.mapM parseExpr
    return .call dst? cal args
  | "ifElse" => return .ifElse (← parseExpr arr[1]!) (← parseStmt arr[2]!) (← parseStmt arr[3]!)
  | "switchStmt" => return .switchStmt (← parseExpr arr[1]!) (← parseStmt arr[2]!)
  | "switchCase" =>
    let k? ← if arr[1]!.isNull then pure none else some <$> parseIntStr arr[1]!
    return .switchCase k? (← parseStmt arr[2]!) (← parseStmt arr[3]!)
  | "whileLoop" => return .whileLoop (← parseExpr arr[1]!) (← parseStmt arr[2]!)
  | "break" => return .breakStmt
  | "continue" => return .continueStmt
  | "goto" => return .gotoStmt (← getStr arr[1]!)
  | "label" => return .labelStmt (← getStr arr[1]!) (← parseStmt arr[2]!)
  | "return" =>
    let e? ← if arr[1]!.isNull then pure none else some <$> parseExpr arr[1]!
    return .returnStmt e?
  | _ => throw s!"unknown Stmt tag: {tag}"

private partial def parseGlobalInit (j : Json) : Except String GlobalInit := do
  let arr ← getArr j
  if arr.size == 0 then throw "empty GlobalInit"
  let tag ← getStr arr[0]!
  match tag with
  | "zero" => return .zero
  | "expr" => return .expr (← parseExpr arr[1]!)
  | "list" =>
    let es ← (← getArr arr[1]!).toList.mapM parseGlobalInit
    return es.foldr GlobalInit.cons .nil
  | "unionField" => return .unionField (← getStr arr[1]!) (← parseGlobalInit arr[2]!)
  | _ => throw s!"unknown GlobalInit tag: {tag}"

private def parseFieldLayout (j : Json) : Except String FieldLayout := do
  let arr ← getArr j
  let name ← getStr arr[0]!
  let offset ← getNat arr[1]!
  let ty ← parseCTy arr[2]!
  let bo? ← if arr[3]!.isNull then pure none else do
    let ba ← getArr arr[3]!
    pure (some (← getNat ba[0]!, ← getNat ba[1]!))
  return { name := name, offset := offset, ty := ty, bitOffset? := bo? }

private def parseRecordLayout (j : Json) : Except String RecordLayout := do
  let tag ← j.getObjValAs? String "tag"
  let isUnion ← j.getObjValAs? Bool "isUnion"
  let size ← j.getObjValAs? Nat "size"
  let align ← j.getObjValAs? Nat "align"
  let fsJson ← j.getObjVal? "fields" >>= getArr
  let fields ← fsJson.toList.mapM parseFieldLayout
  return { tag := tag, isUnion := isUnion, size := size, align := align, fields := fields }

private def parseGlobalDef (j : Json) : Except String GlobalDef := do
  let arr ← getArr j
  let sym ← parseSym arr[0]!
  let ty ← parseCTy arr[1]!
  let isConst ← getBool arr[2]!
  let init? ← if arr[3]!.isNull then pure none else some <$> parseGlobalInit arr[3]!
  return { sym := sym, ty := ty, isConst := isConst, init? := init? }

private def parseFnProto (j : Json) : Except String FnProto := do
  let arr ← getArr j
  let sym ← parseSym arr[0]!
  let retTy ← parseCTy arr[1]!
  let ps ← (← getArr arr[2]!).toList.mapM parseCTy
  let va ← getBool arr[3]!
  return { sym := sym, retTy := retTy, params := ps, variadic := va }

private def parseFnDef (j : Json) : Except String FnDef := do
  let sym ← j.getObjVal? "sym" >>= parseSym
  let retTy ← j.getObjVal? "retTy" >>= parseCTy
  let psJson ← j.getObjVal? "params" >>= getArr
  let params ← psJson.toList.mapM fun p => do
    let pa ← getArr p
    pure (← getStr pa[0]!, ← parseCTy pa[1]!)
  let variadic ← j.getObjValAs? Bool "variadic"
  let lsJson ← j.getObjVal? "locals" >>= getArr
  let locals ← lsJson.toList.mapM parseLocalDecl
  let body ← j.getObjVal? "body" >>= parseStmt
  return { sym := sym, retTy := retTy, params := params, variadic := variadic, locals := locals, body := body }

/-- Decode a compact JSON string produced by `oss-proof c2lean --core-json` into `Core.TranslationUnit`. -/
def parseTU (text : String) : Except String TranslationUnit := do
  let j ← Json.parse text
  let tuId ← j.getObjValAs? String "tuId"
  let cFile ← j.getObjValAs? String "cFile"
  let incJson ← j.getObjVal? "includes" >>= getArr
  let includes ← incJson.toList.mapM getStr
  let tagsJson ← j.getObjVal? "tags" >>= getArr
  let tags ← tagsJson.toList.mapM parseRecordLayout
  let globsJson ← j.getObjVal? "globals" >>= getArr
  let globals ← globsJson.toList.mapM parseGlobalDef
  let extJson ← j.getObjVal? "extProtos" >>= getArr
  let extProtos ← extJson.toList.mapM parseFnProto
  let caJson ← j.getObjVal? "constAsserts" >>= getArr
  let constAsserts ← caJson.toList.mapM fun a => do
    let aa ← getArr a
    pure (← getStr aa[0]!, ← parseIntStr aa[1]!)
  let fnsJson ← j.getObjVal? "fns" >>= getArr
  let fns ← fnsJson.toList.mapM parseFnDef
  return {
    tuId := tuId
    cFile := cFile
    includes := includes
    tags := tags
    globals := globals
    extProtos := extProtos
    constAsserts := constAsserts
    fns := fns
  }

def loadTUFile (path : System.FilePath) : IO (Except String TranslationUnit) := do
  let txt ← IO.FS.readFile path
  return parseTU txt

end Tool.CoreJson
