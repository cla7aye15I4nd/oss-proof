import Lean
import Core
import CoreLoader.Json

/-!
# Zero-Elaboration `core_tu` Command & `.olean` Kernel Extractor (`CoreLoader.Macro`)

Single source of truth for both proofs and execution:
- `core_tu <ident> r###"<json>"###` parses compact Core-IR JSON at compile time and
  inserts the concrete kernel-typechecked `Core.TranslationUnit` constant via `addDecl`
  (zero syntax parsing, zero MetaM elaboration, zero C codegen, zero TCB axioms).
- `exprToTU` / `loadTuFromEnv` / `loadProgramFromModule` extract the **exact same**
  kernel-checked `Core.TranslationUnit` constants directly from compiled `.olean`
  modules for execution on `Semantics.step`.

Enforced by `check-arch`: imports ONLY `Core`, `CoreLoader.Json`, and `Lean`
(NEVER `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`).
-/

namespace CoreLoader.Macro

open Lean Core

private def mkStr (s : String) : Lean.Expr := .lit (.strVal s)
private def mkNat (n : Nat) : Lean.Expr := .lit (.natVal n)
private def mkBool (b : Bool) : Lean.Expr := .const (if b then ``Bool.true else ``Bool.false) []
private def mkInt (i : Int) : Lean.Expr :=
  if i ≥ 0 then mkApp (.const ``Int.ofNat []) (mkNat i.toNat)
  else mkApp (.const ``Int.negSucc []) (mkNat ((-i - 1).toNat))
private def mkUInt8 (b : UInt8) : Lean.Expr :=
  mkApp (.const ``UInt8.ofNat []) (mkNat b.toNat)
private def mkUInt64 (n : UInt64) : Lean.Expr :=
  mkApp (.const ``UInt64.ofNat []) (mkNat n.toNat)

private def mkList (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.reverse.foldl (fun acc h => mkApp3 (.const ``List.cons [0]) ty h acc) (mkApp (.const ``List.nil [0]) ty)

private def mkOpt (ty : Lean.Expr) : Option Lean.Expr → Lean.Expr
  | none => mkApp (.const ``Option.none [0]) ty
  | some v => mkApp2 (.const ``Option.some [0]) ty v

private def mkProd (t1 t2 v1 v2 : Lean.Expr) : Lean.Expr :=
  mkApp4 (.const ``Prod.mk [0, 0]) t1 t2 v1 v2

private def eStr := Lean.Expr.const ``String []
private def eNat := Lean.Expr.const ``Nat []
private def eInt := Lean.Expr.const ``Int []
private def eUInt8 := Lean.Expr.const ``UInt8 []
private def eCTy := Lean.Expr.const ``Core.CTy []
private def eExpr := Lean.Expr.const ``Core.Expr []
private def eLocalDecl := Lean.Expr.const ``Core.LocalDecl []
private def eFieldLayout := Lean.Expr.const ``Core.FieldLayout []
private def eRecordLayout := Lean.Expr.const ``Core.RecordLayout []
private def eGlobalDef := Lean.Expr.const ``Core.GlobalDef []
private def eFnDef := Lean.Expr.const ``Core.FnDef []
private def eFnProto := Lean.Expr.const ``Core.FnProto []

private def eIntKind : IntKind → Lean.Expr
  | .i8 => .const ``IntKind.i8 [] | .u8 => .const ``IntKind.u8 []
  | .i16 => .const ``IntKind.i16 [] | .u16 => .const ``IntKind.u16 []
  | .i32 => .const ``IntKind.i32 [] | .u32 => .const ``IntKind.u32 []
  | .i64 => .const ``IntKind.i64 [] | .u64 => .const ``IntKind.u64 []
  | .i128 => .const ``IntKind.i128 [] | .u128 => .const ``IntKind.u128 []

private def eFloatKind : FloatKind → Lean.Expr
  | .f32 => .const ``FloatKind.f32 [] | .f64 => .const ``FloatKind.f64 []

private def eSymRef (s : SymRef) : Lean.Expr :=
  mkApp2 (.const ``SymRef.mk []) (mkOpt eStr (s.tu?.map mkStr)) (mkStr s.name)

private partial def eCTyVal : CTy → Lean.Expr
  | .void => .const ``CTy.void []
  | .bool => .const ``CTy.bool []
  | .int k => mkApp (.const ``CTy.int []) (eIntKind k)
  | .flt k => mkApp (.const ``CTy.flt []) (eFloatKind k)
  | .ptr t => mkApp (.const ``CTy.ptr []) (eCTyVal t)
  | .fnPtr r ps va => mkApp3 (.const ``CTy.fnPtr []) (eCTyVal r) (mkList eCTy (ps.map eCTyVal)) (mkBool va)
  | .array t n => mkApp2 (.const ``CTy.array []) (eCTyVal t) (mkNat n)
  | .structTy s => mkApp (.const ``CTy.structTy []) (mkStr s)
  | .unionTy s => mkApp (.const ``CTy.unionTy []) (mkStr s)
  | .const_ t => mkApp (.const ``CTy.const_ []) (eCTyVal t)

private def eUnOp : UnOp → Lean.Expr
  | .neg => .const ``UnOp.neg [] | .bitNot => .const ``UnOp.bitNot [] | .logNot => .const ``UnOp.logNot []

private def eBinOp : BinOp → Lean.Expr
  | .add => .const ``BinOp.add [] | .sub => .const ``BinOp.sub [] | .mul => .const ``BinOp.mul []
  | .div => .const ``BinOp.div [] | .mod => .const ``BinOp.mod [] | .bitAnd => .const ``BinOp.bitAnd []
  | .bitOr => .const ``BinOp.bitOr [] | .bitXor => .const ``BinOp.bitXor [] | .shl => .const ``BinOp.shl []
  | .shr => .const ``BinOp.shr [] | .eq => .const ``BinOp.eq [] | .ne => .const ``BinOp.ne []
  | .lt => .const ``BinOp.lt [] | .le => .const ``BinOp.le [] | .gt => .const ``BinOp.gt []
  | .ge => .const ``BinOp.ge []

private partial def eExprVal : Core.Expr → Lean.Expr
  | .intLit k v => mkApp2 (.const ``Core.Expr.intLit []) (eIntKind k) (mkInt v)
  | .fltLit k b => mkApp2 (.const ``Core.Expr.fltLit []) (eFloatKind k) (mkUInt64 b)
  | .nullPtr t => mkApp (.const ``Core.Expr.nullPtr []) (eCTyVal t)
  | .var n t => mkApp2 (.const ``Core.Expr.var []) (mkStr n) (eCTyVal t)
  | .addrOfLocal n t => mkApp2 (.const ``Core.Expr.addrOfLocal []) (mkStr n) (eCTyVal t)
  | .addrOfGlobal s t => mkApp2 (.const ``Core.Expr.addrOfGlobal []) (eSymRef s) (eCTyVal t)
  | .addrOfFn s r ps va => mkApp4 (.const ``Core.Expr.addrOfFn []) (eSymRef s) (eCTyVal r) (mkList eCTy (ps.map eCTyVal)) (mkBool va)
  | .strLit bs => mkApp (.const ``Core.Expr.strLit []) (mkList eUInt8 (bs.map mkUInt8))
  | .unary op a t => mkApp3 (.const ``Core.Expr.unary []) (eUnOp op) (eExprVal a) (eCTyVal t)
  | .binary op l r t => mkApp4 (.const ``Core.Expr.binary []) (eBinOp op) (eExprVal l) (eExprVal r) (eCTyVal t)
  | .ptrAdd b et i => mkApp3 (.const ``Core.Expr.ptrAdd []) (eExprVal b) (eCTyVal et) (eExprVal i)
  | .ptrDiff l r et => mkApp3 (.const ``Core.Expr.ptrDiff []) (eExprVal l) (eExprVal r) (eCTyVal et)
  | .fieldAddr b tag fld => mkApp3 (.const ``Core.Expr.fieldAddr []) (eExprVal b) (mkStr tag) (mkStr fld)
  | .cast t a => mkApp2 (.const ``Core.Expr.cast []) (eCTyVal t) (eExprVal a)
  | .vaArg ap t => mkApp2 (.const ``Core.Expr.vaArg []) (eExprVal ap) (eCTyVal t)

private def eLocalDeclVal (d : Core.LocalDecl) : Lean.Expr :=
  mkApp3 (.const ``Core.LocalDecl.mk []) (mkStr d.name) (eCTyVal d.ty) (mkBool d.isAddressTaken)

private def collectSeqSpine (s : Core.Stmt) : Array Core.Stmt × Core.Stmt :=
  let rec go (cur : Core.Stmt) (acc : Array Core.Stmt) : Array Core.Stmt × Core.Stmt :=
    match cur with
    | .seq s1 s2 => go s2 (acc.push s1)
    | other => (acc, other)
  go s #[]

private partial def eStmtVal (s : Core.Stmt) : Lean.Expr :=
  match s with
  | .skip => .const ``Core.Stmt.skip []
  | .seq _ _ =>
    let (heads, last) := collectSeqSpine s
    let lastE := eStmtVal last
    heads.reverse.foldl (fun acc h => mkApp2 (.const ``Core.Stmt.seq []) (eStmtVal h) acc) lastE
  | .scope ds b => mkApp2 (.const ``Core.Stmt.scope []) (mkList eLocalDecl (ds.map eLocalDeclVal)) (eStmtVal b)
  | .setLocal n e => mkApp2 (.const ``Core.Stmt.setLocal []) (mkStr n) (eExprVal e)
  | .load d a t => mkApp3 (.const ``Core.Stmt.load []) (mkStr d) (eExprVal a) (eCTyVal t)
  | .store a t v => mkApp3 (.const ``Core.Stmt.store []) (eExprVal a) (eCTyVal t) (eExprVal v)
  | .loadBitfield d b tag f => mkApp4 (.const ``Core.Stmt.loadBitfield []) (mkStr d) (eExprVal b) (mkStr tag) (mkStr f)
  | .storeBitfield b tag f v => mkApp4 (.const ``Core.Stmt.storeBitfield []) (eExprVal b) (mkStr tag) (mkStr f) (eExprVal v)
  | .sealLocal n => mkApp (.const ``Core.Stmt.sealLocal []) (mkStr n)
  | .call d c as => mkApp3 (.const ``Core.Stmt.call []) (mkOpt eStr (d.map mkStr)) (eExprVal c) (mkList eExpr (as.map eExprVal))
  | .ifElse c t e => mkApp3 (.const ``Core.Stmt.ifElse []) (eExprVal c) (eStmtVal t) (eStmtVal e)
  | .switchStmt c cs => mkApp2 (.const ``Core.Stmt.switchStmt []) (eExprVal c) (eStmtVal cs)
  | .switchCase k b n => mkApp3 (.const ``Core.Stmt.switchCase []) (mkOpt eInt (k.map mkInt)) (eStmtVal b) (eStmtVal n)
  | .whileLoop c b => mkApp2 (.const ``Core.Stmt.whileLoop []) (eExprVal c) (eStmtVal b)
  | .breakStmt => .const ``Core.Stmt.breakStmt []
  | .continueStmt => .const ``Core.Stmt.continueStmt []
  | .gotoStmt l => mkApp (.const ``Core.Stmt.gotoStmt []) (mkStr l)
  | .labelStmt l b => mkApp2 (.const ``Core.Stmt.labelStmt []) (mkStr l) (eStmtVal b)
  | .returnStmt o => mkApp (.const ``Core.Stmt.returnStmt []) (mkOpt eExpr (o.map eExprVal))

private def collectGlobalInitCons (g : GlobalInit) : Array GlobalInit × GlobalInit :=
  let rec go (cur : GlobalInit) (acc : Array GlobalInit) : Array GlobalInit × GlobalInit :=
    match cur with
    | .cons h t => go t (acc.push h)
    | other => (acc, other)
  go g #[]

private partial def eGlobalInitVal (g : GlobalInit) : Lean.Expr :=
  match g with
  | .zero => .const ``GlobalInit.zero []
  | .expr e => mkApp (.const ``GlobalInit.expr []) (eExprVal e)
  | .nil => .const ``GlobalInit.nil []
  | .cons _ _ =>
    let (heads, tail) := collectGlobalInitCons g
    let tailE := eGlobalInitVal tail
    heads.reverse.foldl (fun acc h => mkApp2 (.const ``GlobalInit.cons []) (eGlobalInitVal h) acc) tailE
  | .unionField f v => mkApp2 (.const ``GlobalInit.unionField []) (mkStr f) (eGlobalInitVal v)

private def eFieldLayoutVal (f : FieldLayout) : Lean.Expr :=
  let boTy := mkApp2 (.const ``Prod [0, 0]) eNat eNat
  let bo := mkOpt boTy (f.bitOffset?.map fun (a, b) => mkProd eNat eNat (mkNat a) (mkNat b))
  mkApp4 (.const ``FieldLayout.mk []) (mkStr f.name) (mkNat f.offset) (eCTyVal f.ty) bo

private def eRecordLayoutVal (r : RecordLayout) : Lean.Expr :=
  mkApp5 (.const ``RecordLayout.mk []) (mkStr r.tag) (mkBool r.isUnion) (mkNat r.size) (mkNat r.align)
    (mkList eFieldLayout (r.fields.map eFieldLayoutVal))

private def eGlobalDefVal (g : GlobalDef) : Lean.Expr :=
  let listU8 := mkApp (.const ``List [0]) eUInt8
  mkApp5 (.const ``GlobalDef.mk []) (eSymRef g.sym) (eCTyVal g.ty) (mkBool g.isConst)
    (mkOpt listU8 (g.initBytes?.map fun bs => mkList eUInt8 (bs.map mkUInt8)))
    (mkOpt (.const ``GlobalInit []) (g.init?.map eGlobalInitVal))

private def eFnDefVal (f : FnDef) : Lean.Expr :=
  let paramTy := mkApp2 (.const ``Prod [0, 0]) eStr eCTy
  let ps := mkList paramTy (f.params.map fun (n, t) => mkProd eStr eCTy (mkStr n) (eCTyVal t))
  mkApp6 (.const ``FnDef.mk []) (eSymRef f.sym) (eCTyVal f.retTy) ps (mkBool f.variadic)
    (mkList eLocalDecl (f.locals.map eLocalDeclVal)) (eStmtVal f.body)

private def eFnProtoVal (p : FnProto) : Lean.Expr :=
  mkApp4 (.const ``FnProto.mk []) (eSymRef p.sym) (eCTyVal p.retTy)
    (mkList eCTy (p.params.map eCTyVal)) (mkBool p.variadic)

/-- Build the concrete kernel `Lean.Expr` for `Core.TranslationUnit`. -/
def tuToExpr (tu : TranslationUnit) : Lean.Expr :=
  let caTy := mkApp2 (.const ``Prod [0, 0]) eStr eInt
  let cas := mkList caTy (tu.constAsserts.map fun (k, v) => mkProd eStr eInt (mkStr k) (mkInt v))
  mkAppN (.const ``TranslationUnit.mk [])
    #[mkStr tu.tuId, mkStr tu.cFile, mkList eStr (tu.includes.map mkStr),
      mkList eRecordLayout (tu.tags.map eRecordLayoutVal),
      mkList eGlobalDef (tu.globals.map eGlobalDefVal),
      mkList eFnDef (tu.fns.map eFnDefVal),
      mkList eFnProto (tu.extProtos.map eFnProtoVal), cas]

/-! ## Exact Inverse: Decode Kernel `Lean.Expr` Back to `Core.TranslationUnit` -/

private def dStr : Lean.Expr → Except String String
  | .lit (.strVal s) => .ok s
  | e => .error s!"expected String literal, got {e.getAppFn}"

private def dNat : Lean.Expr → Except String Nat
  | .lit (.natVal n) => .ok n
  | e =>
    match e.getAppFn, e.getAppArgs with
    | .const ``OfNat.ofNat _, #[_, .lit (.natVal n), _] => .ok n
    | _, _ => .error s!"expected Nat literal, got {e.getAppFn}"

private def dBool : Lean.Expr → Except String Bool
  | .const ``Bool.true _ => .ok true
  | .const ``Bool.false _ => .ok false
  | e => .error s!"expected Bool, got {e.getAppFn}"

private partial def dInt (e : Lean.Expr) : Except String Int :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Int.ofNat _, #[a] => Int.ofNat <$> dNat a
  | .const ``Int.negSucc _, #[a] => Int.negSucc <$> dNat a
  | .const ``OfNat.ofNat _, #[_, a, _] => Int.ofNat <$> dNat a
  | .const ``Neg.neg _, #[_, _, a] => (fun x => -x) <$> dInt a
  | _, _ => .error s!"expected Int, got {e.getAppFn}"

private def dUInt8 (e : Lean.Expr) : Except String UInt8 :=
  match e.getAppFn, e.getAppArgs with
  | .const ``UInt8.ofNat _, #[a] => UInt8.ofNat <$> dNat a
  | .const ``OfNat.ofNat _, #[_, a, _] => UInt8.ofNat <$> dNat a
  | _, _ => .error s!"expected UInt8, got {e.getAppFn}"

private def dUInt64 (e : Lean.Expr) : Except String UInt64 :=
  match e.getAppFn, e.getAppArgs with
  | .const ``UInt64.ofNat _, #[a] => UInt64.ofNat <$> dNat a
  | .const ``OfNat.ofNat _, #[_, a, _] => UInt64.ofNat <$> dNat a
  | _, _ => .error s!"expected UInt64, got {e.getAppFn}"

private partial def dList {α : Type} (f : Lean.Expr → Except String α) (e : Lean.Expr) : Except String (List α) :=
  let rec go (cur : Lean.Expr) (acc : Array α) : Except String (List α) :=
    match cur.getAppFn, cur.getAppArgs with
    | .const ``List.nil _, _ => .ok acc.toList
    | .const ``List.cons _, #[_, h, t] => do
      let v ← f h
      go t (acc.push v)
    | fn, _ => .error s!"expected List, got {fn}"
  go e #[]

private def dOpt {α : Type} (f : Lean.Expr → Except String α) (e : Lean.Expr) : Except String (Option α) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Option.none _, _ => .ok none
  | .const ``Option.some _, #[_, a] => some <$> f a
  | fn, _ => .error s!"expected Option, got {fn}"

private def dProd {α β : Type} (f : Lean.Expr → Except String α) (g : Lean.Expr → Except String β)
    (e : Lean.Expr) : Except String (α × β) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Prod.mk _, #[_, _, a, b] => return (← f a, ← g b)
  | fn, _ => .error s!"expected Prod.mk, got {fn}"

private def dIntKind : Lean.Expr → Except String IntKind
  | .const ``IntKind.i8 _ => .ok .i8 | .const ``IntKind.u8 _ => .ok .u8
  | .const ``IntKind.i16 _ => .ok .i16 | .const ``IntKind.u16 _ => .ok .u16
  | .const ``IntKind.i32 _ => .ok .i32 | .const ``IntKind.u32 _ => .ok .u32
  | .const ``IntKind.i64 _ => .ok .i64 | .const ``IntKind.u64 _ => .ok .u64
  | .const ``IntKind.i128 _ => .ok .i128 | .const ``IntKind.u128 _ => .ok .u128
  | e => .error s!"expected IntKind, got {e.getAppFn}"

private def dFloatKind : Lean.Expr → Except String FloatKind
  | .const ``FloatKind.f32 _ => .ok .f32 | .const ``FloatKind.f64 _ => .ok .f64
  | e => .error s!"expected FloatKind, got {e.getAppFn}"

private def dSymRef (e : Lean.Expr) : Except String SymRef :=
  match e.getAppFn, e.getAppArgs with
  | .const ``SymRef.mk _, #[tu, nm] => return { tu? := ← dOpt dStr tu, name := ← dStr nm }
  | fn, _ => .error s!"expected SymRef.mk, got {fn}"

private partial def dCTy (e : Lean.Expr) : Except String CTy :=
  match e.getAppFn, e.getAppArgs with
  | .const ``CTy.void _, _ => .ok .void
  | .const ``CTy.bool _, _ => .ok .bool
  | .const ``CTy.int _, #[k] => .int <$> dIntKind k
  | .const ``CTy.flt _, #[k] => .flt <$> dFloatKind k
  | .const ``CTy.ptr _, #[t] => .ptr <$> dCTy t
  | .const ``CTy.fnPtr _, #[r, ps, va] => return .fnPtr (← dCTy r) (← dList dCTy ps) (← dBool va)
  | .const ``CTy.array _, #[t, n] => return .array (← dCTy t) (← dNat n)
  | .const ``CTy.structTy _, #[s] => .structTy <$> dStr s
  | .const ``CTy.unionTy _, #[s] => .unionTy <$> dStr s
  | .const ``CTy.const_ _, #[t] => .const_ <$> dCTy t
  | fn, _ => .error s!"expected CTy, got {fn}"

private def dUnOp : Lean.Expr → Except String UnOp
  | .const ``UnOp.neg _ => .ok .neg | .const ``UnOp.bitNot _ => .ok .bitNot
  | .const ``UnOp.logNot _ => .ok .logNot
  | e => .error s!"expected UnOp, got {e.getAppFn}"

private def dBinOp : Lean.Expr → Except String BinOp
  | .const ``BinOp.add _ => .ok .add | .const ``BinOp.sub _ => .ok .sub
  | .const ``BinOp.mul _ => .ok .mul | .const ``BinOp.div _ => .ok .div
  | .const ``BinOp.mod _ => .ok .mod | .const ``BinOp.bitAnd _ => .ok .bitAnd
  | .const ``BinOp.bitOr _ => .ok .bitOr | .const ``BinOp.bitXor _ => .ok .bitXor
  | .const ``BinOp.shl _ => .ok .shl | .const ``BinOp.shr _ => .ok .shr
  | .const ``BinOp.eq _ => .ok .eq | .const ``BinOp.ne _ => .ok .ne
  | .const ``BinOp.lt _ => .ok .lt | .const ``BinOp.le _ => .ok .le
  | .const ``BinOp.gt _ => .ok .gt | .const ``BinOp.ge _ => .ok .ge
  | e => .error s!"expected BinOp, got {e.getAppFn}"

private partial def dExpr (e : Lean.Expr) : Except String Core.Expr :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Core.Expr.intLit _, #[k, v] => return .intLit (← dIntKind k) (← dInt v)
  | .const ``Core.Expr.fltLit _, #[k, b] => return .fltLit (← dFloatKind k) (← dUInt64 b)
  | .const ``Core.Expr.nullPtr _, #[t] => .nullPtr <$> dCTy t
  | .const ``Core.Expr.var _, #[n, t] => return .var (← dStr n) (← dCTy t)
  | .const ``Core.Expr.addrOfLocal _, #[n, t] => return .addrOfLocal (← dStr n) (← dCTy t)
  | .const ``Core.Expr.addrOfGlobal _, #[s, t] => return .addrOfGlobal (← dSymRef s) (← dCTy t)
  | .const ``Core.Expr.addrOfFn _, #[s, r, ps, va] =>
    return .addrOfFn (← dSymRef s) (← dCTy r) (← dList dCTy ps) (← dBool va)
  | .const ``Core.Expr.strLit _, #[bs] => .strLit <$> dList dUInt8 bs
  | .const ``Core.Expr.unary _, #[op, a, t] => return .unary (← dUnOp op) (← dExpr a) (← dCTy t)
  | .const ``Core.Expr.binary _, #[op, l, r, t] =>
    return .binary (← dBinOp op) (← dExpr l) (← dExpr r) (← dCTy t)
  | .const ``Core.Expr.ptrAdd _, #[b, et, i] => return .ptrAdd (← dExpr b) (← dCTy et) (← dExpr i)
  | .const ``Core.Expr.ptrDiff _, #[l, r, et] => return .ptrDiff (← dExpr l) (← dExpr r) (← dCTy et)
  | .const ``Core.Expr.fieldAddr _, #[b, tag, fld] =>
    return .fieldAddr (← dExpr b) (← dStr tag) (← dStr fld)
  | .const ``Core.Expr.cast _, #[t, a] => return .cast (← dCTy t) (← dExpr a)
  | .const ``Core.Expr.vaArg _, #[ap, t] => return .vaArg (← dExpr ap) (← dCTy t)
  | fn, _ => .error s!"expected Core.Expr, got {fn}"

private def dLocalDecl (e : Lean.Expr) : Except String Core.LocalDecl :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Core.LocalDecl.mk _, #[n, t, at_] =>
    return { name := ← dStr n, ty := ← dCTy t, isAddressTaken := ← dBool at_ }
  | fn, _ => .error s!"expected Core.LocalDecl.mk, got {fn}"

private partial def dStmt (e : Lean.Expr) : Except String Core.Stmt :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Core.Stmt.skip _, _ => .ok .skip
  | .const ``Core.Stmt.seq _, #[s1, s2] =>
    let rec go (cur : Lean.Expr) (acc : Array Core.Stmt) : Except String Core.Stmt :=
      match cur.getAppFn, cur.getAppArgs with
      | .const ``Core.Stmt.seq _, #[a, b] => do
        let sa ← dStmt a
        go b (acc.push sa)
      | _, _ => do
        let last ← dStmt cur
        return acc.reverse.foldl (fun t h => .seq h t) last
    do
      let sa ← dStmt s1
      go s2 #[sa]
  | .const ``Core.Stmt.scope _, #[ds, b] => return .scope (← dList dLocalDecl ds) (← dStmt b)
  | .const ``Core.Stmt.setLocal _, #[n, rhs] => return .setLocal (← dStr n) (← dExpr rhs)
  | .const ``Core.Stmt.load _, #[d, a, t] => return .load (← dStr d) (← dExpr a) (← dCTy t)
  | .const ``Core.Stmt.store _, #[a, t, v] => return .store (← dExpr a) (← dCTy t) (← dExpr v)
  | .const ``Core.Stmt.loadBitfield _, #[d, b, tag, f] =>
    return .loadBitfield (← dStr d) (← dExpr b) (← dStr tag) (← dStr f)
  | .const ``Core.Stmt.storeBitfield _, #[b, tag, f, v] =>
    return .storeBitfield (← dExpr b) (← dStr tag) (← dStr f) (← dExpr v)
  | .const ``Core.Stmt.sealLocal _, #[n] => .sealLocal <$> dStr n
  | .const ``Core.Stmt.call _, #[d, c, as] =>
    return .call (← dOpt dStr d) (← dExpr c) (← dList dExpr as)
  | .const ``Core.Stmt.ifElse _, #[c, t, el] =>
    return .ifElse (← dExpr c) (← dStmt t) (← dStmt el)
  | .const ``Core.Stmt.switchStmt _, #[c, cs] => return .switchStmt (← dExpr c) (← dStmt cs)
  | .const ``Core.Stmt.switchCase _, #[k, b, n] =>
    return .switchCase (← dOpt dInt k) (← dStmt b) (← dStmt n)
  | .const ``Core.Stmt.whileLoop _, #[c, b] => return .whileLoop (← dExpr c) (← dStmt b)
  | .const ``Core.Stmt.breakStmt _, _ => .ok .breakStmt
  | .const ``Core.Stmt.continueStmt _, _ => .ok .continueStmt
  | .const ``Core.Stmt.gotoStmt _, #[l] => .gotoStmt <$> dStr l
  | .const ``Core.Stmt.labelStmt _, #[l, b] => return .labelStmt (← dStr l) (← dStmt b)
  | .const ``Core.Stmt.returnStmt _, #[o] => .returnStmt <$> dOpt dExpr o
  | fn, _ => .error s!"expected Core.Stmt, got {fn}"

private partial def dGlobalInit (e : Lean.Expr) : Except String GlobalInit :=
  match e.getAppFn, e.getAppArgs with
  | .const ``GlobalInit.zero _, _ => .ok .zero
  | .const ``GlobalInit.expr _, #[x] => .expr <$> dExpr x
  | .const ``GlobalInit.nil _, _ => .ok .nil
  | .const ``GlobalInit.cons _, #[h, t] =>
    let rec go (cur : Lean.Expr) (acc : Array GlobalInit) : Except String GlobalInit :=
      match cur.getAppFn, cur.getAppArgs with
      | .const ``GlobalInit.cons _, #[a, b] => do
        let ga ← dGlobalInit a
        go b (acc.push ga)
      | _, _ => do
        let last ← dGlobalInit cur
        return acc.reverse.foldl (fun tl hd => .cons hd tl) last
    do
      let gh ← dGlobalInit h
      go t #[gh]
  | .const ``GlobalInit.unionField _, #[f, v] => return .unionField (← dStr f) (← dGlobalInit v)
  | fn, _ => .error s!"expected GlobalInit, got {fn}"

private def dFieldLayout (e : Lean.Expr) : Except String FieldLayout :=
  match e.getAppFn, e.getAppArgs with
  | .const ``FieldLayout.mk _, #[n, off, t, bo] =>
    return { name := ← dStr n, offset := ← dNat off, ty := ← dCTy t, bitOffset? := ← dOpt (dProd dNat dNat) bo }
  | fn, _ => .error s!"expected FieldLayout.mk, got {fn}"

private def dRecordLayout (e : Lean.Expr) : Except String RecordLayout :=
  match e.getAppFn, e.getAppArgs with
  | .const ``RecordLayout.mk _, #[tag, iu, sz, al, fs] =>
    return { tag := ← dStr tag, isUnion := ← dBool iu, size := ← dNat sz, align := ← dNat al, fields := ← dList dFieldLayout fs }
  | fn, _ => .error s!"expected RecordLayout.mk, got {fn}"

private def dGlobalDef (e : Lean.Expr) : Except String GlobalDef :=
  match e.getAppFn, e.getAppArgs with
  | .const ``GlobalDef.mk _, #[sym, ty, ic, ib, init] =>
    return { sym := ← dSymRef sym, ty := ← dCTy ty, isConst := ← dBool ic,
             initBytes? := ← dOpt (dList dUInt8) ib, init? := ← dOpt dGlobalInit init }
  | fn, _ => .error s!"expected GlobalDef.mk, got {fn}"

private def dFnDef (e : Lean.Expr) : Except String FnDef :=
  match e.getAppFn, e.getAppArgs with
  | .const ``FnDef.mk _, #[sym, rt, ps, va, ls, b] =>
    return { sym := ← dSymRef sym, retTy := ← dCTy rt, params := ← dList (dProd dStr dCTy) ps,
             variadic := ← dBool va, locals := ← dList dLocalDecl ls, body := ← dStmt b }
  | fn, _ => .error s!"expected FnDef.mk, got {fn}"

private def dFnProto (e : Lean.Expr) : Except String FnProto :=
  match e.getAppFn, e.getAppArgs with
  | .const ``FnProto.mk _, #[sym, rt, ps, va] =>
    return { sym := ← dSymRef sym, retTy := ← dCTy rt, params := ← dList dCTy ps, variadic := ← dBool va }
  | fn, _ => .error s!"expected FnProto.mk, got {fn}"

/-- Decode a kernel `Lean.Expr` of type `Core.TranslationUnit` back into `Core.TranslationUnit`. -/
def exprToTU (e : Lean.Expr) : Except String TranslationUnit :=
  match e.getAppFn, e.getAppArgs with
  | .const ``TranslationUnit.mk _, #[tid, cf, incs, tags, globs, fns, exts, cas] =>
    return {
      tuId := ← dStr tid
      cFile := ← dStr cf
      includes := ← dList dStr incs
      tags := ← dList dRecordLayout tags
      globals := ← dList dGlobalDef globs
      fns := ← dList dFnDef fns
      extProtos := ← dList dFnProto exts
      constAsserts := ← dList (dProd dStr dInt) cas
    }
  | fn, _ => .error s!"expected TranslationUnit.mk, got {fn}"

/-- Extract a kernel-typechecked `Core.TranslationUnit` definition directly from an `Environment`. -/
def loadTuFromEnv (env : Environment) (declName : Name) : Except String TranslationUnit :=
  match env.find? declName with
  | some (.defnInfo di) => exprToTU di.value
  | some _ => .error s!"`{declName}` is not a definition"
  | none => .error s!"`{declName}` not found in environment"

/-- Compile-time command inserting a kernel-checked `Core.TranslationUnit` directly from
inline compact Core-IR JSON (zero Lean syntax elaboration, zero C codegen, zero TCB axioms). -/
elab "core_tu " id:ident json:str : command => do
  match CoreLoader.Json.parseTU json.getString with
  | .error err => throwError s!"core_tu JSON parse failed: {err}"
  | .ok tu =>
    let declName := (← getCurrNamespace) ++ id.getId
    let decl := Declaration.defnDecl {
      name := declName
      levelParams := []
      type := .const ``Core.TranslationUnit []
      value := tuToExpr tu
      hints := .regular 0
      safety := .safe
    }
    Elab.Command.liftCoreM do
      addDecl decl
      modifyEnv fun env => Lean.addNoncomputable env declName

/-- Collect every global-linkage (`tu? = none`) symbol name referenced inside a `Core.Expr`. -/
private partial def collectExprGlobalRefs (e : Core.Expr) (acc : Array String) : Array String :=
  match e with
  | .addrOfGlobal s _ | .addrOfFn s _ _ _ =>
    if s.tu?.isNone then acc.push s.name else acc
  | .unary _ a _ | .cast _ a | .fieldAddr a _ _ | .vaArg a _ =>
    collectExprGlobalRefs a acc
  | .binary _ l r _ | .ptrAdd l _ r | .ptrDiff l r _ =>
    collectExprGlobalRefs r (collectExprGlobalRefs l acc)
  | _ => acc

/-- Collect every global-linkage symbol name referenced inside a `Core.Stmt`. -/
private partial def collectStmtGlobalRefs (s : Core.Stmt) (acc : Array String) : Array String :=
  match s with
  | .skip | .sealLocal _ | .breakStmt | .continueStmt | .gotoStmt _ => acc
  | .seq a b => collectStmtGlobalRefs b (collectStmtGlobalRefs a acc)
  | .scope _ b | .labelStmt _ b => collectStmtGlobalRefs b acc
  | .setLocal _ e => collectExprGlobalRefs e acc
  | .load _ a _ | .loadBitfield _ a _ _ => collectExprGlobalRefs a acc
  | .store a _ v | .storeBitfield a _ _ v =>
    collectExprGlobalRefs v (collectExprGlobalRefs a acc)
  | .call _ c args =>
    let acc1 := collectExprGlobalRefs c acc
    args.foldl (fun a e => collectExprGlobalRefs e a) acc1
  | .ifElse c t e =>
    collectStmtGlobalRefs e (collectStmtGlobalRefs t (collectExprGlobalRefs c acc))
  | .switchStmt c b | .whileLoop c b =>
    collectStmtGlobalRefs b (collectExprGlobalRefs c acc)
  | .switchCase _ b n =>
    collectStmtGlobalRefs n (collectStmtGlobalRefs b acc)
  | .returnStmt o =>
    match o with
    | some e => collectExprGlobalRefs e acc
    | none => acc

/-- Collect every global-linkage symbol name referenced inside a `Core.GlobalInit`. -/
private partial def collectGlobalInitRefs (gi : GlobalInit) (acc : Array String) : Array String :=
  match gi with
  | .zero | .nil => acc
  | .expr e => collectExprGlobalRefs e acc
  | .cons h t => collectGlobalInitRefs t (collectGlobalInitRefs h acc)
  | .unionField _ v => collectGlobalInitRefs v acc

/-- Collect all global-linkage symbol names referenced by a `Core.TranslationUnit`. -/
private def collectTuGlobalRefs (tu : TranslationUnit) : Array String :=
  let a0 : Array String := tu.extProtos.foldl (fun a ep =>
    if ep.sym.tu?.isNone then a.push ep.sym.name else a) #[]
  let a1 := tu.globals.foldl (fun a g =>
    match g.init? with
    | some gi => collectGlobalInitRefs gi a
    | none => a) a0
  tu.fns.foldl (fun a f => collectStmtGlobalRefs f.body a) a1

/-- Indexed static library archive of kernel-verified `.olean` `Core.TranslationUnit`s
(e.g. `Musl.All`), supporting POSIX `ld -lc` demand-driven transitive symbol resolution. -/
structure LibArchive where
  tus : Array TranslationUnit
  symToTus : Std.TreeMap String (List Nat)
  tuRefs : Array (Array String)

/-- Empty library archive. -/
def LibArchive.empty : LibArchive :=
  { tus := #[], symToTus := {}, tuRefs := #[] }

/-- Read all kernel-verified `*.tu` `Core.TranslationUnit` constants directly from compiled `.olean`
modules under `codePrefix` reachable from `modName`, without importing gigabytes of `Lean`/`Init`
compiler environments. -/
private def readTUsFromOLeans (modName : Name) (codePrefix : String) :
    IO (Except String (Array (Name × TranslationUnit))) := do
  initSearchPath (← findSysroot)
  let localLib : System.FilePath := ".lake/build/lib/lean"
  if ← localLib.isDir then
    let cur ← searchPathRef.get
    if !cur.contains localLib then
      searchPathRef.set (localLib :: cur)
  let pfxDot := codePrefix ++ "."
  let matchesScope (m : Name) : Bool :=
    let s := m.toString
    m == modName || s == codePrefix || s.startsWith pfxDot
  let mut visited : NameSet := {}
  let mut queue : List Name := [modName]
  let mut tus : Array (Name × TranslationUnit) := #[]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if visited.contains m || !matchesScope m then continue
      visited := visited.insert m
      let olean ← findOLean m
      let (md, _) ← readModuleData olean
      for imp in md.imports do
        let dep := imp.module
        if !visited.contains dep && matchesScope dep then
          queue := dep :: queue
      let nConsts := min md.constNames.size md.constants.size
      for i in [:nConsts] do
        let cname := md.constNames[i]!
        let ns := cname.toString
        if ns.startsWith pfxDot && ns.endsWith ".tu" then
          match md.constants[i]! with
          | .defnInfo di =>
            if di.type == .const ``Core.TranslationUnit [] then
              match exprToTU di.value with
              | .ok tu => tus := tus.push (cname, tu)
              | .error err =>
                return .error s!"failed to decode `{cname}` from .olean `{olean}`: {err}"
          | _ => pure ()
  return .ok tus

/-- Load all kernel-verified `*.tu` constants under `codePrefix` from compiled `.olean` module
`modName` into an indexed `LibArchive`. -/
def loadLibArchive (modName : Name) (codePrefix : String) : IO (Except String LibArchive) := do
  match ← readTUsFromOLeans modName codePrefix with
  | .error err => return .error err
  | .ok raw =>
    let sorted := raw.qsort fun a b => a.1.toString < b.1.toString
    let mut tus : Array TranslationUnit := #[]
    let mut symToTus : Std.TreeMap String (List Nat) := {}
    let mut tuRefs : Array (Array String) := #[]
    for (_, tu) in sorted do
      let idx := tus.size
      tus := tus.push tu
      for f in tu.fns do
        if f.sym.tu?.isNone then
          let prev := (symToTus[f.sym.name]?).getD []
          if !prev.contains idx then
            symToTus := symToTus.insert f.sym.name (prev ++ [idx])
      for g in tu.globals do
        if g.sym.tu?.isNone then
          let prev := (symToTus[g.sym.name]?).getD []
          if !prev.contains idx then
            symToTus := symToTus.insert g.sym.name (prev ++ [idx])
      tuRefs := tuRefs.push (collectTuGlobalRefs tu)
    return .ok { tus, symToTus, tuRefs }

/-! ## Record types are local to a translation unit

A C record type has no linkage: two units may complete one tag differently (mbedTLS declares a
`psa_global_data_t` in two files; its `MBEDTLS_PRIVATE` members are named differently inside and
outside the library; musl's public `struct _IO_FILE { char __x; }` stands for the real one).
`Core.Program.tags` is one environment by tag name, so the linker gives a unit's record a name of
its own when it differs from the record already linked under that tag, and rewrites the unit to
that name. Only objects have a layout: the pointee of a pointer type keeps its C tag, so a
function type whose parameters point to such a record is the same type in every unit.

## `static` symbols are local to a translation unit

A symbol with internal linkage is named by its unit (`SymRef.tu? = some tuId`), and `tuId` is the
base name of the source file. Two units of one link can have the same base name (curl-core with
its libraries and musl links two `base64.c`, two `md5.c`, two `strerror.c`, …), and their
`static` objects and functions of one name are different entities (C17 6.2.2p3). Under one unit
name the first definition would win and the later unit would call the earlier unit's function
and share its object. So the linker gives every unit whose name is already taken a unit name of
its own (`freshUnitName`) and rewrites the unit's `static` symbols to it. -/

private abbrev TagRenaming := Std.TreeMap String String

/-- What the linker renames in one unit: the records that stay its own, and the unit name of its
`static` symbols (`(tuId, own name)`) when an earlier unit has the same `tuId`. -/
private structure Renaming where
  tags : TagRenaming := {}
  unit? : Option (String × String) := none

private def Renaming.isEmpty (ren : Renaming) : Bool := ren.tags.isEmpty && ren.unit?.isNone

private def Renaming.tag (ren : Renaming) (t : String) : String := (ren.tags[t]?).getD t

private def Renaming.sym (ren : Renaming) (s : SymRef) : SymRef :=
  match ren.unit? with
  | some (old, own) => if s.tu? == some old then { s with tu? := some own } else s
  | none => s

/-- A value of this type holds, not behind a pointer, a record that `ren` renames. -/
private partial def embedsRenamed (ren : TagRenaming) : CTy → Bool
  | .structTy t | .unionTy t => ren.contains t
  | .array t _ | .const_ t => embedsRenamed ren t
  | _ => false

private partial def renTy (ren : Renaming) : CTy → CTy
  | .structTy t => .structTy (ren.tag t)
  | .unionTy t => .unionTy (ren.tag t)
  | .array t n => .array (renTy ren t) n
  | .const_ t => .const_ (renTy ren t)
  | .fnPtr r ps va => .fnPtr (renTy ren r) (ps.map (renTy ren)) va
  | t => t

private partial def renExpr (ren : Renaming) : Core.Expr → Core.Expr
  | .var n t => .var n (renTy ren t)
  | .addrOfLocal n t => .addrOfLocal n (renTy ren t)
  | .addrOfGlobal s t => .addrOfGlobal (ren.sym s) (renTy ren t)
  | .addrOfFn s r ps va => .addrOfFn (ren.sym s) (renTy ren r) (ps.map (renTy ren)) va
  | .unary op a t => .unary op (renExpr ren a) (renTy ren t)
  | .binary op l r t => .binary op (renExpr ren l) (renExpr ren r) (renTy ren t)
  | .ptrAdd b et i => .ptrAdd (renExpr ren b) (renTy ren et) (renExpr ren i)
  | .ptrDiff l r et => .ptrDiff (renExpr ren l) (renExpr ren r) (renTy ren et)
  | .fieldAddr b tag fld => .fieldAddr (renExpr ren b) (ren.tag tag) fld
  | .cast t a => .cast (renTy ren t) (renExpr ren a)
  | .vaArg ap t => .vaArg (renExpr ren ap) (renTy ren t)
  | e => e

private def renDecl (ren : Renaming) (d : Core.LocalDecl) : Core.LocalDecl :=
  { d with ty := renTy ren d.ty }

private partial def renStmt (ren : Renaming) : Core.Stmt → Core.Stmt
  | .seq a b => .seq (renStmt ren a) (renStmt ren b)
  | .scope ds b => .scope (ds.map (renDecl ren)) (renStmt ren b)
  | .setLocal n e => .setLocal n (renExpr ren e)
  | .load d a t => .load d (renExpr ren a) (renTy ren t)
  | .store a t v => .store (renExpr ren a) (renTy ren t) (renExpr ren v)
  | .loadBitfield d b tag fld => .loadBitfield d (renExpr ren b) (ren.tag tag) fld
  | .storeBitfield b tag fld v => .storeBitfield (renExpr ren b) (ren.tag tag) fld (renExpr ren v)
  | .call d c as => .call d (renExpr ren c) (as.map (renExpr ren))
  | .ifElse c t e => .ifElse (renExpr ren c) (renStmt ren t) (renStmt ren e)
  | .switchStmt c cs => .switchStmt (renExpr ren c) (renStmt ren cs)
  | .switchCase v b n => .switchCase v (renStmt ren b) (renStmt ren n)
  | .whileLoop c b => .whileLoop (renExpr ren c) (renStmt ren b)
  | .labelStmt l b => .labelStmt l (renStmt ren b)
  | .returnStmt v => .returnStmt (v.map (renExpr ren))
  | s => s

private partial def renInit (ren : Renaming) : GlobalInit → GlobalInit
  | .expr e => .expr (renExpr ren e)
  | .cons h t => .cons (renInit ren h) (renInit ren t)
  | .unionField f v => .unionField f (renInit ren v)
  | g => g

/-- The records of `tu` (unit number `idx` of the link) that are not the records `tags` already
holds under their tags, each with its own name: those that differ, and those that hold one of
them by value. -/
private def localRecords (tags : Core.TypeEnv) (idx : Nat) (tu : TranslationUnit) :
    TagRenaming := Id.run do
  let own (t : String) : String := s!"{t}@{idx}.{tu.tuId}"
  let mut ren : TagRenaming := {}
  for r in tu.tags do
    if (tags[r.tag]?).any (· != r) then ren := ren.insert r.tag (own r.tag)
  let mut grew := !ren.isEmpty
  while grew do
    grew := false
    for r in tu.tags do
      if !ren.contains r.tag && r.fields.any (fun f => embedsRenamed ren f.ty) then
        ren := ren.insert r.tag (own r.tag)
        grew := true
  return ren

private def renTU (ren : Renaming) (tu : TranslationUnit) : TranslationUnit :=
  { tu with
    tuId := match ren.unit? with
      | some (_, own) => own
      | none => tu.tuId
    tags := tu.tags.map fun r =>
      { r with tag := ren.tag r.tag, fields := r.fields.map fun f => { f with ty := renTy ren f.ty } }
    globals := tu.globals.map fun g =>
      { g with sym := ren.sym g.sym, ty := renTy ren g.ty, init? := g.init?.map (renInit ren) }
    fns := tu.fns.map fun f =>
      { f with sym := ren.sym f.sym, retTy := renTy ren f.retTy
               params := f.params.map fun p => (p.1, renTy ren p.2)
               locals := f.locals.map (renDecl ren), body := renStmt ren f.body }
    extProtos := tu.extProtos.map fun p =>
      { p with sym := ren.sym p.sym, retTy := renTy ren p.retTy, params := p.params.map (renTy ren) } }

/-- A unit name no unit of the link has: `base`, primed until it is not in `taken`. -/
private partial def freshUnitName (taken : Std.TreeSet String) (base : String) : String :=
  if taken.contains base then freshUnitName taken (base ++ "'") else base

/-- Link an array of `TranslationUnit`s into a `Core.Program`, giving earlier TUs priority on
symbols with external linkage and preferring initialized globals over tentative declarations. A
unit's records that differ from the ones linked before it stay its own (`localRecords`), and so
do its `static` symbols when an earlier unit has the same `tuId` (`freshUnitName`). -/
def linkTUArray (tus : Array TranslationUnit) : Core.Program := Id.run do
  let mut unitNames : Std.TreeSet String := tus.foldl (fun s tu => s.insert tu.tuId) {}
  let mut linkedIds : Std.TreeSet String := {}
  let mut tags : Core.TypeEnv := {}
  let mut globalsMap : Std.TreeMap Core.SymRef Core.GlobalDef := {}
  let mut fnsArr : Array Core.FnDef := #[]
  let mut fnIndex : Std.TreeMap Core.SymRef Core.FnDef := {}
  let mut extProtosArr : Array Core.FnProto := #[]
  for tu0 in tus, idx in [0:tus.size] do
    let mut unit? : Option (String × String) := none
    if linkedIds.contains tu0.tuId then
      let own := freshUnitName unitNames s!"{tu0.tuId}@{idx}"
      unitNames := unitNames.insert own
      unit? := some (tu0.tuId, own)
    linkedIds := linkedIds.insert tu0.tuId
    let ren : Renaming := { tags := localRecords tags idx tu0, unit? }
    let tu := if ren.isEmpty then tu0 else renTU ren tu0
    for r in tu.tags do
      tags := tags.insertIfNew r.tag r
    for g in tu.globals do
      match globalsMap[g.sym]? with
      | none => globalsMap := globalsMap.insert g.sym g
      | some prev =>
        if (g.init?.isSome || g.initBytes?.isSome) &&
           !(prev.init?.isSome || prev.initBytes?.isSome) then
          globalsMap := globalsMap.insert g.sym g
    for f in tu.fns do
      if !fnIndex.contains f.sym then
        fnIndex := fnIndex.insert f.sym f
        fnsArr := fnsArr.push f
    for ep in tu.extProtos do
      extProtosArr := extProtosArr.push ep
  let globalsList := globalsMap.toList.map (·.2)
  return {
    tags := tags
    globals := globalsList
    fns := fnsArr.toList
    fnIndex := fnIndex
    extProtos := extProtosArr.toList
  }

/-- Demand-driven POSIX `ld -lc` archive resolution: return `progTUs` followed by the
transitively referenced subset of `arch` TUs (program definitions always take precedence). -/
def LibArchive.resolveForTUs (arch : LibArchive) (progTUs : Array TranslationUnit) :
    Array TranslationUnit := Id.run do
  if arch.tus.isEmpty then return progTUs
  let mut defined : Std.TreeSet String := {}
  let mut queue : Array String := #[]
  for tu in progTUs do
    for f in tu.fns do
      if f.sym.tu?.isNone then defined := defined.insert f.sym.name
    for g in tu.globals do
      if g.sym.tu?.isNone then defined := defined.insert g.sym.name
  for tu in progTUs do
    for r in collectTuGlobalRefs tu do
      if !defined.contains r then
        queue := queue.push r
  let mut visitedSym : Std.TreeSet String := {}
  let mut pickedIdx : Std.TreeSet Nat := {}
  let mut head : Nat := 0
  let mut queuedStdioExit := false
  while head < queue.size do
    let sym := queue[head]!
    head := head + 1
    if defined.contains sym || visitedSym.contains sym then continue
    visitedSym := visitedSym.insert sym
    match arch.symToTus[sym]? with
    | none => pure ()
    | some idxs =>
      for idx in idxs do
        if !pickedIdx.contains idx then
          pickedIdx := pickedIdx.insert idx
          if !queuedStdioExit && (sym == "stdout" || sym == "stderr" || sym == "stdin" ||
              sym == "__ofl_add" || sym == "__stdio_write" || sym == "__stdout_write") then
            queuedStdioExit := true
            if !defined.contains "__stdio_exit" && !visitedSym.contains "__stdio_exit" then
              queue := queue.push "__stdio_exit"
          for dep in arch.tuRefs[idx]! do
            if !defined.contains dep && !visitedSym.contains dep then
              queue := queue.push dep
  let pickedMusl : Array TranslationUnit :=
    pickedIdx.toList.foldl (fun acc idx =>
      if h : idx < arch.tus.size then acc.push arch.tus[idx] else acc) #[]
  let muslDefinesFile :=
    pickedMusl.any (fun tu => tu.tags.any (fun r => r.tag == "_IO_FILE"))
  let progClean : Array TranslationUnit :=
    if muslDefinesFile then
      progTUs.map fun tu => { tu with tags := tu.tags.filter (fun r => r.tag != "_IO_FILE") }
    else progTUs
  return progClean ++ pickedMusl

/-- Link `progTUs` against `arch` using demand-driven archive resolution. -/
def LibArchive.linkWithTUs (arch : LibArchive) (progTUs : Array TranslationUnit) : Core.Program :=
  linkTUArray (arch.resolveForTUs progTUs)

/-- Extract a single kernel-typechecked `Core.TranslationUnit` directly from the `.olean` files
reachable from `modName` under `codePrefix` (avoids importing the full `Lean` environment). -/
def loadTuFromOLean (modName : Name) (codePrefix : String) (declName : Name) :
    IO (Except String TranslationUnit) := do
  match ← readTUsFromOLeans modName codePrefix with
  | .error err => return .error err
  | .ok tus =>
    match tus.find? (fun p => p.1 == declName) with
    | some (_, tu) => return .ok tu
    | none => return .error s!"`{declName}` not found in .olean modules under `{codePrefix}`"

/-- Load all kernel-verified `Core.TranslationUnit` constants under `codePrefix` (e.g. `Curl.Code`)
from compiled `.olean` module `modName` (e.g. `Curl.Code.All`) and link them into a `Core.Program`,
optionally resolving external libc symbols from a compiled `.olean` `LibArchive` (e.g. `Musl.All`). -/
def loadProgramFromModule (modName : Name) (codePrefix : String)
    (archive : LibArchive := LibArchive.empty) : IO (Except String Core.Program) := do
  match ← readTUsFromOLeans modName codePrefix with
  | .error err => return .error err
  | .ok raw =>
    if raw.isEmpty then
      return .error s!"no `Core.TranslationUnit` `*.tu` declarations found under `{codePrefix}` in `{modName}`"
    -- Deterministic order: non-`All` proved modules first, then `All.*` alphabetically.
    let isAll (n : Name) : Bool := (n.toString.splitOn ".All.").length > 1
    let sorted := raw.qsort fun a b =>
      match isAll a.1, isAll b.1 with
      | false, true => true
      | true, false => false
      | _, _ => a.1.toString < b.1.toString
    let progTUs : Array TranslationUnit := sorted.map (·.2)
    let resolvedTUs := archive.resolveForTUs progTUs
    let prog := linkTUArray resolvedTUs
    let muslCount := resolvedTUs.size - progTUs.size
    IO.eprintln s!"[run-curl-worker] Loaded {progTUs.size} program + {muslCount} musl kernel-verified .olean TUs from `{modName}` ({prog.fns.length} fns, {prog.globals.length} globals)"
    return .ok prog

end CoreLoader.Macro
