import Core.IR
import Core.Contract
import Core.DSL
import Logic.Interface.SepAlg

/-!
# Opaque Program-Logic Interface (`Logic.Interface.WPRules`)

Pillar 1 & 2: The hard abstraction barrier between `Semantics/` and `Projects/*/Proof/`.
- This module NEVER imports `Semantics/` or `Spec/`.
- Upper proofs are parameterized over an abstract `L : CProgramLogic`.
- Exposes:
  1. Pure mathematical expression semantics (`AbsVal`, `pureEvalExpr`, `pureCast`, `pureTruthy`);
  2. Algebraic memory & resource predicates (`PointsTo`, `AllocToken`, `StackFuel`, `SpecPre`);
  3. Structural WP rules (`wp_skip`, `wp_seq`, `wp_conseq`, `wp_frame`, `wp_setLocal`,
     `wp_if`, `wp_while`, `wp_load`, `wp_store`, `wp_call_internal`, `wp_return`);
  4. Unified DSL contract introduction rule (`contract_of_wp`) supporting both `requires`
     and non-trivial `ensures` clauses on `main` or any library function.
-/

namespace Logic.Interface

open Core

/-- Abstract pure-value projection seen by upper proofs (decoupled from `Semantics.Val`). -/
inductive AbsVal where
  | void
  | bool (b : Bool)
  | int (k : IntKind) (v : Int)
  | flt (k : FloatKind) (bits : UInt64)
  | ptr (blk : Nat) (off : Int) (lo hi : Nat)
  | fnPtr (sym : SymRef) (sig : CTy)
  | null
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical local variable environment. -/
abbrev AbsEnv := String → Option AbsVal

def AbsEnv.update (env : AbsEnv) (x : String) (v : AbsVal) : AbsEnv :=
  fun y => if y == x then some v else env y

-- Pure mathematical expression evaluation over `AbsVal` (semantics-independent).
namespace PureEval

def asInt? : AbsVal → Option (IntKind × Int)
  | .int k v => some (k, v)
  | .bool b => some (.u8, if b then 1 else 0)
  | _ => none

def normInt (k : IntKind) (v : Int) : Int :=
  let bv := BitVec.ofInt k.bits v
  if k.signed then bv.toInt else (bv.toNat : Int)

def ofIntExact (k : IntKind) (v : Int) : Option AbsVal :=
  if k.signed then
    if k.inRange v then some (.int k v) else none
  else
    some (.int k (normInt k v))

def ofIntCast (k : IntKind) (v : Int) : AbsVal :=
  .int k (normInt k v)

def isTruthy : AbsVal → Option Bool
  | .bool b => some b
  | .int _ v => some (v != 0)
  | .ptr _ _ _ _ | .fnPtr _ _ => some true
  | .null => some false
  | _ => none

def evalCast (target : CTy) (v : AbsVal) : Option AbsVal :=
  let ut := target.unqual
  if ut.isVoid then some .void
  else if let some k := ut.intKind? then
    match v with
    | .int _ iv => some (ofIntCast k iv)
    | .bool b => some (ofIntCast k (if b then 1 else 0))
    | .null => some (.int k 0)
    | _ => none
  else match ut, v with
    | .bool, _ => (isTruthy v).map .bool
    | .flt k, .flt k' bits => if k == k' then some (.flt k' bits) else none
    | .ptr _, .null => some .null
    | .ptr _, .ptr b o lo hi => some (.ptr b o lo hi)
    | .ptr _, .int _ iv => if iv == 0 then some .null else none
    | .fnPtr _ _ _, .null => some .null
    | .fnPtr r ps va, .fnPtr sym sig =>
      if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none
    | _, _ => none

def evalIntBin (op : BinOp) (v1 v2 : AbsVal) : Option AbsVal := do
  let (k1, i1) ← asInt? v1
  let (k2, i2) ← asInt? v2
  match op with
  | .shl | .shr =>
    let lk := k1.promote
    guard (0 ≤ i2 && i2 < (lk.bits : Int))
    let sh := i2.toNat
    if lk.signed then
      if op == .shl then
        guard (0 ≤ i1)
        ofIntExact lk (i1 * (2 ^ sh : Int))
      else
        some (.int lk ((BitVec.ofInt lk.bits i1).sshiftRight sh).toInt)
    else
      let bv := BitVec.ofInt lk.bits i1
      let res := if op == .shl then bv <<< sh else bv >>> sh
      some (.int lk (res.toNat : Int))
  | _ =>
    let ck := IntKind.usualArith k1 k2
    let n1 := normInt ck i1
    let n2 := normInt ck i2
    let c1 := BitVec.ofInt ck.bits i1
    let c2 := BitVec.ofInt ck.bits i2
    match op with
    | .add => ofIntExact ck (n1 + n2)
    | .sub => ofIntExact ck (n1 - n2)
    | .mul => ofIntExact ck (n1 * n2)
    | .div => guard (n2 != 0); ofIntExact ck (Int.tdiv n1 n2)
    | .mod => guard (n2 != 0); let _ ← ofIntExact ck (Int.tdiv n1 n2); ofIntExact ck (Int.tmod n1 n2)
    | .bitAnd => some (.int ck (if ck.signed then (c1 &&& c2).toInt else ((c1 &&& c2).toNat : Int)))
    | .bitOr  => some (.int ck (if ck.signed then (c1 ||| c2).toInt else ((c1 ||| c2).toNat : Int)))
    | .bitXor => some (.int ck (if ck.signed then (c1 ^^^ c2).toInt else ((c1 ^^^ c2).toNat : Int)))
    | .eq => some (.int .i32 (if n1 == n2 then 1 else 0))
    | .ne => some (.int .i32 (if n1 != n2 then 1 else 0))
    | .lt => some (.int .i32 (if n1 < n2 then 1 else 0))
    | .le => some (.int .i32 (if n1 ≤ n2 then 1 else 0))
    | .gt => some (.int .i32 (if n1 > n2 then 1 else 0))
    | .ge => some (.int .i32 (if n1 ≥ n2 then 1 else 0))
    | .shl | .shr => none

def evalExpr (env : AbsEnv) : Expr → Option AbsVal
  | .intLit k v => ofIntExact k v
  | .nullPtr _ => some .null
  | .var name _ => env name
  | .addrOfFn sym r ps va => some (.fnPtr sym (.fnPtr r ps va))
  | .unary op a _ => do
    let v ← evalExpr env a
    match op with
    | .neg => do let (k, iv) ← asInt? v; ofIntExact k.promote (-iv)
    | .bitNot => do
      let (k, iv) ← asInt? v
      let k' := k.promote
      let bv := ~~~(BitVec.ofInt k'.bits iv)
      return .int k' (if k'.signed then bv.toInt else (bv.toNat : Int))
    | .logNot => do let b ← isTruthy v; return .int .i32 (if b then 0 else 1)
  | .binary op l r _ => do
    let v1 ← evalExpr env l
    let v2 ← evalExpr env r
    evalIntBin op v1 v2
  | .cast target arg => do
    let v ← evalExpr env arg
    evalCast target v
  | _ => none

def evalExprList (env : AbsEnv) : List Expr → Option (List AbsVal)
  | [] => some []
  | e :: es => do
    let v ← evalExpr env e
    let vs ← evalExprList env es
    return v :: vs

/-- Mathematical integer evaluation of DSL `SpecTerm` (unbounded `Int`). -/
def evalSpecInt? (args : List AbsVal) (ret? : Option AbsVal) : SpecTerm → Option Int
  | .param idx _ => (args[idx]?).bind fun v => (asInt? v).map (·.2)
  | .ret => ret?.bind fun v => (asInt? v).map (·.2)
  | .intLit v => some v
  | .nullPtr => none
  | .add a b => do return (← evalSpecInt? args ret? a) + (← evalSpecInt? args ret? b)
  | .sub a b => do return (← evalSpecInt? args ret? a) - (← evalSpecInt? args ret? b)
  | .mul a b => do return (← evalSpecInt? args ret? a) * (← evalSpecInt? args ret? b)

/-- Pure mathematical projection of positive pure clauses of a `SpecProp`. -/
def evalPureSpec (args : List AbsVal) (ret? : Option AbsVal) : SpecProp → Prop
  | .tt => True
  | .ff => False
  | .and p q => evalPureSpec args ret? p ∧ evalPureSpec args ret? q
  | .eq a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia = ib
  | .ne a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia ≠ ib
  | .lt a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia < ib
  | .le a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia ≤ ib
  | .gt a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia > ib
  | .ge a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia ≥ ib
  | _ => True

end PureEval

/-- Abstract logical state assertion over separation algebra `H` and local environment `AbsEnv`. -/
abbrev Assert (H : Type) := AbsEnv → IProp H

/-- Local type environment associated with a function frame. -/
def fnLocalTys (fn : FnDef) : List (String × CTy) :=
  fn.params ++ fn.locals.map (fun d => (d.name, d.ty))

/-- Cast a value according to declared local type if present (matches M5 narrow truncation). -/
def castLocal (localTys : List (String × CTy)) (name : String) (v : AbsVal) : Option AbsVal :=
  match localTys.lookup name with
  | some ty => PureEval.evalCast ty v
  | none => some v

/-- Internal (0 TCB) function summary used for compositional verification of calls. -/
structure FnSummary (H : Type) where
  paramTys : List CTy
  retTy : CTy
  pre : List AbsVal → IProp H
  post : List AbsVal → AbsVal → IProp H

/-- Opaque Program Logic Interface exported to all upper proofs and VCGen.
Concrete operational semantics satisfies this interface inside `Logic.Soundness`. -/
structure CProgramLogic where
  /-- Opaque heaplet resource type. -/
  Heap : Type
  /-- Separation algebra instance on `Heap`. -/
  sepAlg : SepAlg Heap
  /-- Abstract typed memory points-to assertion (Pillar 2: hides concrete `Mem`). -/
  PointsTo : Nat → Int → CTy → AbsVal → IProp Heap
  /-- Abstract allocator-domain ownership token (prevents cross-allocator free). -/
  AllocToken : Nat → AllocDomain → IProp Heap
  /-- Abstract call-stack frame fuel (prevents unbounded recursion stack overflow). -/
  StackFuel : Nat → IProp Heap
  /-- Abstract interpretation of a DSL `SpecProp` as an `IProp Heap` (precondition / postcondition). -/
  SpecPred : List AbsVal → Option AbsVal → SpecProp → IProp Heap
  /-- Opaque predicate transformer `wp prog fn s Q R`:
  executing `s` inside function `fn` avoids UB, establishes `Q` on normal completion,
  and establishes `R rv` on function return. -/
  wp : Program → FnDef → Stmt → Assert Heap → (AbsVal → IProp Heap) → Assert Heap
  /-- Abstract meaning of an internal (0 TCB) function summary holding for `sym`. -/
  FnValid : Program → SymRef → FnSummary Heap → Prop
  /-- Abstract meaning of a DSL `FnContract` holding in `prog`. -/
  ContractHolds : Program → FnContract → Prop
  /-- Pure projection from `SpecPred`: pure clauses entail `PureEval.evalPureSpec`. -/
  specPred_pure_elim : ∀ args ret? p,
    IProp.entails (SpecPred args ret? p) (fun _ => PureEval.evalPureSpec args ret? p)
  /-- Pure introduction into `SpecPred` for pure postconditions (`tt`, `and`, comparisons). -/
  specPred_pure_intro : ∀ args ret? p,
    (p = .tt ∨ ∃ a b, p = .le a b ∨ p = .ge a b ∨ p = .lt a b ∨ p = .gt a b ∨ p = .eq a b) →
    PureEval.evalPureSpec args ret? p →
    IProp.entails (fun _ => True) (SpecPred args ret? p)
  /-- Conjunction introduction for `SpecPred`. -/
  specPred_and_intro : ∀ args ret? p q P,
    IProp.entails P (SpecPred args ret? p) →
    IProp.entails P (SpecPred args ret? q) →
    IProp.entails P (SpecPred args ret? (.and p q))
  /-- Structural rule: `skip`. -/
  wp_skip : ∀ prog fn Q R env,
    IProp.entails (Q env) (wp prog fn .skip Q R env)
  /-- Structural rule: sequential composition `s1 ;; s2`. -/
  wp_seq : ∀ prog fn s1 s2 Q R env,
    IProp.entails
      (wp prog fn s1 (wp prog fn s2 Q R) R env)
      (wp prog fn (.seq s1 s2) Q R env)
  /-- Structural rule: consequence (monotonicity of `wp`). -/
  wp_conseq : ∀ prog fn s Q1 Q2 R1 R2 env,
    (∀ e, IProp.entails (Q1 e) (Q2 e)) →
    (∀ v, IProp.entails (R1 v) (R2 v)) →
    IProp.entails
      (wp prog fn s Q1 R1 env)
      (wp prog fn s Q2 R2 env)
  /-- Algebraic Frame Rule (Pillar 2): untouched heap resources pass through untouched. -/
  wp_frame : ∀ prog fn s Q R (F : IProp Heap) env,
    IProp.entails
      (@IProp.sep Heap sepAlg (wp prog fn s Q R env) F)
      (wp prog fn s (fun e => @IProp.sep Heap sepAlg (Q e) F)
                    (fun v => @IProp.sep Heap sepAlg (R v) F) env)
  /-- Structural rule: local variable assignment with M5 narrow-type truncation. -/
  wp_setLocal : ∀ prog fn name rhs v v' Q R env,
    PureEval.evalExpr env rhs = some v →
    castLocal (fnLocalTys fn) name v = some v' →
    IProp.entails
      (Q (env.update name v'))
      (wp prog fn (.setLocal name rhs) Q R env)
  /-- Structural rule: `if (cond) t else e`. -/
  wp_if : ∀ prog fn cond t e v b Q R env,
    PureEval.evalExpr env cond = some v →
    PureEval.isTruthy v = some b →
    IProp.entails
      (if b then wp prog fn t Q R env else wp prog fn e Q R env)
      (wp prog fn (.ifElse cond t e) Q R env)
  /-- Pure step-index-free `while` loop invariant rule! -/
  wp_while : ∀ prog fn cond body (Inv : Assert Heap) Q R env,
    (∀ env', IProp.entails (Inv env')
      (fun h => ∃ v b, PureEval.evalExpr env' cond = some v ∧ PureEval.isTruthy v = some b ∧
        (if b then wp prog fn body Inv R env' h else Q env' h))) →
    IProp.entails (Inv env) (wp prog fn (.whileLoop cond body) Q R env)
  /-- Structural rule: `return e` with general pure expression `e`. -/
  wp_return_expr : ∀ prog fn e v rv Q R env,
    PureEval.evalExpr env e = some v →
    PureEval.evalCast fn.retTy v = some rv →
    IProp.entails
      (R rv)
      (wp prog fn (.returnStmt (some e)) Q R env)
  /-- Stack-fuel algebraic splitting (`StackFuel (a + b) ⊢ StackFuel a ∗ StackFuel b`). -/
  stackFuel_split : ∀ a b,
    IProp.entails (StackFuel (a + b)) (@IProp.sep Heap sepAlg (StackFuel a) (StackFuel b))
  /-- Stack-fuel algebraic merging (`StackFuel a ∗ StackFuel b ⊢ StackFuel (a + b)`). -/
  stackFuel_merge : ∀ a b,
    IProp.entails (@IProp.sep Heap sepAlg (StackFuel a) (StackFuel b)) (StackFuel (a + b))
  /-- Compositional internal function call rule: consumes 1 unit of `StackFuel` for the call
  and returns it alongside `S.post` upon return (prevents unbounded recursion stack overflow F-02). -/
  wp_call_internal : ∀ prog fn dst? sym rty ptys args argVals (S : FnSummary Heap) Q R env,
    FnValid prog sym S →
    S.paramTys = ptys →
    S.retTy = rty →
    PureEval.evalExprList env args = some argVals →
    argVals.length = ptys.length →
    (∀ t v, (t, v) ∈ ptys.zip argVals → PureEval.evalCast t v = some v) →
    (∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv) →
    IProp.entails
      (@IProp.sep Heap sepAlg (StackFuel 1)
        (@IProp.sep Heap sepAlg (S.pre argVals)
          (fun h => ∀ rv h', sepAlg.compat h h' →
            (@IProp.sep Heap sepAlg (StackFuel 1) (S.post argVals rv)) h' →
            match dst? with
            | none => Q env (sepAlg.op h h')
            | some d => Q (env.update d rv) (sepAlg.op h h'))))
      (wp prog fn (.call dst? (.addrOfFn sym rty ptys false) args) Q R env)
  /-- Prove an internal function summary `FnValid prog fn.sym S` from body WP. -/
  fnValid_of_wp : ∀ prog fn (S : FnSummary Heap),
    prog.findFn? fn.sym = some fn →
    fn.variadic = false →
    fn.locals.all (fun d => !d.isAddressTaken) = true →
    S.paramTys = fn.params.map (·.2) →
    S.retTy = fn.retTy →
    (∀ args, args.length = fn.params.length →
      (∀ t v, (t, v) ∈ (fn.params.map (·.2)).zip args → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := fun name => ((fn.params.map (·.1)).zip args).lookup name
      IProp.entails (S.pre args)
        (wp prog fn fn.body (fun _ => fun _ => False) (S.post args) initEnv)) →
    FnValid prog fn.sym S
  /-- Unified DSL contract introduction rule: proves `ContractHolds prog c` from body WP
  under `StackFuel 63 ∗ SpecPred args none c.pre` establishing `SpecPred args (some rv) c.post`. -/
  contract_of_wp : ∀ prog fn c,
    prog.findFn? c.fnSym = some fn →
    fn.retTy = c.retTy →
    fn.params.map (·.2) = c.paramTys →
    (∀ args, args.length = c.paramTys.length →
      (∀ t v, (t, v) ∈ c.paramTys.zip args → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := fun name => ((fn.params.map (·.1)).zip args).lookup name
      IProp.entails (@IProp.sep Heap sepAlg (StackFuel 63) (SpecPred args none c.pre))
        (wp prog fn fn.body (fun _ => fun _ => False)
          (fun rv => @IProp.sep Heap sepAlg (fun _ => True) (SpecPred args (some rv) c.post)) initEnv)) →
    ContractHolds prog c

/-- All DSL contracts in `tus` hold under the abstract program logic `L`. -/
def AllContractsHold (L : CProgramLogic) (tus : List TranslationUnit) : Prop :=
  let (prog, contracts) := linkTUs tus
  ∀ c ∈ contracts, L.ContractHolds prog c

end Logic.Interface
