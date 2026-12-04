import Lean
import C99.Contract
import C99.Spec
import SepLogic.Spec
import SepLogic.PCM.ApiTemplate
import SepLogic.PCM.Predicates
import SepLogic.AutoStruct

/-!
# Compiled Lean 4 Spec Complexity & Smell Linter (`SepLogic.SpecAudit`)

Zero-TCB, zero-Python, zero-regex `MetaM` linter that inspects elaborated Lean 4 `Expr`s
of public API specifications (`C99.FnContract`, `SepLogic.PCM.PCMFnSpec`,
`C99.Logic.FnSpec`, or any `Prop` / `PProp` / `HProp` precondition `def`) directly against
the M1–M8 spec-quality criteria in `docs/SAFETY.md` §5:

- **M1 (`M1_InternalStateLeak`)**: opaque internal-state struct tags or field names
  (`"internal_state"`, `"inflate_state"`, `"state"`, `"status"`, `"gzindex"`,
  `"sym_next"`, `"wsize"`, `"whave"`, etc.) inside `pre`/`requires`.
- **M2 (`M2_MagicConstInPre`)**: numeric literals in `pre`/`requires` outside the benign
  set `{0, 1, 2, 4, 8, 16, 32, 64}` (excluding concrete struct-embedding offsets on
  `EmbeddedHandle` / `Val.ptr`).
- **M3 (`M3_WholeBlockOrZeroOffset`)**: `C99.Spec.PtrDisjoint`, `C99.Spec.PtrBlock`,
  `C99.Spec.ZeroPtr`, or hardcoded `Val.ptr _ 0` inside `pre`/`requires`.
- **M4 (`M4_MissingNullWhenZeroLen`)**: raw pointer-and-length precondition lacking a
  zero-length (`= 0`) or null (`Val.null`) disjunct (and not using a zero/null-tolerant
  Wide Precondition Template).
- **M5 (`M5_HighPrecondComplexity`)**: `boolOps ≥ 5` or `implications ≥ 1` or
  `quantifiers ≥ 3` after bounded delta-unfolding (default depth `≤ 4`) of non-template
  helper predicates.
- **M6 (`M6_ScalarDomainRestriction`)**: scalar domain inequality (`<`, `≤`, `>`, `≥`) on
  plain integer arguments not guarding a buffer/object size bound or zero-length branch.
- **M7 (`M7_UnauditedExtraPrecond`)**: unrecognized custom predicates outside the Wide
  Precondition Template allowlist.
- **M8 (`M8_WeakPtrPostcond`)**: pointer-returning `FnContract` / `PCMFnSpec` / `FnSpec`
  whose `post` only asserts `RetCanon` / `True` without a usable pointer validity
  predicate (`PointsToRaw`, `CStr`, `ReadBuf`, `WriteBuf`, `EmbeddedHandle`, etc.).

Provides:
- `analyzePreExpr`, `analyzePostExpr`, `auditDecl`, `runAuditDecl`
- `formatReport` (human-readable) and `formatReportJson` (machine-readable JSON)
- `#audit_spec <declName>` / `#audit_spec <declName> with <waivers>`
- `#audit_spec_expect <declName> [with <waivers>] <tier> [exact <codes>] [requiring <codes>]`
  compile-time assertions that fail elaboration if a smell is missed or falsely triggered.
-/

namespace SepLogic.SpecAudit

open Lean Meta Elab Command

/-! ## 1. Audit Data Structures -/

/-- Spec-quality smell codes `M1`–`M8` (`docs/SAFETY.md` §5). -/
inductive SmellCode where
  | M1_InternalStateLeak
  | M2_MagicConstInPre
  | M3_WholeBlockOrZeroOffset
  | M4_MissingNullWhenZeroLen
  | M5_HighPrecondComplexity
  | M6_ScalarDomainRestriction
  | M7_UnauditedExtraPrecond
  | M8_WeakPtrPostcond
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SmellCode

def shortTag : SmellCode → String
  | .M1_InternalStateLeak       => "M1"
  | .M2_MagicConstInPre         => "M2"
  | .M3_WholeBlockOrZeroOffset  => "M3"
  | .M4_MissingNullWhenZeroLen  => "M4"
  | .M5_HighPrecondComplexity   => "M5"
  | .M6_ScalarDomainRestriction => "M6"
  | .M7_UnauditedExtraPrecond   => "M7"
  | .M8_WeakPtrPostcond         => "M8"

def label : SmellCode → String
  | .M1_InternalStateLeak       => "M1_INTERNAL_STATE_LEAK"
  | .M2_MagicConstInPre         => "M2_MAGIC_CONST_IN_PRE"
  | .M3_WholeBlockOrZeroOffset  => "M3_WHOLE_BLOCK_OR_ZERO_OFFSET"
  | .M4_MissingNullWhenZeroLen  => "M4_MISSING_NULL_WHEN_ZERO_LEN"
  | .M5_HighPrecondComplexity   => "M5_HIGH_PRECOND_COMPLEXITY"
  | .M6_ScalarDomainRestriction => "M6_SCALAR_DOMAIN_RESTRICTION"
  | .M7_UnauditedExtraPrecond   => "M7_UNAUDITED_EXTRA_PRECOND"
  | .M8_WeakPtrPostcond         => "M8_WEAK_PTR_POSTCOND"

instance : ToString SmellCode := ⟨SmellCode.label⟩

end SmellCode

/-- Quality grade assigned to an audited specification. -/
inductive SpecTier where
  | tier0_TemplatePure
  | tier1_AuditedExtra
  | tier2_Flagged
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SpecTier

def badge : SpecTier → String
  | .tier0_TemplatePure => "🟢 Tier 0 (Template-Pure)"
  | .tier1_AuditedExtra => "🟡 Tier 1 (Audited Extra)"
  | .tier2_Flagged      => "🔴 Tier 2 (Flagged)"

def codeName : SpecTier → String
  | .tier0_TemplatePure => "tier0_TemplatePure"
  | .tier1_AuditedExtra => "tier1_AuditedExtra"
  | .tier2_Flagged      => "tier2_Flagged"

instance : ToString SpecTier := ⟨SpecTier.badge⟩

end SpecTier

/-- Explicit audited waiver citing upstream header documentation for an extra precondition. -/
structure SpecWaiver where
  fnName : String
  code : SmellCode
  headerCitation : String
  reason : String
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Structural complexity and unfolding metrics collected from an elaborated precondition. -/
structure SpecMetrics where
  boolOps : Nat := 0
  implications : Nat := 0
  quantifiers : Nat := 0
  unfoldedDefs : List Name := []
  magicConsts : List Nat := []
  customPreds : List Name := []
  deriving DecidableEq, Repr, Inhabited

/-- Individual audit finding with optional waiver attribution. -/
structure AuditFinding where
  code : SmellCode
  detail : String
  waivedBy? : Option SpecWaiver := none
  deriving DecidableEq, Repr, Inhabited

/-- Full audit report for one Lean specification declaration. -/
structure SpecAuditReport where
  name : Name
  tier : SpecTier
  metrics : SpecMetrics
  findings : List AuditFinding
  deriving DecidableEq, Repr, Inhabited

namespace SpecAuditReport

/-- All findings not covered by an audited waiver. -/
def unwaivedFindings (r : SpecAuditReport) : List AuditFinding :=
  r.findings.filter fun f => f.waivedBy?.isNone

/-- Distinct `SmellCode`s present in `r.findings` (in first-seen order). -/
def allCodes (r : SpecAuditReport) : List SmellCode :=
  r.findings.foldl (fun acc f => if acc.contains f.code then acc else acc ++ [f.code]) []

/-- Distinct unwaived `SmellCode`s present in `r.findings`. -/
def unwaivedCodes (r : SpecAuditReport) : List SmellCode :=
  r.unwaivedFindings.foldl (fun acc f => if acc.contains f.code then acc else acc ++ [f.code]) []

end SpecAuditReport

/-! ## 2. Allowlists & Detection Tables -/

/-- Benign powers-of-two / word-size constants allowed in preconditions without triggering M2. -/
def benignNumericConsts : List Nat := [0, 1, 2, 4, 8, 16, 32, 64]

/-- Opaque internal-state struct tags and field names triggering M1 inside `pre`. -/
def internalStateIdentNames : List String :=
  [ "internal_state", "inflate_state", "deflate_state", "gz_state",
    "state", "status", "gzindex", "sym_next", "wsize", "whave" ]

/-- Whole-block / zero-offset predicates triggering M3. -/
def m3BannedConsts : List Name :=
  [ ``C99.Spec.PtrDisjoint, ``C99.Spec.PtrBlock, ``C99.Spec.ZeroPtr ]

/-- Recognized Wide Precondition Templates (stop unfolding here; zero-length/null tolerant
where applicable; never flagged as M7). -/
def wideTemplateConsts : List Name :=
  [ ``SepLogic.PCM.ApiTemplate.PureScalar,
    ``SepLogic.PCM.ApiTemplate.ReadBuf,
    ``SepLogic.PCM.ApiTemplate.WriteBuf,
    ``SepLogic.PCM.ApiTemplate.InOutBuf,
    ``SepLogic.PCM.ApiTemplate.CStrSlice,
    ``SepLogic.PCM.ApiTemplate.OptCStrSlice,
    ``SepLogic.PCM.ApiTemplate.OutCell,
    ``SepLogic.PCM.ApiTemplate.OptOutCell,
    ``SepLogic.PCM.ApiTemplate.EmbeddedHandle,
    ``SepLogic.PCM.ApiTemplate.HandleAt,
    ``SepLogic.PCM.ApiTemplate.OptHandleAt,
    ``SepLogic.PCM.ApiTemplate.ConcreteBytes,
    ``C99.Spec.OptReadable,
    ``C99.Spec.OptWritable,
    ``C99.Spec.OptTypedCell,
    ``C99.Spec.OptCString,
    ``C99.Spec.CString,
    ``C99.Spec.TypedCell,
    ``C99.Spec.SafeFmtString,
    ``C99.Spec.ValHasCTy,
    ``C99.Logic.OptFObj,
    ``C99.Logic.orNull,
    ``C99.Logic.CStr,
    ``C99.Logic.FStr ]

/-- Non-optional raw pointer-and-length atoms: allowed vocabulary (not M7), stop unfolding,
but when used directly in `pre` without a `= 0` or `Val.null` disjunct they trigger M4. -/
def rawPtrLenAtoms : List Name :=
  [ ``C99.Spec.Readable,
    ``C99.Spec.Writable,
    ``SepLogic.PCM.PointsToRaw,
    ``SepLogic.PCM.Uninit,
    ``SepLogic.PCM.UninitFrac,
    ``SepLogic.PCM.ArrayAt,
    ``C99.Logic.FArr,
    ``C99.Logic.buf,
    ``C99.Logic.heapBlock,
    ``C99.Logic.arr ]

/-- Standard separation-logic combinators and atoms (stop unfolding; never flagged as M7). -/
def stdSepAtoms : List Name :=
  [ ``SepLogic.PCM.pemp,
    ``SepLogic.PCM.ppure,
    ``SepLogic.PCM.psep,
    ``SepLogic.PCM.pexists,
    ``SepLogic.PCM.pforall,
    ``SepLogic.PCM.pwand,
    ``SepLogic.PCM.psepList,
    ``SepLogic.PCM.bigSep,
    ``SepLogic.PCM.bigSepRange,
    ``SepLogic.PCM.PointsTo,
    ``SepLogic.PCM.FieldAt,
    ``SepLogic.PCM.StructFields,
    ``SepLogic.PCM.BlockInfo,
    ``SepLogic.PCM.Dealloc,
    ``SepLogic.PCM.BitFieldAt,
    ``SepLogic.PCM.FnPtr,
    ``SepLogic.PCM.CLayout.toPProp,
    ``SepLogic.PCM.LSeg,
    ``SepLogic.PCM.LList,
    ``SepLogic.PCM.GrowBuf,
    ``SepLogic.PCM.DynVec,
    ``SepLogic.PCM.RingBuf,
    ``C99.Spec.FramePreserved,
    ``C99.Spec.NoHeapLeak,
    ``C99.Spec.OwnedFresh,
    ``C99.Spec.OSStepPreserved,
    ``C99.Spec.DisjointFrom,
    ``C99.Spec.DisjointSets,
    ``C99.Logic.emp,
    ``C99.Logic.sep,
    ``C99.Logic.hpure,
    ``C99.Logic.blockIs,
    ``C99.Logic.sepList,
    ``C99.Logic.FObj,
    ``C99.Logic.ObjIn,
    ``C99.Logic.sobj,
    ``C99.Logic.RetCanon,
    ``C99.Logic.Canon ]

/-- Predicates establishing meaningful pointer validity in a postcondition (satisfying M8). -/
def ptrValidityPreds : List Name :=
  [ ``SepLogic.PCM.ApiTemplate.ReadBuf,
    ``SepLogic.PCM.ApiTemplate.WriteBuf,
    ``SepLogic.PCM.ApiTemplate.InOutBuf,
    ``SepLogic.PCM.ApiTemplate.CStrSlice,
    ``SepLogic.PCM.ApiTemplate.OptCStrSlice,
    ``SepLogic.PCM.ApiTemplate.OutCell,
    ``SepLogic.PCM.ApiTemplate.OptOutCell,
    ``SepLogic.PCM.ApiTemplate.EmbeddedHandle,
    ``SepLogic.PCM.ApiTemplate.HandleAt,
    ``SepLogic.PCM.ApiTemplate.OptHandleAt,
    ``SepLogic.PCM.PointsToRaw,
    ``SepLogic.PCM.PointsTo,
    ``SepLogic.PCM.Uninit,
    ``SepLogic.PCM.UninitFrac,
    ``SepLogic.PCM.ArrayAt,
    ``SepLogic.PCM.FieldAt,
    ``SepLogic.PCM.StructFields,
    ``SepLogic.PCM.BlockInfo,
    ``SepLogic.PCM.Dealloc,
    ``SepLogic.PCM.BitFieldAt,
    ``SepLogic.PCM.FnPtr,
    ``SepLogic.PCM.LSeg,
    ``SepLogic.PCM.LList,
    ``SepLogic.PCM.GrowBuf,
    ``SepLogic.PCM.DynVec,
    ``SepLogic.PCM.RingBuf,
    ``C99.Spec.Readable,
    ``C99.Spec.Writable,
    ``C99.Spec.OptReadable,
    ``C99.Spec.OptWritable,
    ``C99.Spec.TypedCell,
    ``C99.Spec.OptTypedCell,
    ``C99.Spec.CString,
    ``C99.Spec.OptCString,
    ``C99.Spec.SafeFmtString,
    ``C99.Logic.CStr,
    ``C99.Logic.FStr,
    ``C99.Logic.FArr,
    ``C99.Logic.FObj,
    ``C99.Logic.OptFObj,
    ``C99.Logic.ObjIn,
    ``C99.Logic.buf,
    ``C99.Logic.heapBlock,
    ``C99.Logic.orNull,
    ``C99.Logic.arr,
    ``C99.Logic.sobj ]

private def isWideTemplate (n : Name) : Bool :=
  wideTemplateConsts.contains n || n.getString! == "SeparatedSlices"

private def isRawPtrLenAtom (n : Name) : Bool :=
  rawPtrLenAtoms.contains n

private def isStdSepAtom (n : Name) : Bool :=
  stdSepAtoms.contains n

private def isPtrValidityPred (n : Name) : Bool :=
  ptrValidityPreds.contains n || n.getString! == "SeparatedSlices"

private def isBoolConnectiveConst (n : Name) : Bool :=
  n == ``And || n == ``Or || n == ``Not || n == ``Iff ||
  n == ``Bool.and || n == ``Bool.or || n == ``Bool.not

private def isIneqConst (n : Name) : Bool :=
  n == ``LT.lt || n == ``LE.le || n == ``GT.gt || n == ``GE.ge ||
  n == ``Nat.lt || n == ``Nat.le || n == ``Int.lt || n == ``Int.le ||
  n == ``BitVec.ult || n == ``BitVec.slt || n == ``BitVec.ule || n == ``BitVec.sle ||
  n == ``Nat.blt || n == ``Nat.ble

private def isEqConst (n : Name) : Bool :=
  n == ``Eq || n == ``Ne || n == ``HEq || n == ``BEq.beq || n == ``bne

private def isCoreLogicOrBuiltin (n : Name) : Bool :=
  n == ``True || n == ``False || isBoolConnectiveConst n || isIneqConst n || isEqConst n ||
  n == ``Exists || n == ``ite || n == ``dite || n == ``cond || n == ``Decidable.decide ||
  n == ``Membership.mem || n == ``List.Mem || n == ``Subtype || n == ``id ||
  n == ``OfNat.ofNat || n == ``Neg.neg || n == ``HAdd.hAdd || n == ``HSub.hSub ||
  n == ``HMul.hMul || n == ``HDiv.hDiv || n == ``HMod.hMod ||
  n.getRoot == `Init || n.getRoot == `Std || n.getRoot == `Lean ||
  n.getRoot == `Nat || n.getRoot == `Int || n.getRoot == `Bool ||
  n.getRoot == `List || n.getRoot == `Option || n.getRoot == `Prod ||
  n.getRoot == `BitVec || n.getRoot == `UInt8 || n.getRoot == `UInt16 ||
  n.getRoot == `UInt32 || n.getRoot == `UInt64 || n.getRoot == `Int8 ||
  n.getRoot == `Int16 || n.getRoot == `Int32 || n.getRoot == `Int64 ||
  n.getRoot == `Fin || n.getRoot == `String || n.getRoot == `Char

/-- Symbols referencing buffer/object sizes (exempting size-bound inequalities from M6). -/
private def sizeBoundConsts : List Name :=
  [ ``Machine.Block.size, ``SepLogic.PCM.BlockMeta.size, ``List.length,
    ``Machine.Mem.strlenAt, ``Machine.ptrDiffLimit, ``C99.sizeofTy, ``C99.alignofTy ]

/-! ## 3. Low-Level `Expr` Inspection Helpers -/

private partial def getNatLitSimple? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) x => (getNatLitSimple? x).map (· + 1)
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      getNatLitSimple? (e.getAppArgs[1]!)
    else if e.isAppOfArity ``Int.ofNat 1 then
      getNatLitSimple? e.appArg!
    else if e.isAppOfArity ``Int64.ofInt 1 then
      getNatLitSimple? e.appArg!
    else if e.isAppOfArity ``Int64.ofBitVec 1 then
      getNatLitSimple? e.appArg!
    else if e.isAppOfArity ``BitVec.ofNat 2 then
      getNatLitSimple? e.appArg!
    else if e.isAppOfArity ``UInt64.ofNat 1 || e.isAppOfArity ``UInt32.ofNat 1 ||
            e.isAppOfArity ``UInt16.ofNat 1 || e.isAppOfArity ``UInt8.ofNat 1 then
      getNatLitSimple? e.appArg!
    else
      none

/-- Return `true` if `e` represents the constant `0` (at `Nat`, `Int`, `Int64`, or `BitVec`). -/
private partial def isZeroExpr (e : Expr) : Bool :=
  match getNatLitSimple? e with
  | some 0 => true
  | some _ => false
  | none =>
    if e.isAppOf ``BitVec.zero then true
    else if e.isAppOfArity ``Int64.ofUInt64 1 || e.isAppOfArity ``Int64.ofInt 1 ||
            e.isAppOfArity ``UInt64.ofBitVec 1 then
      isZeroExpr e.appArg!
    else if e.isAppOfArity ``Int64.toInt 1 || e.isAppOfArity ``Int.toNat 1 ||
            e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2 then
      isZeroExpr e.appArg!
    else
      false

/-- Return `true` if `e` syntactically contains any constant in `names`. -/
private def exprMentionsAny (e : Expr) (names : List Name) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .const n _ => names.contains n
    | _ => false).isSome

/-- Return `true` if `e` mentions `Val.null` or an equality against `0`. -/
private partial def containsNullOrZeroCheck (e : Expr) : Bool :=
  match e with
  | .const ``Machine.Val.null _ => true
  | .mdata _ b => containsNullOrZeroCheck b
  | .lam _ _ b _ => containsNullOrZeroCheck b
  | .forallE _ d b _ => containsNullOrZeroCheck d || containsNullOrZeroCheck b
  | .letE _ _ v b _ => containsNullOrZeroCheck v || containsNullOrZeroCheck b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n _ =>
      if n == ``Eq && args.size == 3 then
        isZeroExpr args[1]! || isZeroExpr args[2]! ||
        containsNullOrZeroCheck args[1]! || containsNullOrZeroCheck args[2]!
      else if n == ``BEq.beq && args.size == 4 then
        isZeroExpr args[2]! || isZeroExpr args[3]! ||
        containsNullOrZeroCheck args[2]! || containsNullOrZeroCheck args[3]!
      else
        args.any containsNullOrZeroCheck
    | _ => containsNullOrZeroCheck fn || args.any containsNullOrZeroCheck
  | _ => false

/-- Return `true` if a match arm body (after peeling pattern-bound lambdas) is trivially
`False`, `⌜False⌝`, or `hpure False` (a fallback rejection arm). -/
private def isTrivialFalseArm (arm : Expr) : MetaM Bool := do
  lambdaTelescope arm fun _ body => do
    let b := body.consumeMData
    if b.isConstOf ``False then return true
    if (b.isAppOfArity ``SepLogic.PCM.ppure 1 || b.isAppOfArity ``C99.Logic.hpure 1) &&
       b.appArg!.consumeMData.isConstOf ``False then
      return true
    return false

private def ptrAddressArgs? (e : Expr) : Option (Expr × Expr) :=
  match_expr e with
  | Machine.Val.ptr b off _ => some (b, off)
  | _ => none

/-- Check whether a pattern expression contains `Machine.Val.ptr _ 0`. -/
private partial def patContainsPtrZero (e : Expr) : Bool :=
  match e with
  | .mdata _ b => patContainsPtrZero b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let some (b, off) := ptrAddressArgs? e then
      isZeroExpr off || patContainsPtrZero b
    else
      patContainsPtrZero fn || args.any patContainsPtrZero
  | _ => false

/-- Check whether a pattern expression explicitly matches `Machine.Val.null` or a zero
integer/length literal (NOT counting a `0` offset inside `Val.ptr _ 0`). -/
private partial def patContainsNullOrZeroLen (e : Expr) : Bool :=
  match e with
  | .mdata _ b => patContainsNullOrZeroLen b
  | .const ``Machine.Val.null _ => true
  | .const ``Nat.zero _ => true
  | .lit (.natVal 0) => true
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if (ptrAddressArgs? e).isSome then
      false
    else if fn.isConstOf ``Machine.Val.int && args.size == 2 then
      isZeroExpr args[1]!
    else if fn.isConstOf ``OfNat.ofNat && args.size == 3 then
      getNatLitSimple? args[1]! == some 0
    else
      patContainsNullOrZeroLen fn || args.any patContainsNullOrZeroLen
  | _ => false

/-- Inspect the generated match equations (`Lean.Meta.Match.getEquationsFor`) of a compiled
Lean `match_*` auxiliary matcher against its actual call-site `alt` arguments.
Returns `(hasPtrZeroPattern, hasNullOrZeroLenAcceptingArm)`. -/
private def inspectMatcherPatterns (fn : Name) (mInfo : MatcherInfo) (callArgs : Array Expr) :
    MetaM (Bool × Bool) := do
  let mut hasPtrZero := false
  let mut hasNullOrZero := false
  try
    let eqns ← Lean.Meta.Match.getEquationsFor fn
    for eqName in eqns.eqnNames do
      let cinfo ← getConstInfo eqName
      let (armPtrZero, armNullZero) ← forallTelescope cinfo.type fun _ eqBody => do
        let some (_, lhs, rhs) := eqBody.eq? | return (false, false)
        let lhsArgs := lhs.getAppArgs
        let firstDiscr := mInfo.getFirstDiscrPos
        let firstAlt := mInfo.getFirstAltPos
        let rhsHead := rhs.getAppFn
        -- Find which arm index this equation invokes
        let mut armIdx? : Option Nat := none
        for idx in [0 : mInfo.numAlts] do
          if firstAlt + idx < lhsArgs.size && lhsArgs[firstAlt + idx]! == rhsHead then
            armIdx? := some idx
        let isFalse ←
          match armIdx? with
          | some idx =>
            if firstAlt + idx < callArgs.size then
              isTrivialFalseArm callArgs[firstAlt + idx]!
            else pure false
          | none => pure false
        if isFalse then
          return (false, false)
        let mut pz := false
        let mut nz := false
        for d in [firstDiscr : min lhsArgs.size (firstDiscr + mInfo.numDiscrs)] do
          let pat := lhsArgs[d]!
          if patContainsPtrZero pat then pz := true
          if patContainsNullOrZeroLen pat then nz := true
        return (pz, nz)
      if armPtrZero then hasPtrZero := true
      if armNullZero then hasNullOrZero := true
  catch _ =>
    pure ()
  return (hasPtrZero, hasNullOrZero)

/-- Return `true` if `ty` (after weak-head reduction) is `Prop`, `PProp`, `HProp`, or `Bool`,
or a function returning `Prop`. -/
private partial def isPredicateType (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  if ty.isProp then return true
  if ty.isConstOf ``Bool then return true
  match ty with
  | .forallE _ _ body _ => isPredicateType body
  | _ => return false

/-- Return `true` if `e` has type `Prop` (safe against type-inference errors). -/
private def isPropExpr (e : Expr) : MetaM Bool := do
  try
    let ty ← inferType e
    let ty ← whnf ty
    return ty.isProp
  catch _ =>
    return false

/-- Return `true` if `e` is a proof term (whose type is in `Prop`). -/
private def isProofTerm (e : Expr) : MetaM Bool := do
  try
    isProof e
  catch _ =>
    return false

/-- Determine which arguments of `fn` applied to `args` are non-type, non-instance, non-proof
value/Prop arguments that should be inspected. Note that `Prop` (`Sort 0`) arguments are KEPT
while `Type u` (`Sort (u + 1)`) type parameters are skipped. -/
private def getInspectableArgs (fn : Expr) (args : Array Expr) : MetaM (List Expr) := do
  let mut fnTy ← try inferType fn catch _ => return args.toList
  let mut out : List Expr := []
  for arg in args do
    fnTy ← whnf fnTy
    match fnTy with
    | .forallE _ dom body bi =>
      let isTypeParam :=
        match dom with
        | .sort l => !l.isZero
        | _ => false
      let skip := bi.isInstImplicit || isTypeParam || (← isProofTerm arg)
      if !skip then
        out := out ++ [arg]
      fnTy := body.instantiate1 arg
    | _ =>
      if !(← isProofTerm arg) then
        out := out ++ [arg]
  return out

/-! ## 4. Precondition `Expr` Walker (`analyzePreExpr`) -/

private structure PreWalkState where
  metrics : SpecMetrics := {}
  findings : List AuditFinding := []
  hasRawPtrLenAtom : Bool := false
  hasZeroLenOrNullGuard : Bool := false
  sawNonTemplateProp : Bool := false
  seenM1 : List String := []
  seenM3 : List String := []
  seenM6 : List String := []
  seenM7 : List Name := []

private abbrev PreWalkM := StateRefT PreWalkState MetaM

private def addFindingOnce (code : SmellCode) (detail : String) : PreWalkM Unit := do
  modify fun st =>
    if st.findings.any (fun f => f.code == code && f.detail == detail) then st
    else { st with findings := st.findings ++ [{ code, detail }] }

private def recordM1 (s : String) : PreWalkM Unit := do
  let st ← get
  if !st.seenM1.contains s then
    modify fun st => { st with seenM1 := st.seenM1 ++ [s] }
    addFindingOnce .M1_InternalStateLeak s!"internal-state tag/field \"{s}\" referenced in precondition"

private def recordM2 (n : Nat) : PreWalkM Unit := do
  modify fun st =>
    let mc := if st.metrics.magicConsts.contains n then st.metrics.magicConsts
              else st.metrics.magicConsts ++ [n]
    { st with metrics := { st.metrics with magicConsts := mc } }
  addFindingOnce .M2_MagicConstInPre s!"magic numeric constant {n} in precondition"

private def recordM3 (detail : String) : PreWalkM Unit := do
  let st ← get
  if !st.seenM3.contains detail then
    modify fun st => { st with seenM3 := st.seenM3 ++ [detail] }
    addFindingOnce .M3_WholeBlockOrZeroOffset detail

private def recordM6 (detail : String) : PreWalkM Unit := do
  let st ← get
  if !st.seenM6.contains detail then
    modify fun st => { st with seenM6 := st.seenM6 ++ [detail] }
    addFindingOnce .M6_ScalarDomainRestriction detail

private def recordM7 (n : Name) (reason : String) : PreWalkM Unit := do
  let st ← get
  if !st.seenM7.contains n then
    modify fun st =>
      let cp := if st.metrics.customPreds.contains n then st.metrics.customPreds
                else st.metrics.customPreds ++ [n]
      { st with
        seenM7 := st.seenM7 ++ [n]
        metrics := { st.metrics with customPreds := cp } }
    addFindingOnce .M7_UnauditedExtraPrecond s!"custom predicate `{n}` ({reason})"

private def recordUnfolded (n : Name) : PreWalkM Unit := do
  modify fun st =>
    if st.metrics.unfoldedDefs.contains n then st
    else { st with metrics := { st.metrics with unfoldedDefs := st.metrics.unfoldedDefs ++ [n] } }

private structure WalkCtx where
  maxDepth : Nat := 4
  depth : Nat := 0
  allowOffsetLit : Bool := false
  inHandleInv : Bool := false
  inZeroGuardOr : Bool := false
  unfoldingStack : List Name := []

/-- Core recursive `Expr` walker for preconditions (with bounded delta-unfolding). -/
private partial def walkPre (ctx : WalkCtx) (e : Expr) : PreWalkM Unit := do
  if ← isProofTerm e then
    return ()
  match e with
  | .mdata _ b => walkPre ctx b
  | .lit (.strVal s) =>
    if internalStateIdentNames.contains s then
      recordM1 s
  | .lit (.natVal n) =>
    if !ctx.allowOffsetLit && !benignNumericConsts.contains n then
      recordM2 n
  | .fvar _ | .bvar _ | .mvar _ | .sort _ => return ()
  | .proj _ _ s => walkPre ctx s
  | .letE nm ty val body _ =>
    if !(← isProofTerm val) then
      walkPre ctx val
    withLetDecl nm ty val fun fvar =>
      walkPre ctx (body.instantiate1 fvar)
  | .lam nm ty body bi =>
    withLocalDecl nm bi ty fun fvar =>
      walkPre ctx (body.instantiate1 fvar)
  | .forallE nm dom body bi =>
    let domIsProp ← isPropExpr dom
    let bodyIsProp ← withLocalDecl nm bi dom fun fvar => isPropExpr (body.instantiate1 fvar)
    if bodyIsProp then
      modify fun st => { st with sawNonTemplateProp := true }
      if domIsProp && !body.hasLooseBVars then
        -- Non-dependent Prop → Prop implication
        modify fun st => { st with metrics := { st.metrics with implications := st.metrics.implications + 1 } }
        walkPre ctx dom
        withLocalDecl nm bi dom fun fvar =>
          walkPre ctx (body.instantiate1 fvar)
      else
        -- Dependent universal quantifier ∀ x, P x
        modify fun st => { st with metrics := { st.metrics with quantifiers := st.metrics.quantifiers + 1 } }
        withLocalDecl nm bi dom fun fvar =>
          walkPre ctx (body.instantiate1 fvar)
    else
      return ()
  | .const n _ =>
    if m3BannedConsts.contains n then
      recordM3 s!"whole-block / zero-offset predicate `{n}`"
    else if isRawPtrLenAtom n && !ctx.inHandleInv then
      modify fun st => { st with hasRawPtrLenAtom := true }
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n lvls =>
      -- 1. Numeric literal via `OfNat.ofNat α n inst`
      if n == ``OfNat.ofNat && args.size ≥ 2 then
        if let some k := getNatLitSimple? args[1]! then
          if !ctx.allowOffsetLit && !benignNumericConsts.contains k then
            recordM2 k
        return ()

      -- 2. Pointer constructor `Val.ptr b off`
      if let some (b, off) := ptrAddressArgs? e then
        walkPre ctx b
        if isZeroExpr off then
          recordM3 "hardcoded zero-offset pointer `Val.ptr _ 0`"
        else
          walkPre { ctx with allowOffsetLit := true } off
        return ()

      -- 3. `Val.null` (no args, handled above if const, guard here too)
      if n == ``Machine.Val.null then
        return ()

      -- 4. Lean compiled `match_*` auxiliary matcher
      if let some mInfo ← getMatcherInfo? n then
        let (hasPtrZero, hasNullOrZero) ← inspectMatcherPatterns n mInfo args
        if hasPtrZero then
          recordM3 s!"hardcoded zero-offset pointer pattern `Val.ptr _ 0` in `{n}`"
        if hasNullOrZero then
          modify fun st => { st with hasZeroLenOrNullGuard := true }
        let firstAlt := mInfo.getFirstAltPos
        let numAlts := mInfo.numAlts
        for i in [firstAlt : min args.size (firstAlt + numAlts)] do
          walkPre ctx args[i]!
        return ()

      -- 5. `ite` / `dite` / `cond`
      if (n == ``ite || n == ``dite) && args.size ≥ 5 then
        let c := args[1]!
        let t := args[3]!
        let f := args[4]!
        let isZeroCond := containsNullOrZeroCheck c
        if isZeroCond then
          modify fun st => { st with hasZeroLenOrNullGuard := true }
        walkPre { ctx with inZeroGuardOr := ctx.inZeroGuardOr || isZeroCond } c
        walkPre { ctx with inZeroGuardOr := ctx.inZeroGuardOr || isZeroCond } t
        walkPre { ctx with inZeroGuardOr := ctx.inZeroGuardOr || isZeroCond } f
        return ()

      -- 6. Boolean connectives (`And`, `Or`, `Not`, `Iff`, `Bool.and`, `Bool.or`, `Bool.not`)
      if isBoolConnectiveConst n then
        modify fun st =>
          { st with
            sawNonTemplateProp := true
            metrics := { st.metrics with boolOps := st.metrics.boolOps + 1 } }
        if (n == ``Or || n == ``Bool.or) && args.size == 2 then
          let lhsGuard := containsNullOrZeroCheck args[0]!
          let rhsGuard := containsNullOrZeroCheck args[1]!
          if lhsGuard || rhsGuard then
            modify fun st => { st with hasZeroLenOrNullGuard := true }
          walkPre { ctx with inZeroGuardOr := ctx.inZeroGuardOr || rhsGuard } args[0]!
          walkPre { ctx with inZeroGuardOr := ctx.inZeroGuardOr || lhsGuard } args[1]!
        else
          let vargs ← getInspectableArgs fn args
          for a in vargs do
            walkPre ctx a
        return ()

      -- 7. Quantifiers (`Exists`, `pexists`, `pforall`)
      if n == ``Exists || n == ``SepLogic.PCM.pexists ||
         n == ``SepLogic.PCM.pforall then
        modify fun st =>
          { st with
            sawNonTemplateProp := true
            metrics := { st.metrics with quantifiers := st.metrics.quantifiers + 1 } }
        let vargs ← getInspectableArgs fn args
        for a in vargs do
          walkPre ctx a
        return ()

      -- 8. Inequalities (M6 scalar domain restriction check)
      if isIneqConst n then
        modify fun st => { st with sawNonTemplateProp := true }
        let vargs ← getInspectableArgs fn args
        if vargs.length ≥ 2 then
          let lhs := vargs[vargs.length - 2]!
          let rhs := vargs[vargs.length - 1]!
          let isSizeBound := exprMentionsAny lhs sizeBoundConsts || exprMentionsAny rhs sizeBoundConsts
          let isZeroLenPosGuard :=
            ctx.inZeroGuardOr && (n == ``LT.lt || n == ``Nat.lt || n == ``Int.lt) && isZeroExpr lhs
          if !isSizeBound && !isZeroLenPosGuard && !ctx.inHandleInv then
            let lhsFmt ← ppExpr lhs
            let rhsFmt ← ppExpr rhs
            recordM6 s!"scalar inequality `{lhsFmt} {n} {rhsFmt}` restricts input domain"
        for a in vargs do
          walkPre ctx a
        return ()

      -- 9. Equality (`Eq`, `Ne`, `BEq.beq`, `bne`)
      if isEqConst n then
        modify fun st => { st with sawNonTemplateProp := true }
        let vargs ← getInspectableArgs fn args
        for a in vargs do
          walkPre ctx a
        return ()

      -- 10. M3 banned whole-block / zero-offset predicates
      if m3BannedConsts.contains n then
        modify fun st => { st with sawNonTemplateProp := true }
        recordM3 s!"whole-block / zero-offset predicate `{n}`"
        let vargs ← getInspectableArgs fn args
        for a in vargs do
          walkPre ctx a
        return ()

      -- 11. Wide Precondition Templates (STOP unfolding; special handling for `EmbeddedHandle`)
      if isWideTemplate n then
        if n == ``SepLogic.PCM.ApiTemplate.EmbeddedHandle && args.size == 3 then
          walkPre ctx args[0]!
          walkPre { ctx with allowOffsetLit := true } args[1]!
          walkPre { ctx with inHandleInv := true } args[2]!
        else if (n == ``SepLogic.PCM.ApiTemplate.HandleAt ||
                 n == ``SepLogic.PCM.ApiTemplate.OptHandleAt) && args.size == 2 then
          walkPre ctx args[0]!
          walkPre { ctx with inHandleInv := true } args[1]!
        else
          let vargs ← getInspectableArgs fn args
          for a in vargs do
            walkPre ctx a
        return ()

      -- 12. Raw pointer-and-length atoms (stop unfolding; track for M4)
      if isRawPtrLenAtom n then
        if !ctx.inHandleInv then
          modify fun st => { st with hasRawPtrLenAtom := true }
        let vargs ← getInspectableArgs fn args
        for a in vargs do
          walkPre ctx a
        return ()

      -- 13. Standard separation-logic combinators & atoms (stop unfolding)
      if isStdSepAtom n then
        let vargs ← getInspectableArgs fn args
        for a in vargs do
          walkPre ctx a
        return ()

      -- 14. Core builtins, recursors, constructors, and non-predicate data accessors
      let env ← getEnv
      let isCtorOrRec :=
        match env.find? n with
        | some (.ctorInfo _) | some (.recInfo _) | some (.inductInfo _) => true
        | _ => isCasesOnRecursor env n
      let retTyIsPred ← try isPredicateType (← inferType e) catch _ => pure false
      if isCoreLogicOrBuiltin n || isCtorOrRec || !retTyIsPred then
        let vargs ← getInspectableArgs fn args
        for a in vargs do
          walkPre ctx a
        return ()

      -- 15. Unrecognized custom predicate: bounded delta-unfolding (depth ≤ maxDepth)
      if ctx.depth < ctx.maxDepth && !ctx.unfoldingStack.contains n then
        if let some (.defnInfo dinfo) := env.find? n then
          recordUnfolded n
          let prevNonTpl := (← get).sawNonTemplateProp
          let prevFindings := (← get).findings.length
          modify fun st => { st with sawNonTemplateProp := false }
          let unfolded := (dinfo.value.instantiateLevelParams dinfo.levelParams lvls).beta args
          walkPre { ctx with depth := ctx.depth + 1, unfoldingStack := n :: ctx.unfoldingStack } unfolded
          let curSt ← get
          let introducedNonTpl := curSt.sawNonTemplateProp || curSt.findings.length > prevFindings
          modify fun st => { st with sawNonTemplateProp := prevNonTpl || introducedNonTpl }
          if !ctx.inHandleInv && introducedNonTpl then
            recordM7 n "unfolded custom predicate introduces non-template constraints"
          return ()

      -- Opaque / axiom / exceeded max unfold depth custom predicate
      if !ctx.inHandleInv then
        let reason :=
          if ctx.depth ≥ ctx.maxDepth then s!"exceeded max unfold depth ({ctx.maxDepth})"
          else "opaque custom predicate outside Wide Template allowlist"
        recordM7 n reason
      let vargs ← getInspectableArgs fn args
      for a in vargs do
        walkPre ctx a

    | _ =>
      walkPre ctx fn
      for a in args do
        if !(← isProofTerm a) then
          walkPre ctx a

/-- Analyze an elaborated precondition `Expr` (peeling outer function parameters first) and
return `(SpecMetrics, List AuditFinding)` covering markers `M1`–`M7`. -/
def analyzePreExpr (e : Expr) (maxDepth : Nat := 4) : MetaM (SpecMetrics × List AuditFinding) := do
  -- Peel outer parameter lambdas (e.g. `fun g args => ...` or `fun tags owned view m args => ...`)
  -- WITHOUT counting them as quantifiers!
  lambdaTelescope e fun _ body => do
    let (_, st) ← (walkPre { maxDepth } body).run {}
    let mut findings := st.findings
    -- M4: raw pointer-and-length precondition lacking zero-length or null disjunct
    if st.hasRawPtrLenAtom && !st.hasZeroLenOrNullGuard then
      findings := findings ++ [{
        code := .M4_MissingNullWhenZeroLen
        detail := "raw pointer-and-length precondition lacks a zero-length (`= 0`) or `Val.null` disjunct (use `ReadBuf`/`WriteBuf`/`InOutBuf` or `OptReadable`/`OptWritable`)"
      }]
    -- M5: high precondition complexity
    if st.metrics.boolOps ≥ 5 || st.metrics.implications ≥ 1 || st.metrics.quantifiers ≥ 3 then
      findings := findings ++ [{
        code := .M5_HighPrecondComplexity
        detail := s!"precondition complexity exceeds Tier-0 budget (boolOps={st.metrics.boolOps} [limit <5], implications={st.metrics.implications} [limit 0], quantifiers={st.metrics.quantifiers} [limit <3])"
      }]
    return (st.metrics, findings)

/-! ## 5. Postcondition `Expr` Walker (`analyzePostExpr`, M8) -/

/-- Return `true` if `retTy` is a C pointer or array return type (unwrapping qualifiers). -/
private partial def isPtrCTy (e : Expr) : MetaM Bool := do
  let e ← whnf e
  if e.isAppOf ``C99.CTy.ptr || e.isAppOf ``C99.CTy.array then
    return true
  if e.isAppOfArity ``C99.CTy.const_ 1 then
    isPtrCTy e.appArg!
  else if e.isAppOfArity ``C99.CTy.typedef 2 then
    isPtrCTy e.appArg!
  else
    return false

private structure PostWalkState where
  rvAliases : List FVarId := []
  rvBlockFVars : List FVarId := []
  hasValidityForRet : Bool := false
  hasAnyValidityPred : Bool := false
  sawRetCanonOnly : Bool := false

private abbrev PostWalkM := StateRefT PostWalkState MetaM

private def exprMentionsAnyFVar (e : Expr) (fvs : List FVarId) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .fvar id => fvs.contains id
    | _ => false).isSome

/-- Scan the current binder-free layer of `e` for return-value aliases (`rv = dst` or
`rv = .ptr b off`) using the ALREADY-instantiated `FVarId`s of the active scope. -/
private partial def collectLocalAliases (maxDepth depth : Nat) (e : Expr) : PostWalkM Unit := do
  if ← isProofTerm e then return ()
  match e with
  | .mdata _ b => collectLocalAliases maxDepth depth b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n lvls =>
      if n == ``Eq && args.size == 3 then
        let lhs := args[1]!
        let rhs := args[2]!
        let st ← get
        let checkPair (a b : Expr) : PostWalkM Unit := do
          if exprMentionsAnyFVar a st.rvAliases then
            match b with
            | .fvar id =>
              modify fun s => if s.rvAliases.contains id then s else { s with rvAliases := id :: s.rvAliases }
            | _ =>
              if let some (.fvar bid, _) := ptrAddressArgs? b then
                modify fun s => if s.rvBlockFVars.contains bid then s else { s with rvBlockFVars := bid :: s.rvBlockFVars }
        checkPair lhs rhs
        checkPair rhs lhs
        return ()
      if !isWideTemplate n && !isRawPtrLenAtom n && !isStdSepAtom n && !isCoreLogicOrBuiltin n && depth < maxDepth then
        let env ← getEnv
        if let some (.defnInfo dinfo) := env.find? n then
          let retIsPred ← try isPredicateType (← inferType e) catch _ => pure false
          if retIsPred then
            let unfolded := (dinfo.value.instantiateLevelParams dinfo.levelParams lvls).beta args
            collectLocalAliases maxDepth (depth + 1) unfolded
            return ()
      let vargs ← getInspectableArgs fn args
      for a in vargs do
        collectLocalAliases maxDepth depth a
    | _ =>
      collectLocalAliases maxDepth depth fn
      for a in args do
        if !(← isProofTerm a) then
          collectLocalAliases maxDepth depth a
  | _ => return ()

private partial def walkPostValidity (maxDepth depth : Nat) (e : Expr) : PostWalkM Unit := do
  if ← isProofTerm e then return ()
  collectLocalAliases maxDepth depth e
  match e with
  | .mdata _ b => walkPostValidity maxDepth depth b
  | .letE nm ty val body _ =>
    withLetDecl nm ty val fun fvar => do
      let st ← get
      if exprMentionsAnyFVar val st.rvAliases then
        modify fun s =>
          if s.rvAliases.contains fvar.fvarId! then s
          else { s with rvAliases := fvar.fvarId! :: s.rvAliases }
      walkPostValidity maxDepth depth (body.instantiate1 fvar)
  | .lam nm ty body bi =>
    withLocalDecl nm bi ty fun fvar =>
      walkPostValidity maxDepth depth (body.instantiate1 fvar)
  | .forallE nm dom body bi =>
    walkPostValidity maxDepth depth dom
    withLocalDecl nm bi dom fun fvar =>
      walkPostValidity maxDepth depth (body.instantiate1 fvar)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n lvls =>
      if n == ``C99.Logic.RetCanon || n == ``C99.Logic.Canon || n == ``C99.Spec.ValHasCTy then
        modify fun s => { s with sawRetCanonOnly := true }
        return ()
      if isPtrValidityPred n then
        let st ← get
        let tracked := st.rvAliases ++ st.rvBlockFVars
        modify fun s => { s with hasAnyValidityPred := true }
        if args.any (fun a => exprMentionsAnyFVar a tracked) then
          modify fun s => { s with hasValidityForRet := true }
        return ()
      if let some mInfo ← getMatcherInfo? n then
        let firstAlt := mInfo.getFirstAltPos
        for i in [firstAlt : min args.size (firstAlt + mInfo.numAlts)] do
          walkPostValidity maxDepth depth args[i]!
        return ()
      if !isWideTemplate n && !isStdSepAtom n && !isCoreLogicOrBuiltin n && depth < maxDepth then
        let env ← getEnv
        if let some (.defnInfo dinfo) := env.find? n then
          let retIsPred ← try isPredicateType (← inferType e) catch _ => pure false
          if retIsPred then
            let unfolded := (dinfo.value.instantiateLevelParams dinfo.levelParams lvls).beta args
            walkPostValidity maxDepth (depth + 1) unfolded
            return ()
      let vargs ← getInspectableArgs fn args
      for a in vargs do
        walkPostValidity maxDepth depth a
    | _ =>
      walkPostValidity maxDepth depth fn
      for a in args do
        if !(← isProofTerm a) then
          walkPostValidity maxDepth depth a
  | _ => return ()

/-- Analyze a postcondition `Expr` for marker `M8` (`M8_WeakPtrPostcond`).
`retArgIdxFromEnd` identifies which lambda parameter of `postExpr` is the return value `rv`
(e.g. `0` for `PCMFnSpec`/`FnSpec` `fun g args rv => ...`, `2` for `C99.FnContract`
`fun tags owned view m args rv m' view' => ...`). -/
def analyzePostExpr (retTy : Expr) (postExpr : Expr) (maxDepth : Nat := 4)
    (retArgIdxFromEnd : Nat := 0) : MetaM (List AuditFinding) := do
  if !(← isPtrCTy retTy) then
    return []
  lambdaTelescope postExpr fun fvars body => do
    -- Note: `postExpr` may return `PProp` (`Heaplet → Prop`) or `HProp` (`PMem → Prop`),
    -- which could add one extra `h` binder if eta-expanded; identify `rv` by type `Machine.Val`.
    let rvFVars : List FVarId ← do
      let mut valFVars : List FVarId := []
      for fv in fvars do
        let fvTy ← whnf (← inferType fv)
        if fvTy.isConstOf ``Machine.Val then
          valFVars := valFVars ++ [fv.fvarId!]
      if !valFVars.isEmpty then
        pure [valFVars.getLast!]
      else if fvars.size > retArgIdxFromEnd then
        pure [fvars[fvars.size - 1 - retArgIdxFromEnd]!.fvarId!]
      else
        pure []
    let initSt : PostWalkState := { rvAliases := rvFVars }
    let (_, st2) ← (walkPostValidity maxDepth 0 body).run initSt
    -- If `post` guarantees validity for `rv` (or `rv` is equated to a valid pointer/block), pass!
    if st2.hasValidityForRet then
      return []
    else
      let detail :=
        if st2.sawRetCanonOnly then
          "pointer-returning spec postcondition asserts only `RetCanon`/`Canon` without a pointer validity predicate (`PointsToRaw`, `CStrSlice`, `ReadBuf`, `WriteBuf`, `EmbeddedHandle`, etc.)"
        else
          "pointer-returning spec postcondition lacks a pointer validity predicate (`PointsToRaw`, `CStrSlice`, `ReadBuf`, `WriteBuf`, `EmbeddedHandle`, etc.) for the returned pointer"
      return [{ code := .M8_WeakPtrPostcond, detail }]

/-! ## 6. Declaration Extraction, Waiver Application & Full Audit (`auditDecl`) -/

private structure ExtractedSpec where
  fnName : String
  preExprs : List Expr
  postInfo? : Option (Expr × Expr × Nat) -- `(retTy, postExpr, retArgIdxFromEnd)`

private def getStrLitSimple? (e : Expr) : MetaM (Option String) := do
  match ← whnf e with
  | .lit (.strVal s) => return some s
  | _ => return none

private def isTrivialTruePred (e : Expr) : MetaM Bool := do
  lambdaTelescope e fun _ body => do
    let b ← whnf body
    return b.isConstOf ``True || b.isConstOf ``SepLogic.PCM.pemp || b.isConstOf ``C99.Logic.emp

/-- Extract `(fnName, preExprs, postInfo?)` from a Lean declaration of type
`C99.FnContract`, `SepLogic.PCM.PCMFnSpec`, `C99.Logic.FnSpec`, or any `Prop`/`PProp`/`HProp` `def`. -/
private def extractSpecFromDecl (declName : Name) : MetaM ExtractedSpec := do
  let cinfo ← getConstInfo declName
  let some val := cinfo.value?
    | throwError "auditDecl: declaration `{declName}` has no definition body"
  let fallbackName := declName.getString!
  lambdaTelescope val fun _ body => do
    let bodyTy ← whnf (← inferType body)
    if bodyTy.isAppOf ``C99.FnContract then
      let bodyWhnf ← whnf body
      let fnNameE ← whnf (mkApp2 (mkConst ``C99.FnContract.fnName) bodyTy.appArg! bodyWhnf)
      let fnName := (← getStrLitSimple? fnNameE).getD fallbackName
      let retTyE ← whnf (mkApp2 (mkConst ``C99.FnContract.retTy) bodyTy.appArg! bodyWhnf)
      let preE ← whnf (mkApp2 (mkConst ``C99.FnContract.pre) bodyTy.appArg! bodyWhnf)
      let postE ← whnf (mkApp2 (mkConst ``C99.FnContract.post) bodyTy.appArg! bodyWhnf)
      return { fnName, preExprs := [preE], postInfo? := some (retTyE, postE, 2) }
    else if bodyTy.isConstOf ``SepLogic.PCM.PCMFnSpec then
      let bodyWhnf ← whnf body
      let retTyE ← whnf (mkApp (mkConst ``SepLogic.PCM.PCMFnSpec.retTy) bodyWhnf)
      let preE ← whnf (mkApp (mkConst ``SepLogic.PCM.PCMFnSpec.pre) bodyWhnf)
      let preOSE ← whnf (mkApp (mkConst ``SepLogic.PCM.PCMFnSpec.preOS) bodyWhnf)
      let postE ← whnf (mkApp (mkConst ``SepLogic.PCM.PCMFnSpec.post) bodyWhnf)
      let pres := if ← isTrivialTruePred preOSE then [preE] else [preE, preOSE]
      return { fnName := fallbackName, preExprs := pres, postInfo? := some (retTyE, postE, 0) }
    else if bodyTy.isConstOf ``C99.Logic.FnSpec then
      let bodyWhnf ← whnf body
      let retTyE ← whnf (mkApp (mkConst ``C99.Logic.FnSpec.retTy) bodyWhnf)
      let preE ← whnf (mkApp (mkConst ``C99.Logic.FnSpec.pre) bodyWhnf)
      let roE ← whnf (mkApp (mkConst ``C99.Logic.FnSpec.ro) bodyWhnf)
      let postE ← whnf (mkApp (mkConst ``C99.Logic.FnSpec.post) bodyWhnf)
      let pres := if ← isTrivialTruePred roE then [preE] else [preE, roE]
      return { fnName := fallbackName, preExprs := pres, postInfo? := some (retTyE, postE, 0) }
    else if ← isPredicateType bodyTy then
      return { fnName := fallbackName, preExprs := [val], postInfo? := none }
    else
      throwError "auditDecl: `{declName}` has unsupported type `{bodyTy}` (expected `C99.FnContract`, `PCMFnSpec`, `FnSpec`, or a `Prop`/`PProp`/`HProp` predicate)"

private def applyWaivers (declName : Name) (fnName : String) (waivers : List SpecWaiver)
    (findings : List AuditFinding) : List AuditFinding :=
  findings.map fun f =>
    let w? := waivers.find? fun w =>
      w.code == f.code &&
      !w.headerCitation.isEmpty &&
      (w.fnName == fnName || w.fnName == declName.toString ||
       w.fnName == declName.getString! || w.fnName == "*")
    { f with waivedBy? := w? }

private def computeTier (findings : List AuditFinding) : SpecTier :=
  if findings.isEmpty then
    .tier0_TemplatePure
  else if findings.all (fun f => f.waivedBy?.isSome) then
    .tier1_AuditedExtra
  else
    .tier2_Flagged

/-- Audit a Lean specification declaration (`C99.FnContract`, `PCMFnSpec`, `FnSpec`, or
`Prop`/`PProp`/`HProp` precondition `def`) with optional audited waivers and unfold depth. -/
def auditDecl (declName : Name) (waivers : List SpecWaiver := []) (maxDepth : Nat := 4) :
    MetaM SpecAuditReport := do
  let spec ← extractSpecFromDecl declName
  -- Walk all precondition channels (`pre`, plus `ro` or `preOS` when non-trivial) in one
  -- shared `PreWalkState` so metrics & M4 zero-length guards combine cleanly across channels.
  let (_, st) ← (do
    for pe in spec.preExprs do
      lambdaTelescope pe fun _ body =>
        walkPre { maxDepth } body
  ).run {}
  let mut findings := st.findings
  if st.hasRawPtrLenAtom && !st.hasZeroLenOrNullGuard then
    findings := findings ++ [{
      code := .M4_MissingNullWhenZeroLen
      detail := "raw pointer-and-length precondition lacks a zero-length (`= 0`) or `Val.null` disjunct (use `ReadBuf`/`WriteBuf`/`InOutBuf` or `OptReadable`/`OptWritable`)"
    }]
  if st.metrics.boolOps ≥ 5 || st.metrics.implications ≥ 1 || st.metrics.quantifiers ≥ 3 then
    findings := findings ++ [{
      code := .M5_HighPrecondComplexity
      detail := s!"precondition complexity exceeds Tier-0 budget (boolOps={st.metrics.boolOps} [limit <5], implications={st.metrics.implications} [limit 0], quantifiers={st.metrics.quantifiers} [limit <3])"
    }]
  if let some (retTy, postE, retIdx) := spec.postInfo? then
    let postFindings ← analyzePostExpr retTy postE maxDepth retIdx
    findings := findings ++ postFindings
  let waivedFindings := applyWaivers declName spec.fnName waivers findings
  let tier := computeTier waivedFindings
  return {
    name := declName
    tier
    metrics := st.metrics
    findings := waivedFindings
  }

/-- Programmatic audit entrypoint matching `Name → List SpecWaiver → MetaM SpecAuditReport`. -/
def runAuditDecl (declName : Name) (waivers : List SpecWaiver) : MetaM SpecAuditReport :=
  auditDecl declName waivers

/-! ## 7. Human-Readable & JSON Report Formatting -/

/-- Render a `SpecAuditReport` as a concise human-readable report with tier badge,
metrics, and per-finding details. -/
def formatReport (r : SpecAuditReport) : String :=
  let header := s!"[SpecAudit] {r.name} — {r.tier.badge}"
  let metricsLine :=
    s!"  metrics: boolOps={r.metrics.boolOps}, implications={r.metrics.implications}, quantifiers={r.metrics.quantifiers}" ++
    (if r.metrics.unfoldedDefs.isEmpty then ""
     else s!", unfolded={r.metrics.unfoldedDefs.map (·.toString)}") ++
    (if r.metrics.magicConsts.isEmpty then ""
     else s!", magicConsts={r.metrics.magicConsts}") ++
    (if r.metrics.customPreds.isEmpty then ""
     else s!", customPreds={r.metrics.customPreds.map (·.toString)}")
  let findingLines :=
    if r.findings.isEmpty then
      ["  findings: none"]
    else
      r.findings.map fun f =>
        match f.waivedBy? with
        | none => s!"  - [FLAG]   {f.code.label}: {f.detail}"
        | some w => s!"  - [WAIVED] {f.code.label}: {f.detail} (waived by {w.headerCitation}: {w.reason})"
  String.intercalate "\n" ([header, metricsLine] ++ findingLines)

/-- Render a `SpecAuditReport` as machine-readable JSON using `Lean.Json`. -/
def formatReportJson (r : SpecAuditReport) : String :=
  let findingToJson (f : AuditFinding) : Json :=
    let base : List (String × Json) := [
      ("code", Json.str f.code.shortTag),
      ("label", Json.str f.code.label),
      ("detail", Json.str f.detail),
      ("waived", Json.bool f.waivedBy?.isSome)
    ]
    let extra :=
      match f.waivedBy? with
      | none => []
      | some w => [
          ("headerCitation", Json.str w.headerCitation),
          ("waiverReason", Json.str w.reason)
        ]
    Json.mkObj (base ++ extra)
  let metricsJson := Json.mkObj [
    ("boolOps", Json.num r.metrics.boolOps),
    ("implications", Json.num r.metrics.implications),
    ("quantifiers", Json.num r.metrics.quantifiers),
    ("unfoldedDefs", Json.arr (r.metrics.unfoldedDefs.map (fun n => Json.str n.toString)).toArray),
    ("magicConsts", Json.arr (r.metrics.magicConsts.map (fun k => Json.num (JsonNumber.fromNat k))).toArray),
    ("customPreds", Json.arr (r.metrics.customPreds.map (fun n => Json.str n.toString)).toArray)
  ]
  let root := Json.mkObj [
    ("name", Json.str r.name.toString),
    ("tier", Json.str r.tier.codeName),
    ("unwaivedCount", Json.num r.unwaivedFindings.length),
    ("metrics", metricsJson),
    ("findings", Json.arr (r.findings.map findingToJson).toArray)
  ]
  root.pretty

/-! ## 8. Pure-Safe `MetaM` Parsers & Elaborator Commands (`#audit_spec`, `#audit_spec_expect`) -/

private def parseSmellCodeExpr (e : Expr) : MetaM SmellCode := do
  let e ← whnf e
  if e.isConstOf ``SmellCode.M1_InternalStateLeak then return .M1_InternalStateLeak
  if e.isConstOf ``SmellCode.M2_MagicConstInPre then return .M2_MagicConstInPre
  if e.isConstOf ``SmellCode.M3_WholeBlockOrZeroOffset then return .M3_WholeBlockOrZeroOffset
  if e.isConstOf ``SmellCode.M4_MissingNullWhenZeroLen then return .M4_MissingNullWhenZeroLen
  if e.isConstOf ``SmellCode.M5_HighPrecondComplexity then return .M5_HighPrecondComplexity
  if e.isConstOf ``SmellCode.M6_ScalarDomainRestriction then return .M6_ScalarDomainRestriction
  if e.isConstOf ``SmellCode.M7_UnauditedExtraPrecond then return .M7_UnauditedExtraPrecond
  if e.isConstOf ``SmellCode.M8_WeakPtrPostcond then return .M8_WeakPtrPostcond
  throwError "SpecAudit: expected a `SmellCode` constructor, got `{e}`"

private def parseSpecTierExpr (e : Expr) : MetaM SpecTier := do
  let e ← whnf e
  if e.isConstOf ``SpecTier.tier0_TemplatePure then return .tier0_TemplatePure
  if e.isConstOf ``SpecTier.tier1_AuditedExtra then return .tier1_AuditedExtra
  if e.isConstOf ``SpecTier.tier2_Flagged then return .tier2_Flagged
  throwError "SpecAudit: expected a `SpecTier` constructor, got `{e}`"

private partial def parseSmellCodeListExpr (e : Expr) : MetaM (List SmellCode) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then
    return []
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← parseSmellCodeExpr e.appFn!.appArg!
    let tl ← parseSmellCodeListExpr e.appArg!
    return hd :: tl
  else
    throwError "SpecAudit: expected a closed `List SmellCode`, got `{e}`"

private partial def parseWaiverListExpr (e : Expr) : MetaM (List SpecWaiver) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then
    return []
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf e.appFn!.appArg!
    unless hd.isAppOfArity ``SpecWaiver.mk 4 do
      throwError "SpecAudit: expected `SpecWaiver.mk ...`, got `{hd}`"
    let wargs := hd.getAppArgs
    let some fnName ← getStrLitSimple? wargs[0]!
      | throwError "SpecAudit: waiver `fnName` must reduce to a string literal"
    let code ← parseSmellCodeExpr wargs[1]!
    let some citation ← getStrLitSimple? wargs[2]!
      | throwError "SpecAudit: waiver `headerCitation` must reduce to a string literal"
    let some reason ← getStrLitSimple? wargs[3]!
      | throwError "SpecAudit: waiver `reason` must reduce to a string literal"
    let tl ← parseWaiverListExpr e.appArg!
    return { fnName, code, headerCitation := citation, reason } :: tl
  else
    throwError "SpecAudit: expected a closed `List SpecWaiver`, got `{e}`"

private def resolveDeclName (id : Ident) : CommandElabM Name := do
  liftTermElabM (realizeGlobalConstNoOverload id)

private def elabWaiversTerm (waiversStx? : Option Term) : CommandElabM (List SpecWaiver) := do
  match waiversStx? with
  | none => return []
  | some stx =>
    liftTermElabM do
      let expectedTy := mkApp (mkConst ``List [0]) (mkConst ``SpecWaiver)
      let e ← Term.elabTermEnsuringType stx (some expectedTy)
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      parseWaiverListExpr e

private def elabTierTerm (tierStx : Term) : CommandElabM SpecTier := do
  liftTermElabM do
    let e ← Term.elabTermEnsuringType tierStx (some (mkConst ``SpecTier))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    parseSpecTierExpr e

private def elabCodesTerm (codesStx : Term) : CommandElabM (List SmellCode) := do
  liftTermElabM do
    let expectedTy := mkApp (mkConst ``List [0]) (mkConst ``SmellCode)
    let e ← Term.elabTermEnsuringType codesStx (some expectedTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    parseSmellCodeListExpr e

/-- Interactive audit command: prints formatted tier badge, metrics, and findings. -/
syntax "#audit_spec " ident : command
syntax "#audit_spec " ident " with " term : command

/-- Strict CI audit command: logs a warning (failing `--wfail`) on any unwaived `tier2_Flagged` spec. -/
syntax "#audit_spec_strict " ident : command
syntax "#audit_spec_strict " ident " with " term : command

/-- Compile-time regression assertion command: fails elaboration if actual tier or smell codes
do not match expectations. -/
syntax "#audit_spec_expect " ident term : command
syntax "#audit_spec_expect " ident " with " term " tier " term : command
syntax "#audit_spec_expect " ident term " requiring " term : command
syntax "#audit_spec_expect " ident term " exact " term : command
syntax "#audit_spec_expect " ident " with " term " tier " term " requiring " term : command
syntax "#audit_spec_expect " ident " with " term " tier " term " exact " term : command

private def runAuditExpect (id : Ident) (waiversStx? : Option Term) (tierStx : Term)
    (reqCodesStx? : Option Term) (exactMode : Bool) : CommandElabM Unit := do
  let declName ← resolveDeclName id
  let waivers ← elabWaiversTerm waiversStx?
  let expectedTier ← elabTierTerm tierStx
  let report ← liftTermElabM (auditDecl declName waivers)
  if report.tier != expectedTier then
    throwError "SpecAudit assertion failed for `{declName}`: expected `{expectedTier.codeName}`, got `{report.tier.codeName}`.\n{formatReport report}"
  if expectedTier == .tier0_TemplatePure && !report.findings.isEmpty then
    throwError "SpecAudit assertion failed for `{declName}`: expected 0 findings for Tier 0, got:\n{formatReport report}"
  if expectedTier == .tier1_AuditedExtra && !report.unwaivedFindings.isEmpty then
    throwError "SpecAudit assertion failed for `{declName}`: expected 0 unwaived findings for Tier 1, got:\n{formatReport report}"
  if let some codesStx := reqCodesStx? then
    let expectedCodes ← elabCodesTerm codesStx
    let actualCodes := report.allCodes
    for c in expectedCodes do
      unless actualCodes.contains c do
        throwError "SpecAudit assertion failed for `{declName}`: missing expected smell `{c.label}`.\n{formatReport report}"
    if exactMode then
      for c in actualCodes do
        unless expectedCodes.contains c do
          throwError "SpecAudit assertion failed for `{declName}`: unexpected extra smell `{c.label}`.\n{formatReport report}"

elab_rules : command
  | `(command| #audit_spec $id:ident) => do
    let declName ← resolveDeclName id
    let report ← liftTermElabM (auditDecl declName)
    logInfo (formatReport report)
  | `(command| #audit_spec $id:ident with $ws:term) => do
    let declName ← resolveDeclName id
    let waivers ← elabWaiversTerm (some ws)
    let report ← liftTermElabM (auditDecl declName waivers)
    logInfo (formatReport report)
  | `(command| #audit_spec_strict $id:ident) => do
    let declName ← resolveDeclName id
    let report ← liftTermElabM (auditDecl declName)
    if report.tier == .tier2_Flagged then
      logWarning (formatReport report)
    else
      logInfo (formatReport report)
  | `(command| #audit_spec_strict $id:ident with $ws:term) => do
    let declName ← resolveDeclName id
    let waivers ← elabWaiversTerm (some ws)
    let report ← liftTermElabM (auditDecl declName waivers)
    if report.tier == .tier2_Flagged then
      logWarning (formatReport report)
    else
      logInfo (formatReport report)
  | `(command| #audit_spec_expect $id:ident $t:term) =>
    runAuditExpect id none t none false
  | `(command| #audit_spec_expect $id:ident with $ws:term tier $t:term) =>
    runAuditExpect id (some ws) t none false
  | `(command| #audit_spec_expect $id:ident $t:term requiring $codes:term) =>
    runAuditExpect id none t (some codes) false
  | `(command| #audit_spec_expect $id:ident $t:term exact $codes:term) =>
    runAuditExpect id none t (some codes) true
  | `(command| #audit_spec_expect $id:ident with $ws:term tier $t:term requiring $codes:term) =>
    runAuditExpect id (some ws) t (some codes) false
  | `(command| #audit_spec_expect $id:ident with $ws:term tier $t:term exact $codes:term) =>
    runAuditExpect id (some ws) t (some codes) true

end SepLogic.SpecAudit
