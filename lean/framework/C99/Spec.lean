import C99.Semantics

/-!
# Contract and Statement Vocabulary (`C99.Spec`)

Project-agnostic predicates for writing function contracts and safety statements over
`Machine.Mem` and `C99.Sem`: block sets, readable / writable ranges, frame and leak conditions,
struct-field reads, and the state that calls a function with given arguments.
-/

namespace C99.Spec

open C99 Machine C99.Sem

/-- Abstract predicate classifying library-owned heap blocks. -/
abbrev BlockSet := BlockId → Prop

def DisjointSets (a b : BlockSet) : Prop := ∀ x, ¬ (a x ∧ b x)

def PtrBlock (p : Val) : Option BlockId := p.address?.map Prod.fst

def ZeroPtr (p : Val) : Prop :=
  ∃ b origin, p = .ptr b 0 origin

def PtrDisjoint (p q : Val) : Prop :=
  ∀ b, PtrBlock p = some b → PtrBlock q ≠ some b

def DisjointFrom (p : Val) (owned : BlockSet) : Prop :=
  ∀ b, PtrBlock p = some b → ¬ owned b

def writes (ps : List Val) : BlockSet :=
  fun b => ∃ p ∈ ps, PtrBlock p = some b

/-- Readable byte slice `[p, p + len)` in `m` with initialized bytes. -/
def Readable (m : Mem) (p : Val) (len : Nat) : Prop :=
  ∃ b off blk origin, p = .ptr b off origin ∧ m.blocks b = some blk ∧ Mem.inBounds blk off len ∧ PtrOrigin.covers origin off.toInt len ∧
    ∀ i < len, ∃ byte, blk.bytes (off.toInt.toNat + i) = .byte byte

/-- Writable byte slice `[p, p + len)` in `m`. -/
def Writable (m : Mem) (p : Val) (len : Nat) : Prop :=
  ∃ b off blk origin, p = .ptr b off origin ∧ m.blocks b = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk off len ∧ PtrOrigin.covers origin off.toInt len

def OptReadable (m : Mem) (p : Val) (len : Nat) : Prop :=
  (p = .null ∧ len = 0) ∨ Readable m p len

def OptWritable (m : Mem) (p : Val) (len : Nat) : Prop :=
  (p = .null ∧ len = 0) ∨ Writable m p len

/-- Aligned, writable storage cell of C type `ty`. -/
def TypedCell (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) : Prop :=
  ∃ b off blk origin, p = .ptr b off origin ∧ m.blocks b = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk off (sizeofTy tags ty) ∧ PtrOrigin.covers origin off.toInt (sizeofTy tags ty) ∧
    Mem.isAligned blk off (alignofTy tags ty) = true

def OptTypedCell (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) : Prop :=
  p = .null ∨ TypedCell tags m p ty

/-- NUL-terminated readable C string at `p`. -/
def CString (m : Mem) (p : Val) : Prop :=
  ∃ b off len origin, p = .ptr b off origin ∧ m.strlenAt b off = some len ∧ PtrOrigin.covers origin off.toInt (len + 1)

def OptCString (m : Mem) (p : Val) : Prop :=
  p = .null ∨ CString m p

/-- Format string safe for `vsnprintf`/`snprintf` (NUL-terminated, no `%n`). -/
def SafeFmtString (m : Mem) (p : Val) : Prop :=
  ∃ b off origin, p = .ptr b off origin ∧ Libc.printfFmtOk m b off origin

/-- Pre-existing caller blocks outside `allowed` are preserved; new blocks outside `allowed` are RO string literals. -/
def FramePreserved (m m' : Mem) (allowed : BlockSet) : Prop :=
  (∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b) ∧
  (∀ b blk, m.blocks b = none → m'.blocks b = some blk → ¬ allowed b →
    blk.kind = .global ∧ blk.perm = .ro)

/-- Every newly allocated heap block in `m'` is tracked in `owned'`. -/
def NoHeapLeak (m m' : Mem) (owned' : BlockSet) : Prop :=
  ∀ b blk, m'.blocks b = some blk → blk.kind = .heap → (m.blocks b).isSome ∨ owned' b

/-- Newly library-owned blocks were absent in `m`. -/
def OwnedFresh (m : Mem) (owned owned' : BlockSet) : Prop :=
  ∀ b, owned' b → owned b ∨ (m.blocks b).isNone = true

/-- OS state invariants preserved across one library API call. -/
def OSStepPreserved (m : Mem) (os os' : OSState) : Prop :=
  os'.errnoBlk = os.errnoBlk ∧
  (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
  (∀ b, os'.strerrorBlk = some b → os.strerrorBlk = some b ∨ (m.blocks b).isNone = true)

def readField? (tags : TypeEnv) (m : Mem) (p : Val) (structTag fld : String) : Option Val := do
  let .ptr b off origin := p | none
  guard (PtrOrigin.covers origin off.toInt (sizeofTy tags (.structTy structTag)))
  let (foff, fty) ← fieldLayout? tags (.structTy structTag) fld
  let .rval v _ ← Sem.readSelection tags m [] .rval [] b (Int64.ofInt (off.toInt + foff)) fty origin (some fld) | none
  return v

def readNatField? (tags : TypeEnv) (m : Mem) (p : Val) (structTag fld : String) : Option Nat := do
  match ← readField? tags m p structTag fld with
  | .int k bv => if !k.signed then some bv.toNat else if 0 ≤ bv.toInt then some bv.toInt.toNat else none
  | _ => none

def readU64? (m : Mem) (p : Val) : Option Nat := do
  let .ptr b off origin := p | none
  guard (PtrOrigin.covers origin off.toInt 8)
  match ← Sem.readVal [] m b off (.int .u64) with
  | .int .u64 bv => some bv.toNat
  | _ => none

/-- Initial small-step execution state calling public symbol `fnName` with ABI arguments `args`. -/
def callState (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState)
    (fnName : String) (args : List Val) : Option RunState := do
  let (retTy, paramTys, variadic) ← prog.fnProtos fnName
  let fnTy := CTy.fnPtr retTy paramTys variadic
  match args.reverse with
  | [] =>
    return .running (.expr (.ret (.rval (.fnPtr fnName) fnTy) [.callFnF []]) .returnVal [])
      gEnv [] m os (.stop retTy)
  | last :: revInit =>
    let done := revInit.reverse.map (·, .void)
    return .running (.expr (.ret (.rval last .void) [.callArgF fnName fnTy done []]) .returnVal [])
      gEnv [] m os (.stop retTy)
/-- C ABI well-typedness predicate for incoming arguments passed to `callState`. -/
def ValHasCTy (ty : CTy) (v : Val) : Prop :=
  match ty.unqual with
  | .int k => ∃ bv, v = .int k bv
  | .enumTy _ isU => ∃ bv, v = .int (if isU then .u32 else .i32) bv
  | .ptr _ | .array _ _ => v = .null ∨ ∃ b off origin, v = .ptr b off origin
  | .fnPtr _ _ _ => v = .null ∨ ∃ sym, v = .fnPtr sym
  | .vaList => v = .vaList true
  | .void => v = .void
  | _ => True

end C99.Spec
