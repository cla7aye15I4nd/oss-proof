import C99.Semantics

/-! An opt-in x86-64 LP64 interpretation of pointer-derived integer expressions. -/

namespace C99.LP64

open Machine C99.Sem

/-- Provenance belongs to the current expression result or to the left operand waiting
at a particular frame depth. No origin is retained in memory or across calls. -/
inductive Origin where
  | untracked
  | result (block : BlockId)
  | left (block : BlockId) (depth : Nat)
  deriving DecidableEq

def constantOperand : CExpr → Bool
  | .lit .. | .sizeOfTy _ => true
  | .paren e | .unary .bitNot e => constantOperand e
  | .cast ty e => ty.intKind?.isSome && constantOperand e
  | _ => false

/-- Compute the next origin alongside an ordinary C step. Only unsigned address arithmetic
with a closed right operand carries a block identifier through a binary operator. -/
def advance (origin : Origin) : RunState → Origin
  | .running (.expr es _ _) _ _ _ _ _ => match es, origin with
    | .ret (.rval (.ptr b _) _) (.castF ty :: _), _ =>
      if ty.intKind? == some .u64 then .result b else .untracked
    | .ret (.rval (.int .u64 _) _) (.binLhsF op rhs :: fs), .result b =>
      if (op == .add || op == .sub || op == .bitAnd) && constantOperand rhs then
        .left b fs.length else .untracked
    | .ret (.rval (.int _ _) _) (.binRhsF _ (.int .u64 _) _ :: fs), .left b depth =>
      if fs.length == depth then .result b else .untracked
    | .eval .rval e _, .left b depth =>
      if constantOperand e then .left b depth else .untracked
    | .ret (.rval (.int _ _) _) (.unaryF .bitNot :: _), .left b depth => .left b depth
    | .ret (.rval (.int _ _) _) (.castF ty :: _), .left b depth =>
      if ty.intKind?.isSome then .left b depth else .untracked
    | _, _ => .untracked
  | _ => .untracked

/-- Resolve an address only in its originating live block, including the one-past position.
The two interval checks prevent underflow before conversion to a signed block offset. -/
def inBlock (m : Mem) (b : BlockId) (addr : UInt64) (alignment : Nat) : Option Val := do
  let blk ← m.blocks b
  guard (blk.baseAddr.toNat ≤ addr.toNat)
  let delta := addr.toNat - blk.baseAddr.toNat
  guard (delta ≤ blk.size)
  let off := Int64.ofNat delta
  guard (Mem.isAligned blk off alignment)
  return .ptr b off

/-- An explicitly marked, positive, pointer-derived uintptr_t cast at the top of the C expression stack.
All other operations use the original C99 transition, including its undefined behavior. -/
def recover (prog : Prog) (origin : Origin) : RunState → Option RunState
  | .running (.expr (.ret (.rval (.int .u64 bits) _) (.lp64PtrCastF dst :: fs)) ctx mods) env blks m os k => do
    let .result b := origin | none
    let .ptr el := dst.unqual | none
    guard (bits.toNat ≠ 0)
    let ptr ← inBlock m b (UInt64.ofBitVec bits) (max 1 (alignofTy prog.tags el))
    return .running (.expr (.ret (.rval ptr dst) fs) ctx mods) env blks m os k
  | _ => none

abbrev State := RunState × Origin

inductive Step (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) : State → State → Prop where
  | ordinary {s t origin} (h : recover prog origin s = none) (step : Sem.Step prog cfg ext s t) :
      Step prog cfg ext (s, origin) (t, advance origin s)
  | cast {s t origin} (h : recover prog origin s = some t) :
      Step prog cfg ext (s, origin) (t, .untracked)

/-- Every execution takes the specified number of steps to the endpoint. Each prefix,
including the endpoint, excludes UB, and each nonfinal state makes progress. -/
def SafeSteps (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (finish : State) :
    Nat → State → Prop
  | 0, s => s = finish ∧ ¬ s.1.isUB
  | n + 1, s => ¬ s.1.isUB ∧ (∃ t, Step p cfg ext s t) ∧
      ∀ t, Step p cfg ext s t → SafeSteps p cfg ext finish n t

def Reaches (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s t : RunState) : Prop :=
  ∃ origin, Star (Step prog cfg ext) (s, .untracked) (t, origin)

def Safe (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) : Prop :=
  ∀ t, Reaches prog cfg ext s t → ¬ t.isUB

def TerminatesSafely (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) : Prop :=
  Safe prog cfg ext s ∧ ∃ v m os, Reaches prog cfg ext s (.returned v m os)

end C99.LP64
