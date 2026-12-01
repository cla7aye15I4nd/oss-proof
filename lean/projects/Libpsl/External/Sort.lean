import C99.Spec

/-! External C-boundary contracts are summarized in `docs/SAFETY.md`, section “libpsl external contracts”. -/

namespace Libpsl.External.Sort

open C99 Machine C99.Sem C99.Spec

def coveredSymbols : List String := ["qsort"]

structure Region where
  block : BlockId
  offset : Nat
  count : Nat
  width : Nat
  deriving DecidableEq, Repr

def Region.ptr (a : Region) : Val := .ptr a.block (Int64.ofNat a.offset)

def Region.bytes (a : Region) : Nat := a.count * a.width

def Region.entryPtr (a : Region) (i : Nat) : Val :=
  .ptr a.block (Int64.ofNat (a.offset + i * a.width))

def entryBytes? (a : Region) (m : Mem) (i : Nat) : Option (List MemByte) :=
  if i < a.count then Mem.readBytes m a.block (Int64.ofNat (a.offset + i * a.width)) a.width
  else none

def entries? (a : Region) (m : Mem) : Option (List (List MemByte)) :=
  (List.range a.count).mapM (entryBytes? a m)

def InitializedEntries (xs : List (List MemByte)) : Prop :=
  ∀ chunk, chunk ∈ xs → ∀ byte, byte ∈ chunk → byte ≠ .undef

def ValidRegion (a : Region) (m : Mem) : Prop :=
  0 < a.width ∧ a.offset < ptrDiffLimit ∧ a.bytes < ptrDiffLimit ∧
  ∃ blk, m.blocks a.block = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk (Int64.ofNat a.offset) a.bytes = true ∧
    (entries? a m).isSome ∧
    ∃ xs, entries? a m = some xs ∧ InitializedEntries xs

def FrameOutsideRegion (a : Region) (m m' : Mem) : Prop :=
  (∀ b, b ≠ a.block → m'.blocks b = m.blocks b) ∧
  ∃ before after,
    m.blocks a.block = some before ∧ m'.blocks a.block = some after ∧
    after.size = before.size ∧ after.align = before.align ∧
    after.perm = before.perm ∧ after.kind = before.kind ∧
    after.baseAddr = before.baseAddr ∧
    ∀ i, (i < a.offset ∨ a.offset + a.bytes ≤ i) →
      after.bytes i = before.bytes i

/-- A safe actual C comparator call on two valid entries; it preserves all blocks. -/
def ComparatorCall (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (a : Region) (comparator : String)
    (m : Mem) (os : OSState) (i j : Nat) : Prop :=
  i < a.count ∧ j < a.count ∧
  ∃ fn s0 result m' os',
    prog.fns comparator = some fn ∧
    prog.fnProtos comparator = some (fn.retTy, fn.params.map (·.ty), fn.variadic) ∧
    fn.variadic = false ∧
    fn.retTy.unqual = .int .i32 ∧
    fn.params.map (·.ty) = [.ptr (.const_ .void), .ptr (.const_ .void)] ∧
    callState prog gEnv m os comparator [a.entryPtr i, a.entryPtr j] = some s0 ∧
    Safe prog cfg ext s0 ∧
    Star (Step prog cfg ext) s0 (.returned (.int .i32 result) m' os') ∧
    os' = os ∧ ∀ b, m'.blocks b = m.blocks b

/-- Caller obligation for actual safe comparator calls on every pair in every valid permutation. -/
def ComparatorSafeOnArray (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (a : Region) (comparator : String) (m : Mem) (os : OSState) : Prop :=
  ∃ initial, entries? a m = some initial ∧ InitializedEntries initial ∧
    ∀ current mNow osNow,
      osNow = os →
      entries? a mNow = some current → current.Perm initial →
      FrameOutsideRegion a m mNow →
      ∀ i j, i < a.count → j < a.count →
        ComparatorCall prog cfg ext gEnv a comparator mNow osNow i j

/-- The project ABI arguments and preconditions for moving initialized elements. -/
def qsortPre (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (args : List Val) (m : Mem) (os : OSState) : Prop :=
  ∃ a comparator,
    args = [a.ptr, .int .u64 (BitVec.ofNat 64 a.count),
      .int .u64 (BitVec.ofNat 64 a.width), .fnPtr comparator] ∧
    ValidRegion a m ∧ ComparatorSafeOnArray prog cfg ext gEnv a comparator m os

/-- Successful `qsort` preserves the initialized element permutation and outside bytes; allocation IDs are monotone. -/
def qsortPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem)
    (os os' : OSState) : Prop :=
  ∃ a comparator before after,
    args = [a.ptr, .int .u64 (BitVec.ofNat 64 a.count),
      .int .u64 (BitVec.ofNat 64 a.width), .fnPtr comparator] ∧
    rv = .void ∧ os' = os ∧
    m.nextBlock ≤ m'.nextBlock ∧
    entries? a m = some before ∧ InitializedEntries before ∧
    entries? a m' = some after ∧ List.Perm after before ∧
    FrameOutsideRegion a m m'

/-- `qsort` return relation with an actual internal comparator-call witness. -/
def qsortOutcome (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ub => ¬ qsortPre prog cfg ext gEnv args m os
  | .ok rv m' os' =>
      qsortPre prog cfg ext gEnv args m os ∧ qsortPost args m rv m' os os' ∧
      match args with
      | [_, .int .u64 n, .int .u64 _, .fnPtr comparator] =>
          if n.toNat ≤ 1 then True else
            ∃ a mCall osCall initial current i j,
              args = [a.ptr, .int .u64 (BitVec.ofNat 64 a.count),
              .int .u64 (BitVec.ofNat 64 a.width), .fnPtr comparator] ∧
              entries? a m = some initial ∧
              entries? a mCall = some current ∧
              current.Perm initial ∧
              FrameOutsideRegion a m mCall ∧ osCall = os ∧
              ComparatorCall prog cfg ext gEnv a comparator mCall osCall i j
      | _ => False

/-- The `qsort` handler contract parameterized by the program's internal comparator. -/
structure SortContracts (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) : Prop where
  qsort : ∀ args m os out,
    ext "qsort" args m os out ↔ qsortOutcome prog cfg ext prog.globalEnv args m os out

end Libpsl.External.Sort
