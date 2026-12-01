import C99.Spec

/-!
# libpsl's `qsort` boundary

This is a source-level contract for the `qsort` calls made by libpsl.  The
abstract sorter may reorder entries, but its result is a permutation of the
initialized element byte slices from the input array.  Its only memory writes
are inside that array.  Comparator calls are represented by ordinary C
`callState` executions through `Sem.Step`; the comparator must be an actual
internal function definition, and its safety/purity obligation is explicit in
`ComparatorSafeOnArray` so callers cannot silently assume it.

The contract does not prescribe a sorting algorithm or comparator ordering.
It describes the memory-safety boundary needed by the translated library.
-/

namespace Libpsl.External.Sort

open C99 Machine C99.Sem C99.Spec

/-- The source-level external symbol covered by this module. -/
def coveredSymbols : List String := ["qsort"]

/-- An array region passed to `qsort`. `offset` is a nonnegative byte offset
within `block`; each entry occupies exactly `width` bytes. -/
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

/-- Read the raw bytes of one element, preserving pointer fragments as well as
ordinary byte values. -/
def entryBytes? (a : Region) (m : Mem) (i : Nat) : Option (List MemByte) :=
  if i < a.count then Mem.readBytes m a.block (Int64.ofNat (a.offset + i * a.width)) a.width
  else none

/-- The ordered element representation of the whole array, when every element
lies in the live block. -/
def entries? (a : Region) (m : Mem) : Option (List (List MemByte)) :=
  (List.range a.count).mapM (entryBytes? a m)

/-- No byte in any element is indeterminate. Pointer/function fragments are
initialized bytes and remain intact as part of an element. -/
def InitializedEntries (xs : List (List MemByte)) : Prop :=
  ∀ chunk, chunk ∈ xs → ∀ byte, byte ∈ chunk → byte ≠ .undef

/-- A region is a live, writable, in-bounds array with initialized entries.
The `2^63` limits ensure the encoded offsets are representable in this machine
model. -/
def ValidRegion (a : Region) (m : Mem) : Prop :=
  0 < a.width ∧ a.offset < ptrDiffLimit ∧ a.bytes < ptrDiffLimit ∧
  ∃ blk, m.blocks a.block = some blk ∧ blk.perm = .rw ∧
    Mem.inBounds blk (Int64.ofNat a.offset) a.bytes = true ∧
    (entries? a m).isSome ∧
    ∃ xs, entries? a m = some xs ∧ InitializedEntries xs

/-- The array's block and every other existing block retain their metadata;
all bytes outside the original array extent are unchanged. -/
def FrameOutsideRegion (a : Region) (m m' : Mem) : Prop :=
  (∀ b, b ≠ a.block → m'.blocks b = m.blocks b) ∧
  ∃ before after,
    m.blocks a.block = some before ∧ m'.blocks a.block = some after ∧
    after.size = before.size ∧ after.align = before.align ∧
    after.perm = before.perm ∧ after.kind = before.kind ∧
    after.baseAddr = before.baseAddr ∧
    ∀ i, (i < a.offset ∨ a.offset + a.bytes ≤ i) →
      after.bytes i = before.bytes i

/-- A completed comparator call. `callee` is looked up in the actual program,
the two arguments are valid array-entry addresses, and the call executes via
the C small-step semantics to an i32 return without UB. The callback leaves
all modeled blocks unchanged; its temporary stack frame is released by the
ordinary return semantics. -/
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

/-- The comparator obligation required at a `qsort` call. It covers every pair
of entries in every byte permutation that qsort may produce, and requires an
actual safe, terminating internal C function call with no visible memory
effects. This is deliberately a caller proof obligation, not an assumption
inside the qsort implementation. -/
def ComparatorSafeOnArray (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (a : Region) (comparator : String) (m : Mem) (os : OSState) : Prop :=
  ∃ initial, entries? a m = some initial ∧ InitializedEntries initial ∧
    ∀ current mNow osNow,
      osNow = os →
      entries? a mNow = some current → current.Perm initial →
      FrameOutsideRegion a m mNow →
      ∀ i j, i < a.count → j < a.count →
        ComparatorCall prog cfg ext gEnv a comparator mNow osNow i j

/-- A qsort invocation has the C ABI argument tuple used by this project and
the preconditions needed to move complete, initialized elements. -/
def qsortPre (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (gEnv : Env) (args : List Val) (m : Mem) (os : OSState) : Prop :=
  ∃ a comparator,
    args = [a.ptr, .int .u64 (BitVec.ofNat 64 a.count),
      .int .u64 (BitVec.ofNat 64 a.width), .fnPtr comparator] ∧
    ValidRegion a m ∧ ComparatorSafeOnArray prog cfg ext gEnv a comparator m os

/-- Successful qsort effects: the same initialized elements in some order,
with all memory outside the supplied array unchanged. -/
def qsortPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem)
    (os os' : OSState) : Prop :=
  ∃ a comparator before after,
    args = [a.ptr, .int .u64 (BitVec.ofNat 64 a.count),
      .int .u64 (BitVec.ofNat 64 a.width), .fnPtr comparator] ∧
    rv = .void ∧ os' = os ∧
    entries? a m = some before ∧ InitializedEntries before ∧
    entries? a m' = some after ∧ List.Perm after before ∧
    FrameOutsideRegion a m m'

/-- The successful return relation for a qsort call from a valid caller state.
It carries an explicit witness that the comparator was called through the
actual internal C definition at a pair of valid array entries. -/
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

/-- The fixed handler contract for the qsort symbol, parameterized by the
program whose internal comparator is invoked. Invalid calls may reach the
external UB outcome; valid calls must obey `qsortOutcome`. -/
structure SortContracts (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) : Prop where
  qsort : ∀ args m os out,
    ext "qsort" args m os out ↔ qsortOutcome prog cfg ext prog.globalEnv args m os out

end Libpsl.External.Sort
