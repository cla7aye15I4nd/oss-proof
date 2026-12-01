import C99.Spec

/-!
# Modeled libpsl Runtime Contracts

This file defines the explicit operation contracts for modeled libc calls,
including fixed validity conditions and outcomes.  Derivation lemmas live in
`Libpsl.Proof.External.Contracts` so the reader-facing boundary stays small.
-/

namespace Libpsl.External

open C99 Machine C99.Spec

/-- Exact call domains covered by the modeled machine boundary. -/
def coveredSymbols : List String :=
  ["malloc", "calloc", "realloc", "free", "memcpy", "memchr", "strlen"]

/-- A handler-parametric boundary requires agreement with the actual machine
semantics for every operation in this component. -/
def strlenPre (args : List Val) (m : Mem) : Prop :=
  ∃ b off len, args = [.ptr b off] ∧ m.strlenAt b off = some len

/-- `strlen` returns the first NUL offset and has no memory or OS effects. -/
def strlenPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem) (os os' : OSState) : Prop :=
  Libc.ExtOk "strlen" args m os rv m' os'

def freePre (args : List Val) (m : Mem) : Prop :=
  args = [.null] ∨ ∃ b m', args = [.ptr b 0] ∧ m.free b = some m'

/-- A successful `free` either preserves memory for null or performs exactly
the corresponding machine heap release. -/
def freePost (args : List Val) (m : Mem) (rv : Val) (m' : Mem) (os os' : OSState) : Prop :=
  Libc.ExtOk "free" args m os rv m' os'

/-- `free` changes only the heap block named by its base pointer. -/
def freeModifies (args : List Val) : BlockId → Prop :=
  fun b => args = [.ptr b 0]

def mallocPre (args : List Val) : Prop := ∃ n, args = [.int .u64 (BitVec.ofNat 64 n)]

/-! The configured x86-64 glibc allocator preserves the caller's TLS identity and read
budget. Successful allocation leaves errno untouched; a failed allocation may
set the existing errno cell to Linux `ENOMEM` (12). -/

def AllocErrnoFailure (m : Mem) (os : OSState) (m' : Mem) : Prop :=
  m' = m ∨ Libc.writeErrno m os 12 = some m' ∧
    FramePreserved m m' (fun b => b = os.errnoBlk)

def MallocOk (args : List Val) (m : Mem) (os : OSState)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧
    (rv = .null ∧ AllocErrnoFailure m os m' ∨
     ∃ b off, rv = .ptr b off ∧ Libc.ExtOk "malloc" args m os rv m' os)

def MallocStep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ok rv m' os' => MallocOk args m os rv m' os'
  | .ub => ¬ ∃ rv m' os', MallocOk args m os rv m' os'

def mallocPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem) (os os' : OSState) : Prop :=
  MallocOk args m os rv m' os'

def callocPre (args : List Val) : Prop :=
  ∃ k n, args = [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)]

def CallocOk (args : List Val) (m : Mem) (os : OSState)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧
    (rv = .null ∧ AllocErrnoFailure m os m' ∨
     ∃ b off, rv = .ptr b off ∧ Libc.ExtOk "calloc" args m os rv m' os)

def CallocStep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ok rv m' os' => CallocOk args m os rv m' os'
  | .ub => ¬ ∃ rv m' os', CallocOk args m os rv m' os'

def callocPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem) (os os' : OSState) : Prop :=
  CallocOk args m os rv m' os'

def memcpyPre (args : List Val) (m : Mem) : Prop :=
  ∃ bd bs od os_ n bytes m',
    args = [.ptr bd od, .ptr bs os_, .int .u64 (BitVec.ofNat 64 n)] ∧
    Libc.ptrDisjointOrEq bd od bs os_ n = true ∧
    m.readBytes bs os_ n = some bytes ∧ m.writeBytes bd od bytes = some m'

def memcpyPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem) (os os' : OSState) : Prop :=
  Libc.ExtOk "memcpy" args m os rv m' os'

def memchrPre (args : List Val) (m : Mem) : Prop :=
  ∃ b off c n ret, args = [.ptr b off, .int .i32 c, .int .u64 n] ∧
    Libc.memchrStep m b off (UInt8.ofNat (c.toNat % 256)) n.toNat = some ret

def memchrPost (args : List Val) (m : Mem) (rv : Val) (m' : Mem) (os os' : OSState) : Prop :=
  Libc.ExtOk "memchr" args m os rv m' os'

structure CoreLibcContracts (ext : ExtHandler) : Prop where
  malloc : ∀ args m os out, ext "malloc" args m os out ↔ MallocStep args m os out
  calloc : ∀ args m os out, ext "calloc" args m os out ↔ CallocStep args m os out
  strlen : ∀ args m os out, ext "strlen" args m os out ↔ Libc.ExtStep "strlen" args m os out
  free : ∀ args m os out, ext "free" args m os out ↔ Libc.ExtStep "free" args m os out
  memcpy : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out
  memchr : ∀ args m os out, ext "memchr" args m os out ↔ Libc.ExtStep "memchr" args m os out

/-! ## glibc `realloc` contract -/

/-- Successful `realloc` results. A non-null old pointer is a live heap base;
ordinary failure preserves the entire old memory. On this pinned glibc
boundary, a zero-size request frees a non-null old allocation and returns
null. Successful resizing uses a fresh logical block, may reuse the old native
address, and preserves the old byte prefix up to the smaller allocation size.
-/
inductive ReallocOk : List Val → Mem → Val → Mem → Prop where
  | nullFailure (n : Nat) (m : Mem) :
      ReallocOk [.null, .int .u64 (BitVec.ofNat 64 n)] m .null m
  | nullSuccess (n : Nat) (hn : n < ptrDiffLimit) (base : UInt64)
      (hba : base.toNat % 16 = 0) (m m' : Mem) (bid : BlockId)
      (halloc : m.alloc n 16 .rw .heap base (fun _ => .undef) hn (by decide) hba = (bid, m')) :
      ReallocOk [.null, .int .u64 (BitVec.ofNat 64 n)] m (.ptr bid 0) m'
  | failure (b : BlockId) (n : Nat) (hn : 0 < n) (blk : Block) (m : Mem)
      (hblk : m.blocks b = some blk) (hheap : blk.kind = .heap) :
      ReallocOk [.ptr b 0, .int .u64 (BitVec.ofNat 64 n)] m .null m
  | zeroSize (b : BlockId) (blk : Block) (m m' : Mem)
      (hblk : m.blocks b = some blk) (hheap : blk.kind = .heap)
      (hfree : m.free b = some m') :
      ReallocOk [.ptr b 0, .int .u64 0] m .null m'
  | resize (b : BlockId) (n : Nat) (hn : 0 < n) (old : Block)
      (hsize : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0)
      (m mfree m' : Mem) (newBlock : BlockId)
      (hblk : m.blocks b = some old) (hheap : old.kind = .heap)
      (hfree : m.free b = some mfree)
      (halloc : mfree.alloc n 16 .rw .heap base
        (fun i => if i < min old.size n then old.bytes i else .undef)
        hsize (by decide) hba = (newBlock, m')) :
      ReallocOk [.ptr b 0, .int .u64 (BitVec.ofNat 64 n)] m (.ptr newBlock 0) m'

def ReallocErrnoAllowed (args : List Val) : Prop :=
  (∃ n, args = [.null, .int .u64 (BitVec.ofNat 64 n)]) ∨
  (∃ b n, 0 < n ∧ args = [.ptr b 0, .int .u64 (BitVec.ofNat 64 n)])

def ReallocOkWithErrno (args : List Val) (m : Mem) (os : OSState)
    (m' : Mem) : Prop :=
  ReallocOk args m .null m' ∨
  (ReallocErrnoAllowed args ∧ ∃ mBase,
    ReallocOk args m .null mBase ∧
    Libc.writeErrno mBase os 12 = some m' ∧
    FramePreserved mBase m' (fun b => b = os.errnoBlk))

def ReallocCallOk (args : List Val) (m : Mem) (os : OSState)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧
    (ReallocOkWithErrno args m os m' ∧ rv = .null ∨
     ∃ b off, rv = .ptr b off ∧ ReallocOk args m rv m')

def ReallocStep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome → Prop
  | .ok rv m' os' => ReallocCallOk args m os rv m' os'
  | .ub => ¬ ∃ rv m' os', ReallocCallOk args m os rv m' os'

/-- C's valid `realloc` inputs are null or a live heap allocation's base
pointer. Size zero is supported under the pinned glibc behavior recorded above.
-/
def reallocPre (args : List Val) (m : Mem) : Prop :=
  (∃ n, args = [.null, .int .u64 (BitVec.ofNat 64 n)]) ∨
  (∃ b n blk, args = [.ptr b 0, .int .u64 (BitVec.ofNat 64 n)] ∧
    m.blocks b = some blk ∧ blk.kind = .heap)

def reallocPost (args : List Val) (m : Mem) (os : OSState)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  ReallocCallOk args m os rv m' os'

/-- A handler that implements the explicit glibc `realloc` transition relation.
The relation is project-specific because `Machine.Libc.ExtStep` does not model
reallocation yet. -/
structure ReallocContracts (ext : ExtHandler) : Prop where
  realloc : ∀ args m os out, ext "realloc" args m os out ↔ ReallocStep args m os out

/-- The concrete handler for this component: existing machine libc semantics
for the modeled functions, extended with the explicit glibc realloc relation. -/
def coreHandlerWithRealloc : ExtHandler := fun fn args m os out =>
  if fn = "realloc" then ReallocStep args m os out
  else if fn = "malloc" then MallocStep args m os out
  else if fn = "calloc" then CallocStep args m os out
  else Libc.ExtStep fn args m os out

end Libpsl.External
