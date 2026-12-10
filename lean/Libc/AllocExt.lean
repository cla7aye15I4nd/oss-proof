import Libc.Alloc

/-!
# Extended Memory Allocation, Mapping & C11 Atomic/Builtin Model (`Libc.AllocExt`)

Executable C11/POSIX/Linux x86-64 models for `posix_memalign`, `aligned_alloc`, `mmap`, `munmap`,
`mprotect`, `madvise`, `mlock`, extended C11 atomics (`__c11_atomic_{load,store,exchange,compare_exchange}`),
and extra bit builtins (`__builtin_bswap{16,32}`, `__builtin_popcount`). (`reallocarray` runs via compiled `Musl`.)
-/

namespace Libc

open Core Semantics

private def isPowerOfTwo (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0
private def max16 (n : Nat) : { a : Nat // 0 < a } :=
  if h : 16 ≤ n then ⟨n, Nat.lt_of_lt_of_le (by decide) h⟩ else ⟨16, by decide⟩

private def allocAlignedHeap (o : Oracle) (al sz : Nat) (m : Mem) : Option (Val × Mem) :=
  if hsz : o.fail = false ∧ sz < ptrDiffLimit then
    let effAl := max16 al
    let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase (o.base 0) sz effAl.1 effAl.2
    let (bid, m') := m.allocArr sz effAl.1 .rw .libcHeap ba (Array.replicate sz .undef) Array.size_replicate hsz.2 effAl.2 hpos hba hdisj
    some (.ptr bid 0 ⟨0, sz, Nat.zero_le _⟩, m')
  else none

/-- `int posix_memalign(void **memptr, size_t alignment, size_t size)`. -/
def posixMemalign (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm, .int .u64 alignBv, .int .u64 sizeBv] =>
    if !writableAt m (.ptr bm om sm) 8 then .ub
    else
      let al := alignBv.toNat
      if al < 8 || al % 8 != 0 || !isPowerOfTwo al then okI32 errnoEINVAL m os
      else match allocAlignedHeap o al sizeBv.toNat m with
        | some (p, m1) => match writePtrAt m1 bm om sm p with | some m2 => okI32 0 m2 os | none => .ub
        | none => okI32 errnoENOMEM m os
  | _ => .ub

/-- `void *aligned_alloc(size_t alignment, size_t size)`. -/
def alignedAlloc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 alignBv, .int .u64 sizeBv] =>
    if !isPowerOfTwo alignBv.toNat then .ok .null (setErrno m os errnoEINVAL) os
    else match allocAlignedHeap o alignBv.toNat sizeBv.toNat m with
      | some (p, m') => .ok p m' os
      | none => .ok .null (setErrno m os errnoENOMEM) os
  | _ => .ub

/-- `void *mmap(void *addr, size_t length, int prot, int flags, int fd, off_t offset)`. -/
def mmap (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [addr, .int .u64 lenBv, .int .i32 protBv, .int .i32 _, .int .i32 _, .int .i64 offBv] =>
    match addr with
    | .null | .ptr _ _ _ =>
      let len := lenBv.toNat
      if len == 0 || offBv.toInt < 0 then .ok .null (setErrno m os errnoEINVAL) os
      else if hsz : o.fail = false ∧ len < ptrDiffLimit then
        let perm : Perm := if (protBv.toNat &&& 2) != 0 then .rw else .ro
        let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase (o.base 0) len 4096 (by decide)
        let init : Nat → MemByte := if o.bytes.isEmpty then fun _ => .byte 0 else fun i => .byte (o.bytes.getD i 0)
        let (bid, m') := m.alloc len 4096 perm (.customHeap "mmap") ba init hsz.2 (by decide) hpos hba hdisj
        .ok (.ptr bid 0 ⟨0, len, Nat.zero_le _⟩) m' os
      else .ok .null (setErrno m os errnoENOMEM) os
    | _ => .ub
  | _ => .ub

/-- `int munmap(void *addr, size_t length)`. -/
def munmap (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off _, .int .u64 lenBv] =>
    if off == 0 && lenBv.toNat > 0 then
      match m.freeInDomain b (.customHeap "mmap") with | some m' => okI32 0 m' os | none => errI32 errnoEINVAL m os
    else errI32 errnoEINVAL m os
  | [.null, .int .u64 _] => errI32 errnoEINVAL m os
  | _ => .ub

/-- `int mprotect(void *addr, size_t len, int prot)`. -/
def mprotect (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .u64 lenBv, .int .i32 protBv] =>
    match m.blocks b with
    | some blk =>
      if !Mem.inSubBounds blk sub off lenBv.toNat then .ub
      else
        let m' := if blk.domain == .customHeap "mmap" then
          (m.setPerm b (if (protBv.toNat &&& 2) != 0 then .rw else .ro)).getD m else m
        okI32 0 m' os
    | none => .ub
  | _ => .ub

/-- `int madvise(void *addr, size_t length, int advice)`. -/
def madvise (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [addr, .int .u64 lenBv, .int .i32 _] => if readableAt m addr lenBv.toNat then okI32 0 m os else .ub
  | _ => .ub

/-- `int mlock(const void *addr, size_t len)`. -/
def mlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [addr, .int .u64 lenBv] => if readableAt m addr lenBv.toNat then okI32 0 m os else .ub
  | _ => .ub

private def atomicValTy? : Val → Option CTy
  | .int k _ => some (.int k)
  | .bool _ => some .bool
  | .ptr _ _ _ | .null | .fnPtr _ _ => some (.ptr .void)
  | _ => none

private def atomicValEq : Val → Val → Bool
  | .ptr b1 o1 _, .ptr b2 o2 _ => b1 == b2 && o1 == o2
  | v1, v2 => v1 == v2

/-- `void __c11_atomic_store(_Atomic T *obj, T desired, int order)`. -/
def atomicStore (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, desired, .int .i32 _] =>
    match atomicValTy? desired |>.bind (m.writeTyped {} b off sub · desired) with
    | some m' => .ok .void m' os
    | none => .ub
  | _ => .ub

/-- `T __c11_atomic_exchange(_Atomic T *obj, T desired, int order)`. -/
def atomicExchange (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, desired, .int .i32 _] =>
    match atomicValTy? desired with
    | some ty =>
      match m.readTyped {} b off sub ty, m.writeTyped {} b off sub ty desired with
      | some old, some m' => .ok old m' os
      | _, _ => .ub
    | none => .ub
  | _ => .ub

/-- `_Bool __c11_atomic_compare_exchange_{strong,weak}(obj, expected, desired, succ, fail)`. -/
def atomicCmpXchg (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .ptr be oe se, desired, .int .i32 _, .int .i32 _] =>
    match atomicValTy? desired with
    | some ty =>
      match m.readTyped {} b off sub ty, m.readTyped {} be oe se ty with
      | some actual, some expVal =>
        if atomicValEq actual expVal then
          match m.writeTyped {} b off sub ty desired with | some m' => .ok (.bool true) m' os | none => .ub
        else
          match m.writeTyped {} be oe se ty actual with | some m' => .ok (.bool false) m' os | none => .ub
      | _, _ => .ub
    | none => .ub
  | _ => .ub

/-- Extended `__c11_atomic_load` supporting 1/2/4/8-byte integers and 8-byte pointers. -/
def atomicLoadExt (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 _] =>
    match m.blocks b with
    | some blk =>
      if !(0 ≤ off.toInt && decide (sub.lo ≤ off.toInt.toNat ∧ off.toInt.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size)) then .ub
      else
        let rd (t : CTy) := m.readTyped {} b off sub t
        let val? := match sub.hi - off.toInt.toNat with
          | 1 => rd (.int .u8) | 2 => rd (.int .u16) | 4 => rd (.int .u32)
          | 8 => rd (.int .u64) <|> rd (.ptr .void)
          | _ => rd (.int .u64) <|> rd (.ptr .void) <|> rd (.int .u32)
        match val? with | some v => .ok v m os | none => .ub
    | none => .ub
  | _ => .ub

/-- `uint16_t __builtin_bswap16`, `uint32_t __builtin_bswap32`, `int __builtin_popcount`. -/
def bswap16 (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u16 x] =>
    let n := x.toNat; .ok (.int .u16 (BitVec.ofNat 16 (((n &&& 0xFF) <<< 8) ||| ((n >>> 8) &&& 0xFF)))) m os
  | _ => .ub

def bswap32 (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 x] =>
    let n := x.toNat
    let s := ((n &&& 0xFF) <<< 24) ||| (((n >>> 8) &&& 0xFF) <<< 16) ||| (((n >>> 16) &&& 0xFF) <<< 8) ||| ((n >>> 24) &&& 0xFF)
    .ok (.int .u32 (BitVec.ofNat 32 s)) m os
  | _ => .ub

def popcount32 (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 x] => okI32 ((List.range 32).filter (fun i => ((x.toNat >>> i) &&& 1) == 1)).length m os
  | _ => .ub

end Libc
