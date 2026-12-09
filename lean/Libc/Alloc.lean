import Libc.Common

/-!
# C11 Heap Allocator Model (`Libc.Alloc`)

Executable model of `malloc`, `calloc`, `realloc` (C23 §7.24.3.7: `realloc(non-null, 0)` is
undefined) and `free` (enforcing `AllocDomain.libcHeap`). Allocation may fail under the oracle.
-/

namespace Libc

open Core Semantics

/-- The oracle's base address for a new heap block, guaranteed non-null, 16-aligned, and disjoint. -/
def heapBase (m : Mem) (o : Oracle) (n : Nat) :
    { ba : Nat // 0 < ba ∧ ba % 16 = 0 ∧ m.disjointAddr ba n = true } :=
  m.pickBase (o.base 0) n 16 (by decide)

/-- A fresh heap block of `n` bytes filled with `fill`, or `NULL` when the oracle fails the allocation or `n` is too large. -/
def allocHeap (o : Oracle) (n : Nat) (fill : MemByte) (m : Mem) (os : OSState) : ExtOutcome :=
  if hsz : o.fail = false ∧ n < ptrDiffLimit then
    let ⟨ba, hpos, hba, hdisj⟩ := heapBase m o n
    match m.allocArr n 16 .rw .libcHeap ba (Array.replicate n fill) Array.size_replicate hsz.2 (by decide) hpos hba hdisj with
    | (bid, m') => .ok (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  else .ok .null m os

def malloc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 n] => allocHeap o n.toNat .undef m os
  | _ => .ub

def calloc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 k, .int .u64 n] => allocHeap o (k.toNat * n.toNat) (.byte 0) m os
  | _ => .ub

def free (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null] => .ok .void m os
  | [.ptr b off _] =>
    if off = 0 then
      match m.freeInDomain b .libcHeap with
      | some m' => .ok .void m' os
      | none => .ub
    else .ub
  | _ => .ub

def realloc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null, .int .u64 n] => allocHeap o n.toNat .undef m os
  | [.ptr b off _, .int .u64 n] =>
    match m.blocks b with
    | some blk =>
      if off = 0 ∧ n ≠ 0 ∧ blk.domain = .libcHeap then
        if hsz : o.fail = false ∧ n.toNat < ptrDiffLimit then
          match m.freeInDomain b .libcHeap with
          | some m1 =>
            let ⟨ba, hpos, hba, hdisj⟩ := heapBase m1 o n.toNat
            match m1.alloc n.toNat 16 .rw .libcHeap ba
              (fun i => if i < blk.size then blk.bytes i else .undef) hsz.2 (by decide) hpos hba hdisj with
            | (bid, m2) => .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩) m2 os
          | none => .ub
        else .ok .null m os
      else .ub
    | none => .ub
  | _ => .ub

end Libc
