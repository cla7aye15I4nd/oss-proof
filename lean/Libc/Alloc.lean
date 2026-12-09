import Libc.Common

/-!
# C11 Heap Allocator Model (`Libc.Alloc`)

Executable model of `malloc`, `calloc`, `realloc` (C23 §7.24.3.7: `realloc(non-null, 0)` is
undefined) and `free` (enforcing `AllocDomain.libcHeap`). Allocation may fail under the oracle.
-/

namespace Libc

open Core Semantics

/-- The oracle's base address for a new heap block; a proposal that is not 16-aligned falls back to 0. -/
def heapBase (o : Oracle) : { ba : UInt64 // ba.toNat % 16 = 0 } :=
  if h : (o.base 0).toNat % 16 = 0 then ⟨o.base 0, h⟩ else ⟨0, by decide⟩

/-- A fresh heap block of `n` bytes, or `NULL` when the oracle fails the allocation or `n` is too large. -/
def allocHeap (o : Oracle) (n : Nat) (init : Nat → MemByte) (m : Mem) (os : OSState) : ExtOutcome :=
  if hsz : o.fail = false ∧ n < ptrDiffLimit then
    match m.alloc n 16 .rw .libcHeap (heapBase o).1 init hsz.2 (by decide) (heapBase o).2 with
    | (bid, m') => .ok (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  else .ok .null m os

def malloc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 n] => allocHeap o n.toNat (fun _ => .undef) m os
  | _ => .ub

def calloc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 k, .int .u64 n] => allocHeap o (k.toNat * n.toNat) (fun _ => .byte 0) m os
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
  | [.null, .int .u64 n] => allocHeap o n.toNat (fun _ => .undef) m os
  | [.ptr b off _, .int .u64 n] =>
    match m.blocks b with
    | some blk =>
      if off = 0 ∧ n ≠ 0 ∧ blk.domain = .libcHeap then
        if hsz : o.fail = false ∧ n.toNat < ptrDiffLimit then
          match m.freeInDomain b .libcHeap with
          | some m1 =>
            match m1.alloc n.toNat 16 .rw .libcHeap (heapBase o).1
              (fun i => if i < blk.size then blk.bytes i else .undef) hsz.2 (by decide) (heapBase o).2 with
            | (bid, m2) => .ok (.ptr bid 0 ⟨0, n.toNat, Nat.zero_le _⟩) m2 os
          | none => .ub
        else .ok .null m os
      else .ub
    | none => .ub
  | _ => .ub

end Libc
