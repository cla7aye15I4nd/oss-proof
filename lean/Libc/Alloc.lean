import Libc.Common

/-!
# C11 Heap Allocator Specifications (`Libc.Alloc`)

Adversarial specification of `malloc`, `calloc`, `realloc` (including C23 §7.24.3.5p3
rejection of `realloc(non-null, 0)`), and `free` (enforcing `AllocDomain.libcHeap`).
-/

namespace Libc

open Core Semantics

inductive AllocOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | malloc_null (n : Nat) (m : Mem) (os : OSState) :
      AllocOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | malloc_ok (n : Nat) (hsz : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0)
      (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc n 16 .rw .libcHeap base (fun _ => .undef) hsz (by decide) hba = (bid, m')) :
      AllocOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  | calloc_null (k n : Nat) (m : Mem) (os : OSState) :
      AllocOk pol "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | calloc_ok (k n : Nat) (hsz : k * n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0)
      (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc (k * n) 16 .rw .libcHeap base (fun _ => .byte 0) hsz (by decide) hba = (bid, m')) :
      AllocOk pol "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, k * n, Nat.zero_le _⟩) m' os
  | free_null (m : Mem) (os : OSState) :
      AllocOk pol "free" [.null] m os .void m os
  | free_ok (b : BlockId) (sub : SubObj) (m m' : Mem) (os : OSState)
      (hfree : m.freeInDomain b .libcHeap = some m') :
      AllocOk pol "free" [.ptr b 0 sub] m os .void m' os
  | realloc_null_ok (n : Nat) (ret : Val) (m m' : Mem) (os os' : OSState)
      (hm : AllocOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os ret m' os') :
      AllocOk pol "realloc" [.null, .int .u64 (BitVec.ofNat 64 n)] m os ret m' os'
  | realloc_oom (b : BlockId) (sub : SubObj) (n : BitVec 64) (hpos : n ≠ 0) (blk : Block) (m : Mem) (os : OSState)
      (hblk : m.blocks b = some blk ∧ blk.domain = .libcHeap) :
      AllocOk pol "realloc" [.ptr b 0 sub, .int .u64 n] m os .null m os
  | realloc_ok (b bid : BlockId) (sub : SubObj) (n : Nat) (hpos : 0 < n) (hsz : n < ptrDiffLimit)
      (base : UInt64) (hba : base.toNat % 16 = 0) (blk : Block) (m m1 m2 : Mem) (os : OSState)
      (hblk : m.blocks b = some blk ∧ blk.domain = .libcHeap)
      (hfr : m.freeInDomain b .libcHeap = some m1)
      (hal : m1.alloc n 16 .rw .libcHeap base (fun i => if i < blk.size then blk.bytes i else .undef) hsz (by decide) hba = (bid, m2)) :
      AllocOk pol "realloc" [.ptr b 0 sub, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m2 os

end Libc
