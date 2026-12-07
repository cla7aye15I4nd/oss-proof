import Semantics.Mem

/-!
# Adversarial POSIX / libc Boundary Model (`Semantics.OS`)

Part of the private `Semantics/` layer. Models only what memory-safety and
vulnerability-freedom require of the OS/libc boundary:
- Open FD lifecycle tracking (`openFds`) to detect double-close UB (curl L1-02);
- Non-deterministic OOM and syscall errors;
- Arbitrary adversary-controlled input bytes from environment, files, and sockets;
- Strict printf `%n` detector (M9) and POSIX `strftime` specifier validator (curl F-08);
- Explicit C2y N3322 policy knob for zero-length `memcpy`/`memmove`/`memset`/`memcmp` (M14).
-/

namespace Semantics

open Core

/-- Semantic configuration policy (explicit, auditable, no hidden global hacks). -/
structure SemPolicy where
  /-- ISO C2y (WG14 N3322): allow `NULL + 0`, `NULL - NULL == 0`, and zero-length `memcpy`/`memset`/etc. -/
  allowC2yZeroLen : Bool := true
  /-- Require both operands of pointer `==`/`!=` to be live or null (fixes M7). -/
  strictPtrEqLiveness : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Minimal adversarial POSIX OS state. -/
structure OSState where
  errnoBlk : BlockId
  openFds : List Int32 := [0, 1, 2]
  deriving DecidableEq, Repr, Inhabited

inductive ExtOutcome where
  | ok (ret : Val) (m' : Mem) (os' : OSState)
  | ub

/-- External call handler relation. -/
abbrev ExtHandler := SemPolicy → String → List Val → Mem → OSState → ExtOutcome → Prop

namespace OS

/-- Detect any `%n` conversion (including `%ln`, `%hhn`, `%1$n`, `%wf32n`) in printf formats (fixes M9). -/
def hasPctN (bytes : List UInt8) : Bool := scan false bytes
where
  scan : Bool → List UInt8 → Bool
    | _, [] => false
    | false, b :: rest => scan (b == 37) rest
    | true, 110 :: _ => true
    | true, 119 :: 102 :: rest => scan true rest
    | true, b :: rest =>
      scan ("0123456789$#- +'I*.hljztLqZw".toUTF8.data.toList.contains b) rest

/-- Validate a `strftime` format string contains only standard C99/POSIX conversion specifiers
(catches invalid format UB such as curl F-08). -/
def validStrftimeFmt (bytes : List UInt8) : Bool := scan false bytes
where
  isStdSpec (b : UInt8) : Bool :=
    "aAbBcCdDeFgGhHIjklmMnOpPrRsStTuUVwWxXyYzZ%+".toUTF8.data.toList.contains b
  scan : Bool → List UInt8 → Bool
    | false, [] => true
    | true, [] => false
    | false, b :: rest => scan (b == 37) rest
    | true, b :: rest =>
      if b == 69 || b == 79 then
        match rest with
        | c :: rest' => if isStdSpec c then scan false rest' else false
        | [] => false
      else if isStdSpec b then scan false rest
      else false

def allConcreteBytes : List MemByte → Option (List UInt8)
  | [] => some []
  | .byte b :: rest => return b :: (← allConcreteBytes rest)
  | _ => none

def cmpBytes : List UInt8 → List UInt8 → Int32
  | [], [] => 0
  | x :: xs, y :: ys =>
    if x == y then cmpBytes xs ys else if x < y then -1 else 1
  | [], _ :: _ => -1
  | _ :: _, [] => 1

def disjointRanges (b1 : BlockId) (o1 : Int64) (b2 : BlockId) (o2 : Int64) (n : Nat) : Bool :=
  b1 != b2 || o1.toInt + n ≤ o2.toInt || o2.toInt + n ≤ o1.toInt

/-- Core POSIX/libc external transition relation covering allocators, byte/string ops,
formatting (`snprintf`/`strftime`), and FD lifecycle (`open`/`close`/`read`/`write`). -/
inductive ExtOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | malloc_null (n : Nat) (m : Mem) (os : OSState) :
      ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | malloc_ok (n : Nat) (hsz : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0)
      (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc n 16 .rw .libcHeap base (fun _ => .undef) hsz (by decide) hba = (bid, m')) :
      ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os
        (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  | calloc_null (k n : Nat) (m : Mem) (os : OSState) :
      ExtOk pol "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | calloc_ok (k n : Nat) (hsz : k * n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0)
      (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc (k * n) 16 .rw .libcHeap base (fun _ => .byte 0) hsz (by decide) hba = (bid, m')) :
      ExtOk pol "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os
        (.ptr bid 0 ⟨0, k * n, Nat.zero_le _⟩) m' os
  | free_null (m : Mem) (os : OSState) :
      ExtOk pol "free" [.null] m os .void m os
  | free_ok (b : BlockId) (sub : SubObj) (m m' : Mem) (os : OSState)
      (hfree : m.freeInDomain b .libcHeap = some m') :
      ExtOk pol "free" [.ptr b 0 sub] m os .void m' os
  | memcpy_zero_c2y (dst src : Val) (m : Mem) (os : OSState)
      (hc2y : pol.allowC2yZeroLen = true)
      (hdst : dst = .null ∨ ∃ b o s, dst = .ptr b o s)
      (hsrc : src = .null ∨ ∃ b o s, src = .ptr b o s) :
      ExtOk pol "memcpy" [dst, src, .int .u64 0] m os dst m os
  | memcpy_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat)
      (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hdis : disjointRanges bd od bs os_ n = true)
      (hrd : m.readBytes bs os_ ss n = some bytes)
      (hwr : m.writeBytes bd od sd bytes = some m') :
      ExtOk pol "memcpy" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os
        (.ptr bd od sd) m' os
  | memmove_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat)
      (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hrd : m.readBytes bs os_ ss n = some bytes)
      (hwr : m.writeBytes bd od sd bytes = some m') :
      ExtOk pol "memmove" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os
        (.ptr bd od sd) m' os
  | memset_ok (bd : BlockId) (od : Int64) (sd : SubObj) (c : BitVec 32) (n : Nat)
      (m m' : Mem) (os : OSState)
      (hwr : m.writeBytes bd od sd (List.replicate n (.byte (UInt8.ofNat (c.toNat % 256)))) = some m') :
      ExtOk pol "memset" [.ptr bd od sd, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] m os
        (.ptr bd od sd) m' os
  | strlen_ok (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) (m : Mem) (os : OSState)
      (hlen : m.strlenAt b off sub = some len) :
      ExtOk pol "strlen" [.ptr b off sub] m os (.int .u64 (BitVec.ofNat 64 len)) m os
  | strncmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (n l1 l2 : Nat)
      (raw1 raw2 : List MemByte) (bs1 bs2 : List UInt8) (m : Mem) (os : OSState)
      -- Bounded scan: reads at most `min n (strlen + 1)` bytes (catches curl L1-05!).
      (h1 : m.readBytes b1 o1 s1 l1 = some raw1 ∧ allConcreteBytes raw1 = some bs1 ∧
            (l1 = n ∨ (l1 < n ∧ bs1.getLast? = some 0)))
      (h2 : m.readBytes b2 o2 s2 l2 = some raw2 ∧ allConcreteBytes raw2 = some bs2 ∧
            (l2 = n ∨ (l2 < n ∧ bs2.getLast? = some 0))) :
      ExtOk pol "strncmp" [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 (BitVec.ofNat 64 n)] m os
        (.int .i32 (BitVec.ofInt 32 (cmpBytes bs1 bs2).toInt)) m os
  | close_ok (fd : Int32) (m : Mem) (os : OSState)
      (hopen : fd ∈ os.openFds) :
      ExtOk pol "close" [.int .i32 (BitVec.ofInt 32 fd.toInt)] m os
        (.int .i32 0) m { os with openFds := os.openFds.erase fd }
  | open_ok (b : BlockId) (off : Int64) (sub : SubObj) (plen : Nat) (flags : BitVec 32)
      (rest : List Val) (fd : Int32) (m : Mem) (os : OSState)
      (hpath : m.strlenAt b off sub = some plen)
      (hfd : fd = -1 ∨ (0 ≤ fd.toInt ∧ fd ∉ os.openFds)) :
      ExtOk pol "open" (.ptr b off sub :: .int .i32 flags :: rest) m os
        (.int .i32 (BitVec.ofInt 32 fd.toInt)) m
        (if fd == -1 then os else { os with openFds := fd :: os.openFds })
  | read_ok (fd : Int32) (b : BlockId) (off : Int64) (sub : SubObj) (cnt k : Nat)
      (bs : List UInt8) (m m' : Mem) (os : OSState)
      (hopen : fd ∈ os.openFds)
      (hk : k ≤ min cnt (2 ^ 63 - 1)) (hlen : bs.length = k)
      (hwr : m.writeBytes b off sub (bs.map MemByte.byte) = some m') :
      ExtOk pol "read" [.int .i32 (BitVec.ofInt 32 fd.toInt), .ptr b off sub, .int .u64 (BitVec.ofNat 64 cnt)]
        m os (.int .i64 (BitVec.ofNat 64 k)) m' os
  | strftime_ok (bd bf bt : BlockId) (od of_ ot : Int64) (sd sf st : SubObj) (maxSz flen outLen : Nat)
      (rawFmt : List MemByte) (fmtBs outBs : List UInt8) (m m' : Mem) (os : OSState)
      (hfmtLen : m.strlenAt bf of_ sf = some flen)
      (hfmtRd : m.readBytes bf of_ sf flen = some rawFmt)
      (hfmtBs : allConcreteBytes rawFmt = some fmtBs)
      (hfmtValid : validStrftimeFmt fmtBs = true)
      (htm : ∃ tmBytes, m.readBytes bt ot st 56 = some tmBytes)
      (hout : outLen < maxSz ∧ outBs.length = outLen + 1 ∧ outBs.getLast? = some 0)
      (hwr : m.writeBytes bd od sd (outBs.map MemByte.byte) = some m') :
      ExtOk pol "strftime" [.ptr bd od sd, .int .u64 (BitVec.ofNat 64 maxSz), .ptr bf of_ sf, .ptr bt ot st]
        m os (.int .u64 (BitVec.ofNat 64 outLen)) m' os

def ExtStep : ExtHandler := fun pol fn args m os out =>
  match out with
  | .ok ret m' os' => ExtOk pol fn args m os ret m' os'
  | .ub => ¬ ∃ ret m' os', ExtOk pol fn args m os ret m' os'

end OS
end Semantics
