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

def memBytesConcrete (m : Mem) : List MemByte → Option (List UInt8)
  | [] => some []
  | .byte b :: rest => return b :: (← memBytesConcrete m rest)
  | .ptrFrag bid off _ idx :: rest => do
    let blk ← m.blocks bid
    let addr : Nat := ((blk.baseAddr.toNat : Int) + off.toInt).toNat
    return UInt8.ofNat ((addr >>> (8 * idx.val)) &&& 0xFF) :: (← memBytesConcrete m rest)
  | _ => none

def cmpBytes : List UInt8 → List UInt8 → Int32
  | [], [] => 0
  | x :: xs, y :: ys =>
    if x == y then cmpBytes xs ys else if x < y then -1 else 1
  | [], _ :: _ => -1
  | _ :: _, [] => 1

def sameSign (c : Int32) (r : BitVec 32) : Prop := (c.toInt = 0 ↔ r.toInt = 0) ∧ (c.toInt < 0 ↔ r.toInt < 0)

def disjointRanges (b1 : BlockId) (o1 : Int64) (b2 : BlockId) (o2 : Int64) (n : Nat) : Bool :=
  b1 != b2 || o1.toInt + n ≤ o2.toInt || o2.toInt + n ≤ o1.toInt

/-- True iff `v` is `NULL` or a live, in-bounds pointer (used for C2y N3322 zero-length checks). -/
def isLiveOrNull (m : Mem) (v : Val) : Prop :=
  v = .null ∨
  ∃ b o s blk, v = .ptr b o s ∧ m.blocks b = some blk ∧
    0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size

/-- Linux `open(2)` requires a 3rd `mode_t` argument when `O_CREAT` (`0x40`) or `O_TMPFILE` (`0x410000`) is set. -/
def openNeedsMode (flags : BitVec 32) : Bool :=
  (flags.toNat &&& 0x40) != 0 || (flags.toNat &&& 0x410000) == 0x410000

def arithOvfRes (fn : String) (k : IntKind) (a b : BitVec k.bits) : Int :=
  let (av, bv) := (if k.signed then a.toInt else (a.toNat : Int), if k.signed then b.toInt else (b.toNat : Int))
  if fn == "__builtin_add_overflow" then av + bv else if fn == "__builtin_sub_overflow" then av - bv else av * bv

/-- Core POSIX/libc external transition relation covering allocators, byte/string ops,
formatting (`snprintf`/`strftime`), and FD lifecycle (`open`/`close`/`read`/`write`/`fcntl`/`signal`). -/
inductive ExtOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | malloc_null (n : Nat) (m : Mem) (os : OSState) : ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | malloc_ok (n : Nat) (hsz : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0) (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc n 16 .rw .libcHeap base (fun _ => .undef) hsz (by decide) hba = (bid, m')) :
      ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  | calloc_null (k n : Nat) (m : Mem) (os : OSState) : ExtOk pol "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | calloc_ok (k n : Nat) (hsz : k * n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0) (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc (k * n) 16 .rw .libcHeap base (fun _ => .byte 0) hsz (by decide) hba = (bid, m')) :
      ExtOk pol "calloc" [.int .u64 (BitVec.ofNat 64 k), .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, k * n, Nat.zero_le _⟩) m' os
  | free_null (m : Mem) (os : OSState) : ExtOk pol "free" [.null] m os .void m os
  | free_ok (b : BlockId) (sub : SubObj) (m m' : Mem) (os : OSState) (hfree : m.freeInDomain b .libcHeap = some m') :
      ExtOk pol "free" [.ptr b 0 sub] m os .void m' os
  | memcpy_zero_c2y (dst src : Val) (m : Mem) (os : OSState) (hc2y : pol.allowC2yZeroLen = true) (hdst : isLiveOrNull m dst) (hsrc : isLiveOrNull m src) :
      ExtOk pol "memcpy" [dst, src, .int .u64 0] m os dst m os
  | memcpy_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat) (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hdis : disjointRanges bd od bs os_ n = true) (hrd : m.readBytes bs os_ ss n = some bytes) (hwr : m.writeBytes bd od sd bytes = some m') :
      ExtOk pol "memcpy" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memmove_ok (bd bs : BlockId) (od os_ : Int64) (sd ss : SubObj) (n : Nat) (bytes : List MemByte) (m m' : Mem) (os : OSState)
      (hrd : m.readBytes bs os_ ss n = some bytes) (hwr : m.writeBytes bd od sd bytes = some m') :
      ExtOk pol "memmove" [.ptr bd od sd, .ptr bs os_ ss, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memset_ok (bd : BlockId) (od : Int64) (sd : SubObj) (c : BitVec 32) (n : Nat) (m m' : Mem) (os : OSState)
      (hwr : m.writeBytes bd od sd (List.replicate n (.byte (UInt8.ofNat (c.toNat % 256)))) = some m') :
      ExtOk pol "memset" [.ptr bd od sd, .int .i32 c, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bd od sd) m' os
  | memcmp_zero_c2y (p1 p2 : Val) (m : Mem) (os : OSState) (hc2y : pol.allowC2yZeroLen = true)
      (h1 : isLiveOrNull m p1) (h2 : isLiveOrNull m p2) : ExtOk pol "memcmp" [p1, p2, .int .u64 0] m os (.int .i32 0) m os
  | memcmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (n : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.readBytes b1 o1 s1 n = some r1 ∧ memBytesConcrete m r1 = some bs1) (h2 : m.readBytes b2 o2 s2 n = some r2 ∧ memBytesConcrete m r2 = some bs2) (hret : sameSign (cmpBytes bs1 bs2) ret) :
      ExtOk pol "memcmp" [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 (BitVec.ofNat 64 n)] m os (.int .i32 ret) m os
  | snprintf_ok (dst : Val) (maxSz flen outLen : Nat) (bf : BlockId) (of_ : Int64) (sf : SubObj) (rawFmt : List MemByte) (fmtBs outBs : List UInt8) (rest : List Val) (ret : Int32) (m m' : Mem) (os : OSState)
      (hfmt : m.strlenAt bf of_ sf = some flen ∧ m.readBytes bf of_ sf flen = some rawFmt ∧ allConcreteBytes rawFmt = some fmtBs ∧ hasPctN fmtBs = false)
      (hwr : (maxSz = 0 ∧ isLiveOrNull m dst ∧ m' = m) ∨ (0 < maxSz ∧ ∃ bd od sd, dst = .ptr bd od sd ∧ outLen < maxSz ∧ outBs.length = outLen + 1 ∧ outBs.getLast? = some 0 ∧ m.writeBytes bd od sd (outBs.map MemByte.byte) = some m')) :
      ExtOk pol "snprintf" (dst :: .int .u64 (BitVec.ofNat 64 maxSz) :: .ptr bf of_ sf :: rest) m os (.int .i32 (BitVec.ofInt 32 ret.toInt)) m' os
  | strlen_ok (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) (m : Mem) (os : OSState) (hlen : m.strlenAt b off sub = some len) :
      ExtOk pol "strlen" [.ptr b off sub] m os (.int .u64 (BitVec.ofNat 64 len)) m os
  | strcmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 (l1 + 1) = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 (l2 + 1) = some r2 ∧ allConcreteBytes r2 = some bs2) (hret : sameSign (cmpBytes bs1 bs2) ret) :
      ExtOk pol "strcmp" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (.int .i32 ret) m os
  | strchr_ok (b : BlockId) (off : Int64) (sub : SubObj) (c : BitVec 32) (len : Nat) (raw : List MemByte) (bs : List UInt8) (res : Val) (m : Mem) (os : OSState)
      (hs : m.strlenAt b off sub = some len ∧ m.readBytes b off sub (len + 1) = some raw ∧ allConcreteBytes raw = some bs)
      (hres : res = match bs.findIdx? (· == UInt8.ofNat (c.toNat % 256)) with | some idx => .ptr b (Int64.ofInt (off.toInt + idx)) sub | none => .null) :
      ExtOk pol "strchr" [.ptr b off sub, .int .i32 c] m os res m os
  | strcspn_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 l1 = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 l2 = some r2 ∧ allConcreteBytes r2 = some bs2) :
      ExtOk pol "strcspn" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (.int .u64 (BitVec.ofNat 64 ((bs1.findIdx? (fun c => bs2.contains c)).getD l1))) m os
  | strpbrk_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (l1 l2 : Nat) (r1 r2 : List MemByte) (bs1 bs2 : List UInt8) (m : Mem) (os : OSState)
      (h1 : m.strlenAt b1 o1 s1 = some l1 ∧ m.readBytes b1 o1 s1 l1 = some r1 ∧ allConcreteBytes r1 = some bs1)
      (h2 : m.strlenAt b2 o2 s2 = some l2 ∧ m.readBytes b2 o2 s2 l2 = some r2 ∧ allConcreteBytes r2 = some bs2) :
      ExtOk pol "strpbrk" [.ptr b1 o1 s1, .ptr b2 o2 s2] m os (match bs1.findIdx? (fun c => bs2.contains c) with | some idx => .ptr b1 (Int64.ofInt (o1.toInt + idx)) s1 | none => .null) m os
  | realloc_null_ok (n : Nat) (ret : Val) (m m' : Mem) (os os' : OSState) (hm : ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os ret m' os') :
      ExtOk pol "realloc" [.null, .int .u64 (BitVec.ofNat 64 n)] m os ret m' os'
  | realloc_oom (b : BlockId) (sub : SubObj) (n : BitVec 64) (hpos : n ≠ 0) (blk : Block) (m : Mem) (os : OSState) (hblk : m.blocks b = some blk ∧ blk.domain = .libcHeap) :
      ExtOk pol "realloc" [.ptr b 0 sub, .int .u64 n] m os .null m os
  | realloc_ok (b bid : BlockId) (sub : SubObj) (n : Nat) (hpos : 0 < n) (hsz : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0) (blk : Block) (m m1 m2 : Mem) (os : OSState)
      (hblk : m.blocks b = some blk ∧ blk.domain = .libcHeap) (hfr : m.freeInDomain b .libcHeap = some m1)
      (hal : m1.alloc n 16 .rw .libcHeap base (fun i => if i < blk.size then blk.bytes i else .undef) hsz (by decide) hba = (bid, m2)) :
      ExtOk pol "realloc" [.ptr b 0 sub, .int .u64 (BitVec.ofNat 64 n)] m os (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m2 os
  | strncmp_ok (b1 b2 : BlockId) (o1 o2 : Int64) (s1 s2 : SubObj) (n l1 l2 : Nat) (raw1 raw2 : List MemByte) (bs1 bs2 : List UInt8) (ret : BitVec 32) (m : Mem) (os : OSState)
      (h1 : m.readBytes b1 o1 s1 l1 = some raw1 ∧ allConcreteBytes raw1 = some bs1 ∧ (l1 = n ∨ (l1 < n ∧ bs1.getLast? = some 0)))
      (h2 : m.readBytes b2 o2 s2 l2 = some raw2 ∧ allConcreteBytes raw2 = some bs2 ∧ (l2 = n ∨ (l2 < n ∧ bs2.getLast? = some 0))) (hret : sameSign (cmpBytes bs1 bs2) ret) :
      ExtOk pol "strncmp" [.ptr b1 o1 s1, .ptr b2 o2 s2, .int .u64 (BitVec.ofNat 64 n)] m os (.int .i32 ret) m os
  | close_ok (fd : Int32) (m : Mem) (os : OSState) (hopen : fd ∈ os.openFds) :
      ExtOk pol "close" [.int .i32 (BitVec.ofInt 32 fd.toInt)] m os (.int .i32 0) m { os with openFds := os.openFds.erase fd }
  | close_err (fd : Int32) (m : Mem) (os : OSState) (hopen : fd ∈ os.openFds) :
      ExtOk pol "close" [.int .i32 (BitVec.ofInt 32 fd.toInt)] m os (.int .i32 (BitVec.ofInt 32 (-1))) m { os with openFds := os.openFds.erase fd }
  | open_ok (b : BlockId) (off : Int64) (sub : SubObj) (plen : Nat) (flags : BitVec 32) (rest : List Val) (fd : Int32) (m : Mem) (os : OSState)
      (hpath : m.strlenAt b off sub = some plen) (hfd : fd = -1 ∨ (0 ≤ fd.toInt ∧ fd ∉ os.openFds)) :
      ExtOk pol "open" (.ptr b off sub :: .int .i32 flags :: rest) m os (.int .i32 (BitVec.ofInt 32 fd.toInt)) m (if fd == -1 then os else { os with openFds := fd :: os.openFds })
  | read_ok (fd : Int32) (b : BlockId) (off : Int64) (sub : SubObj) (cnt k : Nat) (bs : List UInt8) (m m' : Mem) (os : OSState)
      (hopen : fd ∈ os.openFds) (hk : k ≤ min cnt (2 ^ 63 - 1)) (hlen : bs.length = k) (hwr : m.writeBytes b off sub (bs.map MemByte.byte) = some m') :
      ExtOk pol "read" [.int .i32 (BitVec.ofInt 32 fd.toInt), .ptr b off sub, .int .u64 (BitVec.ofNat 64 cnt)] m os (.int .i64 (BitVec.ofNat 64 k)) m' os
  | read_err (fd : Int32) (b : BlockId) (off : Int64) (sub : SubObj) (cnt : Nat) (m : Mem) (os : OSState) (hopen : fd ∈ os.openFds) :
      ExtOk pol "read" [.int .i32 (BitVec.ofInt 32 fd.toInt), .ptr b off sub, .int .u64 (BitVec.ofNat 64 cnt)] m os (.int .i64 (BitVec.ofInt 64 (-1))) m os
  | strftime_ok (bd bf bt : BlockId) (od of_ ot : Int64) (sd sf st : SubObj) (maxSz flen outLen : Nat) (rawFmt : List MemByte) (fmtBs outBs : List UInt8) (m m' : Mem) (os : OSState)
      (hfmtLen : m.strlenAt bf of_ sf = some flen) (hfmtRd : m.readBytes bf of_ sf flen = some rawFmt) (hfmtBs : allConcreteBytes rawFmt = some fmtBs)
      (hfmtValid : validStrftimeFmt fmtBs = true) (htm : ∃ tmBytes, m.readBytes bt ot st 56 = some tmBytes)
      (hout : outLen < maxSz ∧ outBs.length = outLen + 1 ∧ outBs.getLast? = some 0) (hwr : m.writeBytes bd od sd (outBs.map MemByte.byte) = some m') :
      ExtOk pol "strftime" [.ptr bd od sd, .int .u64 (BitVec.ofNat 64 maxSz), .ptr bf of_ sf, .ptr bt ot st]
        m os (.int .u64 (BitVec.ofNat 64 outLen)) m' os
  | fcntl_getfd_ok (fd : BitVec 32) (res : Int32) (m : Mem) (os : OSState)
      (hres : res = -1 ∨ 0 ≤ res.toInt) :
      ExtOk pol "fcntl" [.int .i32 fd, .int .i32 1] m os
        (.int .i32 (BitVec.ofInt 32 res.toInt)) m os
  | signal_ign_ok (signum : BitVec 32) (sig : CTy) (ret : Val) (m : Mem) (os : OSState)
      (hsig : sig.unqual = .fnPtr .void [.int .i32] false)
      (hret : ret = .null ∨ ∃ sym, ret = .fnPtr sym sig) :
      ExtOk pol "signal" [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] m os ret m os
  | atomic_init_ok (b : BlockId) (off : Int64) (sub : SubObj) (v : BitVec 32) (m m' : Mem) (os : OSState)
      (hwr : m.writeTyped [] b off sub (.int .u32) (.int .u32 v) = some m') :
      ExtOk pol "__c11_atomic_init" [.ptr b off sub, .int .u32 v] m os .void m' os
  | atomic_load_ok (b : BlockId) (off : Int64) (sub : SubObj) (v mo : BitVec 32) (m : Mem) (os : OSState)
      (hrd : m.readTyped [] b off sub (.int .u32) = some (.int .u32 v)) :
      ExtOk pol "__c11_atomic_load" [.ptr b off sub, .int .i32 mo] m os (.int .u32 v) m os
  | atomic_fetch_add_ok (b : BlockId) (off : Int64) (sub : SubObj) (old dv mo : BitVec 32) (m m' : Mem) (os : OSState)
      (hrd : m.readTyped [] b off sub (.int .u32) = some (.int .u32 old)) (hwr : m.writeTyped [] b off sub (.int .u32) (.int .u32 (old + dv)) = some m') :
      ExtOk pol "__c11_atomic_fetch_add" [.ptr b off sub, .int .u32 dv, .int .i32 mo] m os (.int .u32 old) m' os
  | atomic_fetch_sub_ok (b : BlockId) (off : Int64) (sub : SubObj) (old dv mo : BitVec 32) (m m' : Mem) (os : OSState)
      (hrd : m.readTyped [] b off sub (.int .u32) = some (.int .u32 old)) (hwr : m.writeTyped [] b off sub (.int .u32) (.int .u32 (old - dv)) = some m') :
      ExtOk pol "__c11_atomic_fetch_sub" [.ptr b off sub, .int .u32 dv, .int .i32 mo] m os (.int .u32 old) m' os
  | builtin_bitscan_ok (fn : String) (k : IntKind) (x : BitVec k.bits) (m : Mem) (os : OSState) (hnz : x.toNat ≠ 0)
      (hk : (fn ∈ ["__builtin_ctz", "__builtin_clz"] ∧ k = .u32) ∨ (fn ∈ ["__builtin_ctzl", "__builtin_ctzll", "__builtin_clzl", "__builtin_clzll"] ∧ k = .u64)) :
      ExtOk pol fn [.int k x] m os (.int .i32 (BitVec.ofNat 32 (if fn.startsWith "__builtin_ctz" then ((List.range k.bits).find? (fun i => ((x.toNat >>> i) &&& 1) == 1)).getD 0 else ((List.range k.bits).find? (fun i => ((x.toNat >>> (k.bits - 1 - i)) &&& 1) == 1)).getD 0))) m os
  | builtin_popcountl_ok (x : BitVec 64) (m : Mem) (os : OSState) :
      ExtOk pol "__builtin_popcountl" [.int .u64 x] m os (.int .i32 (BitVec.ofNat 32 (((List.range 64).filter (fun i => ((x.toNat >>> i) &&& 1) == 1)).length))) m os
  | builtin_bswap64_ok (x : BitVec 64) (m : Mem) (os : OSState) :
      ExtOk pol "__builtin_bswap64" [.int .u64 x] m os (.int .u64 (BitVec.ofNat 64 ((List.range 8).foldl (fun acc i => acc ||| (((x.toNat >>> (8 * i)) &&& 0xFF) <<< (8 * (7 - i)))) 0))) m os
  | builtin_arith_overflow_ok (fn : String) (k : IntKind) (a b : BitVec k.bits) (blk : BlockId) (off : Int64) (sub : SubObj) (m m' : Mem) (os : OSState)
      (hfn : fn ∈ ["__builtin_add_overflow", "__builtin_sub_overflow", "__builtin_mul_overflow"])
      (hwr : m.writeTyped [] blk off sub (.int k) (.int k (BitVec.ofInt k.bits (arithOvfRes fn k a b))) = some m') :
      ExtOk pol fn [.int k a, .int k b, .ptr blk off sub] m os (.bool (!k.inRange (arithOvfRes fn k a b))) m' os
  | builtin_expect_ok (e c : BitVec 64) (m : Mem) (os : OSState) : ExtOk pol "__builtin_expect" [.int .i64 e, .int .i64 c] m os (.int .i64 e) m os
  | builtin_prefetch_ok (args : List Val) (m : Mem) (os : OSState) : ExtOk pol "__builtin_prefetch" args m os .void m os
  | builtin_constant_p_ok (v : Val) (res : BitVec 32) (m : Mem) (os : OSState) (hr : res = 0 ∨ res = 1) :
      ExtOk pol "__builtin_constant_p" [v] m os (.int .i32 res) m os
  | builtin_memop_ok (fn target : String) (args : List Val) (ret : Val) (m m' : Mem) (os os' : OSState)
      (hfn : (fn = "__builtin_memcpy" ∧ target = "memcpy") ∨ (fn = "__builtin_memmove" ∧ target = "memmove") ∨ (fn = "__builtin_memset" ∧ target = "memset"))
      (h : ExtOk pol target args m os ret m' os') : ExtOk pol fn args m os ret m' os'

/-- Parameter-level UB precondition evaluated BEFORE output non-determinism
(prevents `read`/`strftime`/`snprintf` OOB writes and `open(O_CREAT)` missing-mode UB from hiding). -/
def ExtPre (pol : SemPolicy) (fn : String) (args : List Val) (m : Mem) (os : OSState) : Prop :=
  (∃ ret m' os', ExtOk pol fn args m os ret m' os') ∧
  match fn, args with
  | "read", [_, .ptr b off sub, .int .u64 cnt] =>
    ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sub off cnt.toNat = true
  | "strftime", [.ptr bd od sd, .int .u64 maxSz, _, _] =>
    0 < maxSz.toNat ∧ ∃ blk, m.blocks bd = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sd od maxSz.toNat = true
  | "snprintf", dst :: .int .u64 maxSz :: _ =>
    0 < maxSz.toNat → ∃ bd od sd blk, dst = .ptr bd od sd ∧ m.blocks bd = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sd od maxSz.toNat = true
  | "open", _ :: .int .i32 flags :: rest =>
    openNeedsMode flags = true →
      ∃ m0 rest', rest = .int .i32 m0 :: rest' ∨ rest = .int .u32 m0 :: rest'
  | _, _ => True

def ExtStep : ExtHandler := fun pol fn args m os out =>
  match out with
  | .ok ret m' os' => ExtPre pol fn args m os ∧ ExtOk pol fn args m os ret m' os'
  | .ub => ¬ ExtPre pol fn args m os

end OS
end Semantics
