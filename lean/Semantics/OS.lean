import Semantics.Mem

/-!
# Adversarial POSIX / libc Boundary Model (`Semantics.OS`)

Part of the private `Semantics/` layer. Models only what memory-safety and
vulnerability-freedom require of the OS/libc boundary:
- Open FD lifecycle tracking (`openFds`) to detect double-close UB (e.g., curl L1-02);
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
      if b == 69 || b == 79 then -- 'E' or 'O' POSIX modifiers
        match rest with
        | c :: rest' => if isStdSpec c then scan false rest' else false
        | [] => false
      else if isStdSpec b then scan false rest
      else false

/-- Baseline POSIX/libc external transition relation (expanded in Phase 1 to full curl Profile 0 symbol table). -/
inductive ExtOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | malloc_null (n : Nat) (m : Mem) (os : OSState) :
      ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os .null m os
  | malloc_ok (n : Nat) (hsz : n < ptrDiffLimit) (base : UInt64) (hba : base.toNat % 16 = 0)
      (m m' : Mem) (bid : BlockId) (os : OSState)
      (halloc : m.alloc n 16 .rw .libcHeap base (fun _ => .undef) hsz (by decide) hba = (bid, m')) :
      ExtOk pol "malloc" [.int .u64 (BitVec.ofNat 64 n)] m os
        (.ptr bid 0 ⟨0, n, Nat.zero_le _⟩) m' os
  | free_null (m : Mem) (os : OSState) :
      ExtOk pol "free" [.null] m os .void m os
  | free_ok (b : BlockId) (sub : SubObj) (m m' : Mem) (os : OSState)
      (hfree : m.freeInDomain b .libcHeap = some m') :
      ExtOk pol "free" [.ptr b 0 sub] m os .void m' os
  | close_ok (fd : Int32) (m : Mem) (os : OSState)
      (hopen : fd ∈ os.openFds) :
      ExtOk pol "close" [.int .i32 (BitVec.ofInt 32 fd.toInt)] m os
        (.int .i32 0) m { os with openFds := os.openFds.erase fd }
  | strlen_ok (b : BlockId) (off : Int64) (sub : SubObj) (len : Nat) (m : Mem) (os : OSState)
      (hlen : m.strlenAt b off sub = some len) :
      ExtOk pol "strlen" [.ptr b off sub] m os (.int .u64 (BitVec.ofNat 64 len)) m os
  | memcpy_zero_c2y (dst src : Val) (m : Mem) (os : OSState)
      (hc2y : pol.allowC2yZeroLen = true)
      (hdst : dst = .null ∨ ∃ b o s, dst = .ptr b o s)
      (hsrc : src = .null ∨ ∃ b o s, src = .ptr b o s) :
      ExtOk pol "memcpy" [dst, src, .int .u64 0] m os dst m os

def ExtStep : ExtHandler := fun pol fn args m os out =>
  match out with
  | .ok ret m' os' => ExtOk pol fn args m os ret m' os'
  | .ub => ¬ ∃ ret m' os', ExtOk pol fn args m os ret m' os'

end OS
end Semantics
