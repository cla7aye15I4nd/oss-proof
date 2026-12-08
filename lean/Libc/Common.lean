import Semantics.Ext

/-!
# Shared Byte, Format & Platform Helpers for C11/POSIX Specs (`Libc.Common`)

Non-TCB library specification support (outside pure C11 kernel). Centralizes
pure byte/format validators and explicitly documented x86-64 Linux POSIX constants.
-/

namespace Libc

open Core Semantics

/-- Linux x86-64 `O_CREAT` flag bit (`0x40`). -/
def linuxOCreat : Nat := 0x40
/-- Linux x86-64 `O_TMPFILE` flag mask (`0x410000`). -/
def linuxOTmpfile : Nat := 0x410000
/-- POSIX `F_GETFD` command value (`1`). -/
def posixFGetfd : BitVec 32 := 1
/-- LP64 glibc `sizeof(struct tm)` (`56`). -/
def lp64SizeofTm : Nat := 56

/-- Detect any `%n` conversion (including `%ln`, `%hhn`, `%1$n`, `%wf32n`) in printf formats. -/
def hasPctN (bytes : List UInt8) : Bool := scan false bytes
where
  scan : Bool → List UInt8 → Bool
    | _, [] => false
    | false, b :: rest => scan (b == 37) rest
    | true, 110 :: _ => true
    | true, 119 :: 102 :: rest => scan true rest
    | true, b :: rest =>
      scan ("0123456789$#- +'I*.hljztLqZw".toUTF8.data.toList.contains b) rest

/-- Validate a `strftime` format string contains only standard C99/POSIX conversion specifiers. -/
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

def sameSign (c : Int32) (r : BitVec 32) : Prop :=
  (c.toInt = 0 ↔ r.toInt = 0) ∧ (c.toInt < 0 ↔ r.toInt < 0)

def disjointRanges (b1 : BlockId) (o1 : Int64) (b2 : BlockId) (o2 : Int64) (n : Nat) : Bool :=
  b1 != b2 || o1.toInt + n ≤ o2.toInt || o2.toInt + n ≤ o1.toInt

/-- True iff `v` is `NULL` or a live, in-bounds pointer (used for C2y N3322 zero-length checks). -/
def isLiveOrNull (m : Mem) (v : Val) : Prop :=
  v = .null ∨
  ∃ b o s blk, v = .ptr b o s ∧ m.blocks b = some blk ∧
    0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size

/-- Linux `open(2)` requires a 3rd `mode_t` argument when `O_CREAT` or `O_TMPFILE` is set. -/
def openNeedsMode (flags : BitVec 32) : Bool :=
  (flags.toNat &&& linuxOCreat) != 0 || (flags.toNat &&& linuxOTmpfile) == linuxOTmpfile

def arithOvfRes (fn : String) (k : IntKind) (a b : BitVec k.bits) : Int :=
  let (av, bv) := (if k.signed then a.toInt else (a.toNat : Int), if k.signed then b.toInt else (b.toNat : Int))
  if fn == "__builtin_add_overflow" then av + bv else if fn == "__builtin_sub_overflow" then av - bv else av * bv

end Libc
