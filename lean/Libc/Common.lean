import Semantics.Ext

/-!
# Shared Byte, Format & Platform Helpers for C11/POSIX Specs (`Libc.Common`)

Support for the executable libc model `Libc.call` (outside the pure C11 kernel). Centralizes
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
/-- Exit status a POSIX shell reports for a process killed by `SIGABRT` (`128 + 6`). -/
def abortStatus : Int := 134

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

/-- `v` is `NULL` or a live, in-bounds pointer (C2y N3322 zero-length operations). -/
def liveOrNull (m : Mem) : Val → Bool
  | .null => true
  | .ptr b o s =>
    match m.blocks b with
    | some blk => decide (0 ≤ o.toInt ∧ s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size)
    | none => false
  | _ => false

/-- Linux `open(2)` requires a 3rd `mode_t` argument when `O_CREAT` or `O_TMPFILE` is set. -/
def openNeedsMode (flags : BitVec 32) : Bool :=
  (flags.toNat &&& linuxOCreat) != 0 || (flags.toNat &&& linuxOTmpfile) == linuxOTmpfile

/-- `rest` starts with the `mode_t` argument of `open`, passed as `int` or `unsigned`. -/
def hasModeArg : List Val → Bool
  | .int .i32 _ :: _ | .int .u32 _ :: _ => true
  | _ => false

def arithOvfRes (fn : String) (k : IntKind) (a b : BitVec k.bits) : Int :=
  let (av, bv) := (if k.signed then a.toInt else (a.toNat : Int), if k.signed then b.toInt else (b.toNat : Int))
  if fn == "__builtin_add_overflow" then av + bv else if fn == "__builtin_sub_overflow" then av - bv else av * bv

instance (c : Int32) (r : BitVec 32) : Decidable (sameSign c r) := by unfold sameSign; infer_instance

/-- Result of a three-way comparison whose sign is `c`: the oracle's value when it has that sign
(C fixes only the sign), otherwise `c` itself. -/
def cmpResult (o : Oracle) (c : Int32) : BitVec 32 :=
  if sameSign c (BitVec.ofInt 32 o.num) then BitVec.ofInt 32 o.num else BitVec.ofInt 32 c.toInt

/-- Bytes of the NUL-terminated string at a pointer, with or without the terminator. -/
def cstrBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (withNul : Bool) : Option (List UInt8) :=
  (m.strlenAt b off sub).bind fun len =>
    (m.readBytes b off sub (if withNul then len + 1 else len)).bind allConcreteBytes

/-- At most `fuel` bytes of the string at `o + i`, stopping after its terminating NUL. -/
def strnBytes (m : Mem) (b : BlockId) (o : Int64) (s : SubObj) : Nat → Nat → Option (List UInt8)
  | 0, _ => some []
  | fuel + 1, i =>
    match m.readBytes b (Int64.ofInt (o.toInt + i)) s 1 with
    | some [.byte 0] => some [0]
    | some [.byte c] => (strnBytes m b o s fuel (i + 1)).map (c :: ·)
    | _ => none

/-- `[off, off + n)` is writable through `v`. -/
def writableAt (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with
  | .ptr b off sub =>
    match m.blocks b with
    | some blk => blk.perm == .rw && Mem.inSubBounds blk sub off n
    | none => false
  | _ => false

end Libc
