import Semantics.Ext

/-!
# Shared Byte, Format & Platform Helpers for C11/POSIX Specs (`Libc.Common`)

Support for the executable libc model `Libc.call` (outside the pure C11 kernel). Centralizes
byte/pointer codecs, memory-bounds predicates, and x86-64 Linux POSIX constants.
-/

namespace Libc

open Core Semantics

/-- Linux x86-64 `O_CREAT` (`0x40`), `O_TMPFILE` (`0x410000`), `F_GETFD` (`1`), `SIGABRT` exit (`134`). -/
def linuxOCreat : Nat := 0x40
def linuxOTmpfile : Nat := 0x410000
def posixFGetfd : BitVec 32 := 1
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
        match rest with | c :: rest' => isStdSpec c && scan false rest' | [] => false
      else isStdSpec b && scan false rest

def allConcreteBytes (xs : List MemByte) : Option (List UInt8) :=
  let rec go (acc : List UInt8) : List MemByte → Option (List UInt8)
    | [] => some acc.reverse
    | .byte b :: rest => go (b :: acc) rest
    | _ => none
  go [] xs

def memBytesConcrete (m : Mem) (xs : List MemByte) : Option (List UInt8) :=
  let rec go (acc : List UInt8) : List MemByte → Option (List UInt8)
    | [] => some acc.reverse
    | .byte b :: rest => go (b :: acc) rest
    | .ptrFrag bid off _ idx :: rest =>
      match m.blocks bid with
      | some blk =>
        let addr : Nat := ((blk.baseAddr : Int) + off.toInt).toNat
        go (UInt8.ofNat ((addr >>> (8 * idx.val)) &&& 0xFF) :: acc) rest
      | none => none
    | _ => none
  go [] xs

def cmpBytes : List UInt8 → List UInt8 → Int32
  | [], [] => 0
  | x :: xs, y :: ys => if x == y then cmpBytes xs ys else if x < y then -1 else 1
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

/-- Three-way comparison result matching the sign of `c`, taking `o.num` when sign-compatible. -/
def cmpResult (o : Oracle) (c : Int32) : BitVec 32 :=
  if sameSign c (BitVec.ofInt 32 o.num) then BitVec.ofInt 32 o.num else BitVec.ofInt 32 c.toInt

/-- Bytes of the NUL-terminated string at a pointer, with or without the terminator. -/
def cstrBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (withNul : Bool) : Option (List UInt8) :=
  (m.strlenAt b off sub).bind fun len =>
    (m.readBytes b off sub (if withNul then len + 1 else len)).bind allConcreteBytes

/-- At most `fuel` bytes of the string at `o + i`, stopping after its terminating NUL. -/
def strnBytes (m : Mem) (b : BlockId) (o : Int64) (s : SubObj) (fuel i : Nat) : Option (List UInt8) :=
  let rec go (acc : List UInt8) : Nat → Nat → Option (List UInt8)
    | 0, _ => some acc.reverse
    | rem + 1, k =>
      match m.readBytes b (Int64.ofInt (o.toInt + k)) s 1 with
      | some [.byte 0] => some ((0 :: acc).reverse)
      | some [.byte c] => go (c :: acc) rem (k + 1)
      | _ => none
  go [] fuel i

/-- `[off, off + n)` is writable through `v`. -/
def writableAt (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with
  | .ptr b off sub => match m.blocks b with | some blk => blk.perm == .rw && Mem.inSubBounds blk sub off n | none => false
  | _ => false

/-- `[off, off + n)` is readable (in-bounds in a live block) through `v`. -/
def readableAt (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with
  | .ptr b off sub => match m.blocks b with | some blk => Mem.inSubBounds blk sub off n | none => false
  | _ => false

/-- Standard Linux x86-64 `errno` values. -/
def errnoEPERM : Int := 1
def errnoENOENT : Int := 2
def errnoEINTR : Int := 4
def errnoEIO : Int := 5
def errnoENXIO : Int := 6
def errnoEBADF : Int := 9
def errnoEAGAIN : Int := 11
def errnoENOMEM : Int := 12
def errnoEACCES : Int := 13
def errnoEFAULT : Int := 14
def errnoEEXIST : Int := 17
def errnoEINVAL : Int := 22
def errnoEMFILE : Int := 24
def errnoENOTTY : Int := 25
def errnoESPIPE : Int := 29
def errnoERANGE : Int := 34
def errnoENAMETOOLONG : Int := 36
def errnoENOSYS : Int := 38
def errnoENOTCONN : Int := 107
def errnoECONNREFUSED : Int := 111

/-- Little-endian byte encoding/decoding helpers. -/
def leBytesNat (nBytes : Nat) (v : Nat) : List MemByte :=
  (List.range nBytes).map fun i => .byte (UInt8.ofNat ((v >>> (8 * i)) &&& 0xFF))

def leU16 (v : Nat) : List MemByte := leBytesNat 2 v
def leU32 (v : Nat) : List MemByte := leBytesNat 4 v
def leU64 (v : Nat) : List MemByte := leBytesNat 8 v
def leI16 (v : Int) : List MemByte := leU16 (BitVec.ofInt 16 v).toNat
def leI32 (v : Int) : List MemByte := leBytesNat 4 (BitVec.ofInt 32 v).toNat
def leI64 (v : Int) : List MemByte := leBytesNat 8 (BitVec.ofInt 64 v).toNat

def decodeLeNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat ||| (decodeLeNat rest <<< 8)

def readLeNat (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (n : Nat) : Option Nat :=
  (m.readBytes b off sub n).bind fun mbs => (allConcreteBytes mbs).map decodeLeNat

def readLeU16 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat := readLeNat m b off sub 2
def readLeI32 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Int :=
  (readLeNat m b off sub 4).map fun u => (BitVec.ofNat 32 u).toInt
def readLeU32 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat := readLeNat m b off sub 4
def readLeI64 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Int :=
  (readLeNat m b off sub 8).map fun u => (BitVec.ofNat 64 u).toInt
def readLeU64 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat := readLeNat m b off sub 8

def readPtrAt (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Val :=
  (m.readBytes b off sub 8).bind Mem.decodePtr

def encodeValPtr : Val → List MemByte
  | .ptr b o s => Mem.encodePtr b o s
  | .fnPtr sym sig => Mem.encodeFnPtr sym sig
  | _ => Mem.encodeNull

def writePtrAt (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (v : Val) : Option Mem :=
  match v with
  | .null => m.writeBytes b off sub Mem.encodeNull
  | .ptr pb po ps => m.writeBytes b off sub (Mem.encodePtr pb po ps)
  | .fnPtr sym sig => m.writeBytes b off sub (Mem.encodeFnPtr sym sig)
  | _ => none

/-- Update thread-local `errno` (`os.errnoBlk`) when live and writable. -/
def setErrno (m : Mem) (os : OSState) (err : Int) : Mem :=
  match m.blocks os.errnoBlk with
  | some blk => (m.writeBytes os.errnoBlk 0 (Mem.fullSubObj blk) (leI32 err)).getD m
  | none => m

/-- Extract kernel errno from oracle (`o.nums[0]?`, fallback `defErr`). -/
def oracleErrno (o : Oracle) (defErr : Int := errnoEIO) : Int :=
  match o.nums with | e :: _ => if e > 0 then e else defErr | [] => defErr

/-- Shared POSIX return / fd / offset helpers. -/
def isOpenFd (os : OSState) (fd : BitVec 32) : Bool := os.openFds.contains (Int32.ofInt fd.toInt)
def offAdd (off : Int64) (d : Int) : Int64 := Int64.ofInt (off.toInt + d)
def okI32 (v : Int) (m : Mem) (os : OSState) : ExtOutcome := .ok (.int .i32 (BitVec.ofInt 32 v)) m os
def okU32 (v : Nat) (m : Mem) (os : OSState) : ExtOutcome := .ok (.int .u32 (BitVec.ofNat 32 v)) m os
def okI64 (v : Int) (m : Mem) (os : OSState) : ExtOutcome := .ok (.int .i64 (BitVec.ofInt 64 v)) m os
def errI32 (err : Int) (m : Mem) (os : OSState) : ExtOutcome := .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os err) os
def errI64 (err : Int) (m : Mem) (os : OSState) : ExtOutcome := .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os err) os

/-- Record disposition `h` of signal `s` in the handler table `Semantics.step` delivers from: a function
is installed; `SIG_DFL` (null) and the `__posix__` pseudo-functions (`SIG_IGN`) clear the entry. -/
def setSigHandler (os : OSState) (s : Int) (h : Val) : OSState :=
  let tbl := os.sigHandlers.filter (·.1 != s)
  match h with
  | .fnPtr sym _ => { os with sigHandlers := if sym.tu? == some "__posix__" then tbl else (s, h) :: tbl }
  | _ => { os with sigHandlers := tbl }

/-- Domain-neutral `OSState.extVals` and `OSState.extBytes` lookup / upsert / delete. -/
def getExtVals (os : OSState) (key : String) : List Val :=
  (os.extVals.find? (·.1 == key)).map (·.2) |>.getD []
def setExtVals (os : OSState) (key : String) (vs : List Val) : OSState :=
  { os with extVals := (key, vs) :: os.extVals.filter (·.1 != key) }
def dropExtVals (os : OSState) (key : String) : OSState :=
  { os with extVals := os.extVals.filter (·.1 != key) }
def getExtBytes (os : OSState) (key : String) : Option (List UInt8) :=
  (os.extBytes.find? (·.1 == key)).map (·.2)
def setExtBytes (os : OSState) (key : String) (bs : List UInt8) : OSState :=
  { os with extBytes := (key, bs) :: os.extBytes.filter (·.1 != key) }
def dropExtBytes (os : OSState) (key : String) : OSState :=
  { os with extBytes := os.extBytes.filter (·.1 != key) }

/-- Convert UTF-8/ASCII bytes to `String` and back. -/
def bytesToString (bs : List UInt8) : String := String.fromUTF8! (ByteArray.mk bs.toArray)
def stringToBytes (s : String) : List UInt8 := s.toUTF8.data.toList

/-- Allocate a fresh aligned block of bytes from oracle slot `idx` (O(N) via `allocArr`). -/
def allocRawBlock (o : Oracle) (idx : Nat) (align : Nat) (hal : 0 < align)
    (perm : Perm) (dom : AllocDomain) (bs : List MemByte) (m : Mem) : Option (Val × Mem) :=
  let arr := bs.toArray
  let sz := arr.size
  if hsz : sz < ptrDiffLimit then
    let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase (o.base idx) sz align hal
    let (bid, m') := m.allocArr sz align perm dom ba arr rfl hsz hal hpos hba hdisj
    some (.ptr bid 0 ⟨0, sz, Nat.zero_le _⟩, m')
  else none

/-- Allocate a NUL-terminated C string block in `dom` (returns pointer + updated memory). -/
def allocCstrBlock (o : Oracle) (idx : Nat) (perm : Perm) (dom : AllocDomain)
    (bs : List UInt8) (m : Mem) : Option (Val × Mem) :=
  allocRawBlock o idx 1 (by decide) perm dom ((bs ++ [0]).map MemByte.byte) m

/-- Append unbuffered bytes to `os.stdoutBuf` (raw fd 1 `write`) or `os.stderrBuf`. -/
def appendStdout (os : OSState) (bs : List UInt8) : OSState := { os with stdoutBuf := os.stdoutBuf ++ bs }
def appendStderr (os : OSState) (bs : List UInt8) : OSState := { os with stderrBuf := os.stderrBuf ++ bs }

/-- Extract integer argument of any fixed-width kind as signed or unsigned `Int`. -/
def argAsInt? : Val → Option Int
  | .int k bv => some (if k.signed then bv.toInt else (bv.toNat : Int))
  | .bool b => some (if b then 1 else 0)
  | _ => none

end Libc
