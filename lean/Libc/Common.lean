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

/-- At most `fuel` bytes of the string at `o + i`, stopping after its terminating NUL (tail-recursive). -/
def strnBytes (m : Mem) (b : BlockId) (o : Int64) (s : SubObj) (fuel i : Nat) : Option (List UInt8) :=
  let rec go (acc : List UInt8) : Nat → Nat → Option (List UInt8)
    | 0, _ => some acc.reverse
    | rem + 1, k =>
      match m.readBytes b (Int64.ofInt (o.toInt + k)) s 1 with
      | some [.byte 0] => some ((0 :: acc).reverse)
      | some [.byte c] => go (c :: acc) rem (k + 1)
      | _ => none
  go [] fuel i

/-- Check whether `arg` is a valid C17/C2y argument for a signed/unsigned integer printf conversion
of bit width `bits` (`32` for default/`h`/`hh`, `64` for `l`/`ll`/`j`/`z`/`t`). -/
def printfIntArgOk (expectSigned : Bool) (bits : Nat) : Val → Bool
  | .int k bv =>
    if k.bits != bits then false
    else if k.signed == expectSigned then true
    else if expectSigned then bv.toNat < (1 <<< (bits - 1))
    else 0 ≤ bv.toInt
  | _ => false

/-- Validate C17/C2y `snprintf` format directives and every consumed variadic argument in `args`
against memory `m` (rejects `%n`, invalid directives, missing/mismatched arguments, and
out-of-bounds/unterminated `%s` / `%.*s` string reads; closes gap G1). -/
def checkPrintfArgs (m : Mem) (fmt : List UInt8) (args : List Val) : Bool :=
  scan fmt.length fmt args
where
  isFlag (b : UInt8) : Bool :=
    b == 45 || b == 43 || b == 32 || b == 35 || b == 48 || b == 39 -- - + ' ' # 0 '
  isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
  skipFlags : List UInt8 → List UInt8
    | b :: rest => if isFlag b then skipFlags rest else b :: rest
    | [] => []
  parseNat (acc : Nat) : List UInt8 → Nat × List UInt8
    | b :: rest =>
      if isDigit b then parseNat (acc * 10 + (b.toNat - 48)) rest
      else (acc, b :: rest)
    | [] => (acc, [])
  parseLen : List UInt8 → Nat × List UInt8
    | 104 :: 104 :: rest => (32, rest) -- hh
    | 104 :: rest => (32, rest)        -- h
    | 108 :: 108 :: rest => (64, rest) -- ll
    | 108 :: rest => (64, rest)        -- l
    | 106 :: rest => (64, rest)        -- j
    | 122 :: rest => (64, rest)        -- z
    | 116 :: rest => (64, rest)        -- t
    | 76 :: rest => (64, rest)         -- L
    | rest => (32, rest)
  checkStrArg (prec? : Option Nat) (arg : Val) : Bool :=
    match prec? with
    | none =>
      match arg with
      | .ptr b o s => (cstrBytes m b o s false).isSome
      | _ => false
    | some 0 => liveOrNull m arg
    | some p =>
      match arg with
      | .ptr b o s => (strnBytes m b o s p 0).isSome
      | _ => false
  scan : Nat → List UInt8 → List Val → Bool
    | 0, [], _ => true
    | 0, _, _ => false
    | _ + 1, [], _ => true
    | fuel + 1, b :: rest, args =>
      if b != 37 then scan fuel rest args
      else match rest with
      | 37 :: rest' => scan fuel rest' args -- %%
      | _ =>
        let r1 := skipFlags rest
        -- Width
        let widthRes : Option (List UInt8 × List Val) :=
          match r1 with
          | 42 :: r2 => -- '*'
            match args with
            | .int .i32 _ :: args' => some (r2, args')
            | _ => none
          | _ =>
            let (_, r2) := parseNat 0 r1
            some (r2, args)
        match widthRes with
        | none => false
        | some (r2, args2) =>
          -- Precision
          let precRes : Option (Option Nat × List UInt8 × List Val) :=
            match r2 with
            | 46 :: 42 :: r3 => -- '.*'
              match args2 with
              | .int .i32 w :: args3 =>
                some (if w.toInt < 0 then none else some w.toInt.toNat, r3, args3)
              | _ => none
            | 46 :: r3 =>
              let (p, r4) := parseNat 0 r3
              some (some p, r4, args2)
            | _ => some (none, r2, args2)
          match precRes with
          | none => false
          | some (prec?, r3, args3) =>
            let (bits, r4) := parseLen r3
            match r4, args3 with
            | 100 :: r5, a :: args4 | 105 :: r5, a :: args4 => -- d, i
              if printfIntArgOk true bits a then scan fuel r5 args4 else false
            | 117 :: r5, a :: args4 | 111 :: r5, a :: args4
            | 120 :: r5, a :: args4 | 88 :: r5, a :: args4 => -- u, o, x, X
              if printfIntArgOk false bits a then scan fuel r5 args4 else false
            | 99 :: r5, a :: args4 => -- c
              let ok := match a with
                | .int .i32 _ => true
                | .int .u32 _ => bits == 64
                | _ => false
              if ok then scan fuel r5 args4 else false
            | 102 :: r5, a :: args4 | 70 :: r5, a :: args4
            | 101 :: r5, a :: args4 | 69 :: r5, a :: args4
            | 103 :: r5, a :: args4 | 71 :: r5, a :: args4
            | 97 :: r5, a :: args4 | 65 :: r5, a :: args4 => -- f F e E g G a A
              match a with
              | .flt ⟨.f64, _⟩ => scan fuel r5 args4
              | _ => false
            | 112 :: r5, a :: args4 => -- p
              if liveOrNull m a then scan fuel r5 args4 else false
            | 115 :: r5, a :: args4 => -- s
              if checkStrArg prec? a then scan fuel r5 args4 else false
            | _, _ => false

/-- `[off, off + n)` is writable through `v`. -/
def writableAt (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with
  | .ptr b off sub =>
    match m.blocks b with
    | some blk => blk.perm == .rw && Mem.inSubBounds blk sub off n
    | none => false
  | _ => false

/-- `[off, off + n)` is readable (in-bounds in a live block) through `v`. -/
def readableAt (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with
  | .ptr b off sub =>
    match m.blocks b with
    | some blk => Mem.inSubBounds blk sub off n
    | none => false
  | _ => false

/-- Standard Linux x86-64 `errno` values. -/
def errnoEPERM : Int := 1
def errnoENOENT : Int := 2
def errnoESRCH : Int := 3
def errnoEINTR : Int := 4
def errnoEIO : Int := 5
def errnoEBADF : Int := 9
def errnoEAGAIN : Int := 11
def errnoENOMEM : Int := 12
def errnoEACCES : Int := 13
def errnoEFAULT : Int := 14
def errnoEBUSY : Int := 16
def errnoEEXIST : Int := 17
def errnoENOTDIR : Int := 20
def errnoEISDIR : Int := 21
def errnoEINVAL : Int := 22
def errnoEMFILE : Int := 24
def errnoENOTTY : Int := 25
def errnoENOSPC : Int := 28
def errnoESPIPE : Int := 29
def errnoEPIPE : Int := 32
def errnoERANGE : Int := 34
def errnoENOSYS : Int := 38
def errnoEAFNOSUPPORT : Int := 97
def errnoECONNRESET : Int := 104
def errnoENOBUFS : Int := 105
def errnoEISCONN : Int := 106
def errnoENOTCONN : Int := 107
def errnoETIMEDOUT : Int := 110
def errnoECONNREFUSED : Int := 111
def errnoEINPROGRESS : Int := 115

/-- Little-endian byte encoding helpers. -/
def leBytesNat (nBytes : Nat) (v : Nat) : List MemByte :=
  (List.range nBytes).map fun i => .byte (UInt8.ofNat ((v >>> (8 * i)) &&& 0xFF))

def leU16 (v : Nat) : List MemByte := leBytesNat 2 v
def leU32 (v : Nat) : List MemByte := leBytesNat 4 v
def leU64 (v : Nat) : List MemByte := leBytesNat 8 v
def leI32 (v : Int) : List MemByte := leBytesNat 4 (BitVec.ofInt 32 v).toNat
def leI64 (v : Int) : List MemByte := leBytesNat 8 (BitVec.ofInt 64 v).toNat

def decodeLeNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat ||| (decodeLeNat rest <<< 8)

def readLeNat (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (n : Nat) : Option Nat :=
  (m.readBytes b off sub n).bind fun mbs => (allConcreteBytes mbs).map decodeLeNat

def readLeI32 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Int :=
  (readLeNat m b off sub 4).map fun u => (BitVec.ofNat 32 u).toInt

def readLeU32 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat :=
  readLeNat m b off sub 4

def readLeI64 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Int :=
  (readLeNat m b off sub 8).map fun u => (BitVec.ofNat 64 u).toInt

def readLeU64 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat :=
  readLeNat m b off sub 8

def readPtrAt (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Val :=
  (m.readBytes b off sub 8).bind Mem.decodePtr

def writePtrAt (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (v : Val) : Option Mem :=
  match v with
  | .null => m.writeBytes b off sub Mem.encodeNull
  | .ptr pb po ps => m.writeBytes b off sub (Mem.encodePtr pb po ps)
  | .fnPtr sym sig => m.writeBytes b off sub (Mem.encodeFnPtr sym sig)
  | _ => none

/-- Update thread-local `errno` (`os.errnoBlk`) when live and writable. -/
def setErrno (m : Mem) (os : OSState) (err : Int) : Mem :=
  match m.blocks os.errnoBlk with
  | some blk =>
    (m.writeBytes os.errnoBlk 0 (Mem.fullSubObj blk) (leI32 err)).getD m
  | none => m

/-- Extract kernel errno from oracle (`o.nums[0]?`, fallback `defErr`). -/
def oracleErrno (o : Oracle) (defErr : Int := errnoEIO) : Int :=
  match o.nums with
  | e :: _ => if e > 0 then e else defErr
  | [] => defErr

/-- Domain-neutral `OSState.extVals` lookup / upsert. -/
def getExtVals (os : OSState) (key : String) : List Val :=
  (os.extVals.find? (fun p => p.1 == key)).map (·.2) |>.getD []

def setExtVals (os : OSState) (key : String) (vs : List Val) : OSState :=
  { os with extVals := (key, vs) :: os.extVals.filter (fun p => p.1 != key) }

def dropExtVals (os : OSState) (key : String) : OSState :=
  { os with extVals := os.extVals.filter (fun p => p.1 != key) }

/-- Domain-neutral `OSState.extBytes` lookup / upsert / delete. -/
def getExtBytes (os : OSState) (key : String) : Option (List UInt8) :=
  (os.extBytes.find? (fun p => p.1 == key)).map (·.2)

def setExtBytes (os : OSState) (key : String) (bs : List UInt8) : OSState :=
  { os with extBytes := (key, bs) :: os.extBytes.filter (fun p => p.1 != key) }

def dropExtBytes (os : OSState) (key : String) : OSState :=
  { os with extBytes := os.extBytes.filter (fun p => p.1 != key) }

/-- Extract a `va_list` argument list from `os.vaLists` by pointer identity. -/
def getVaArgs (m : Mem) (os : OSState) : Val → Option (BlockId × Int64 × List Val)
  | .ptr b off _ =>
    if (m.blocks b).isSome then
      (os.vaLists.find? (fun e => e.1 == b && e.2.1 == off)).map fun e => (b, off, e.2.2)
    else none
  | _ => none

def setVaArgs (os : OSState) (b : BlockId) (off : Int64) (vs : List Val) : OSState :=
  { os with vaLists := (b, off, vs) :: os.vaLists.filter (fun e => !(e.1 == b && e.2.1 == off)) }

/-- Convert UTF-8/ASCII bytes to `String` and back. -/
def bytesToString (bs : List UInt8) : String :=
  String.fromUTF8! (ByteArray.mk bs.toArray)

def stringToBytes (s : String) : List UInt8 :=
  s.toUTF8.data.toList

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
def appendStdout (os : OSState) (bs : List UInt8) : OSState :=
  { os with stdoutBuf := os.stdoutBuf ++ bs }

/-- Flush buffered `<stdio.h>` `stdout` bytes into `os.stdoutBuf`. -/
def flushStdioStdout (os : OSState) : OSState :=
  match getExtBytes os "__stdout_pend" with
  | some pend =>
    let os1 := dropExtBytes os "__stdout_pend"
    if pend.isEmpty then os1 else { os1 with stdoutBuf := os1.stdoutBuf ++ pend }
  | none => os

/-- Append `<stdio.h>` `stdout` bytes with glibc-compatible 4096-byte block buffering
(flushes immediately when `_IONBF` is set via `setvbuf`/`setbuf` or when buffer reaches 4096 bytes;
explicit `fflush`/`fclose`/`exit`/normal `main` return flush pending bytes, whereas `_exit`/`_Exit`/`quick_exit` do not). -/
def appendStdioStdout (os : OSState) (bs : List UInt8) : OSState :=
  if bs.isEmpty then os
  else if getExtVals os "__stdout_unbuf" == [.bool true] then
    appendStdout (flushStdioStdout os) bs
  else
    let cur := (getExtBytes os "__stdout_pend").getD []
    let next := cur ++ bs
    if next.length ≥ 4096 then
      let os1 := dropExtBytes os "__stdout_pend"
      { os1 with stdoutBuf := os1.stdoutBuf ++ next }
    else
      setExtBytes os "__stdout_pend" next

def appendStderr (os : OSState) (bs : List UInt8) : OSState :=
  { os with stderrBuf := os.stderrBuf ++ bs }

/-- Lookup `FILE*` stream descriptor: returns `(fd, flags, pos, eof, err, ungetc)` when valid.
Convention: `fd = 0/1/2` are stdin/stdout/stderr; `fd >= 3` are OS fds; `fd = -2` is `fmemopen`. -/
def lookupFileMeta (os : OSState) (bid : BlockId) : Option (Int × Int × Int × Int × Int × Int) :=
  match getExtVals os s!"__file_{bid}" with
  | [.int .i32 fd, .int .i32 fl, .int .i64 pos, .int .i32 eof, .int .i32 err, .int .i32 ung] =>
    some (fd.toInt, fl.toInt, pos.toInt, eof.toInt, err.toInt, ung.toInt)
  | _ => none

def storeFileMeta (os : OSState) (bid : BlockId) (fd fl pos eof err ung : Int) : OSState :=
  setExtVals os s!"__file_{bid}"
    [.int .i32 (BitVec.ofInt 32 fd), .int .i32 (BitVec.ofInt 32 fl),
     .int .i64 (BitVec.ofInt 64 pos), .int .i32 (BitVec.ofInt 32 eof),
     .int .i32 (BitVec.ofInt 32 err), .int .i32 (BitVec.ofInt 32 ung)]

/-- Extract integer argument of any fixed-width kind as signed or unsigned `Int`. -/
def argAsInt? : Val → Option Int
  | .int k bv => some (if k.signed then bv.toInt else (bv.toNat : Int))
  | .bool b => some (if b then 1 else 0)
  | _ => none

end Libc
