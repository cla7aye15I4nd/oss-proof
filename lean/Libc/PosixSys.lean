import Libc.Common

/-!
# POSIX System, Calendar Time, Environment, Pthread, Iconv, Locale & Math Model (`Libc.PosixSys`)

Executable model of system, calendar time (real proleptic Gregorian UTC conversion via Howard
Hinnant's civil-date algorithms, real `strftime`/`strptime` formatting and parsing), environment,
user/passwd lookup, randomness/PRNG, lifecycle (`atexit`/`quick_exit`) and signal management,
single-threaded POSIX `pthread_*` synchronization with real `pthread_once` callback invocation,
real `iconv` transcoding, C-locale queries, static-build `dlopen` stubs, zstd tracing hooks, and
IEEE-754 `<math.h>` functions.
-/

namespace Libc

open Core Semantics

/-! ### Internal Constants & Helpers -/

private def errnoE2BIG : Int := 7
private def errnoEILSEQ : Int := 84

private def okI32 (v : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i32 (BitVec.ofInt 32 v)) m os

private def okU32 (v : Nat) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .u32 (BitVec.ofNat 32 v)) m os

private def okI64 (v : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i64 (BitVec.ofInt 64 v)) m os

private def okU64 (v : Nat) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .u64 (BitVec.ofNat 64 v)) m os

private def errI32 (err : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os err) os

private def errI64 (err : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os err) os

private def offAdd (off : Int64) (d : Int) : Int64 :=
  Int64.ofInt (off.toInt + d)

private def ptrKey (b : BlockId) (off : Int64) : String :=
  s!"{b}_{off.toInt}"

private def encodePtrBytes : Val → List MemByte
  | .null => Mem.encodeNull
  | .ptr b o s => Mem.encodePtr b o s
  | .fnPtr sym sig => Mem.encodeFnPtr sym sig
  | _ => Mem.encodeNull

private def getOrAllocRoStr (o : Oracle) (slot : Nat) (key : String) (s : String)
    (m : Mem) (os : OSState) : Option (Val × Mem × OSState) :=
  let cached? : Option Val :=
    match getExtVals os key with
    | [.ptr b off sub] => if (m.blocks b).isSome then some (.ptr b off sub) else none
    | _ => none
  match cached? with
  | some v => some (v, m, os)
  | none =>
    (allocCstrBlock o slot .ro .global (stringToBytes s) m).map fun (v, m') =>
      (v, m', setExtVals os key [v])

private def getOrAllocStaticBuf (o : Oracle) (slot : Nat) (key : String)
    (sz align : Nat) (hal : 0 < align) (m : Mem) (os : OSState) :
    Option (Val × Mem × OSState) :=
  let cached? : Option Val :=
    match getExtVals os key with
    | [.ptr b off sub] => if (m.blocks b).isSome then some (.ptr b off sub) else none
    | _ => none
  match cached? with
  | some v => some (v, m, os)
  | none =>
    (allocRawBlock o slot align hal .rw .global (List.replicate sz (.byte 0)) m).map
      fun (v, m') => (v, m', setExtVals os key [v])

private def asciiLower (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

private def asciiUpper (b : UInt8) : UInt8 :=
  if 97 ≤ b && b ≤ 122 then UInt8.ofNat (b.toNat - 32) else b

private def isAsciiWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13 || b == 11 || b == 12

private def isAsciiAlpha (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

private def padNat (w : Nat) (fill : UInt8) (n : Nat) : List UInt8 :=
  let ds := stringToBytes (toString n)
  if ds.length < w then List.replicate (w - ds.length) fill ++ ds else ds

private def readBytesOrZero (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (n : Nat) :
    Option (List UInt8) :=
  (m.readBytes b off sub n).map fun mbs =>
    mbs.map fun mb =>
      match mb with
      | .byte x => x
      | _ => 0

/-! ### 1. Errno & Assert -/

/-- `int *__errno_location(void)`: return pointer to the thread-local 4-byte `errno` block. -/
def errnoLocation (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => .ok (.ptr os.errnoBlk 0 ⟨0, 4, by decide⟩) m os
  | _ => .ub

/-- `void __assert_fail(const char *expr, const char *file, unsigned int line, const char *func)`:
append a standard glibc assertion diagnostic to `stderrBuf` and abort with `abortStatus`. -/
def assertFail (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr be oe se, .ptr bf of_ sf, lineVal, funcVal] =>
    match cstrBytes m be oe se false, cstrBytes m bf of_ sf false, argAsInt? lineVal with
    | some exprBs, some fileBs, some lineNum =>
      let funcStr? : Option String :=
        match funcVal with
        | .null => some ""
        | .ptr bp op sp => (cstrBytes m bp op sp false).map bytesToString
        | _ => none
      match funcStr? with
      | some funcStr =>
        let exprStr := bytesToString exprBs
        let fileStr := bytesToString fileBs
        let msg :=
          if funcStr.isEmpty then s!"{fileStr}:{lineNum}: Assertion `{exprStr}' failed.\n"
          else s!"{fileStr}:{lineNum}: {funcStr}: Assertion `{exprStr}' failed.\n"
        .exit abortStatus m (appendStderr os (stringToBytes msg))
      | none => .ub
    | _, _, _ => .ub
  | _ => .ub

/-! ### 2. Proleptic Gregorian Calendar Math & Time Functions -/

/-- Howard Hinnant's proleptic Gregorian `civil_from_days`: convert days since `1970-01-01`
to `(year, month, day)` with `month ∈ [1, 12]` and `day ∈ [1, 31]`. Uses Lean's Euclidean `/`
which equals floor division for positive divisors. -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yr := if m ≤ 2 then y + 1 else y
  (yr, m, d)

/-- Howard Hinnant's proleptic Gregorian `days_from_civil`: convert `(year, month, day)`
(`month ∈ [1, 12]`, `day ∈ [1, 31]`) to days since `1970-01-01`. -/
def daysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let doy := (153 * (if m > 2 then m - 3 else m + 9) + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Encode LP64 `struct tm` (exact 56 bytes: 9 × `i32`, 4B pad, `i64 tm_gmtoff`, 8B `tm_zone`). -/
def encodeTm (sec min hour mday mon year wday yday isdst : Int) (gmtoff : Int)
    (zonePtr : Val) : List MemByte :=
  leI32 sec ++ leI32 min ++ leI32 hour ++ leI32 mday ++ leI32 mon ++ leI32 year ++
  leI32 wday ++ leI32 yday ++ leI32 isdst ++ leU32 0 ++ leI64 gmtoff ++ encodePtrBytes zonePtr

/-- Decode the 9 standard `i32` fields of an LP64 `struct tm` at `(b, off, sub)`, verifying
full 56-byte readability; uninitialized fields default to `0` so partial-init `strftime` works. -/
def decodeTm (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) :
    Option (Int × Int × Int × Int × Int × Int × Int × Int × Int) := do
  let _ ← m.readBytes b off sub lp64SizeofTm
  let r (d : Int) : Int := (readLeI32 m b (offAdd off d) sub).getD 0
  return (r 0, r 4, r 8, r 12, r 16, r 20, r 24, r 28, r 32)

private def epochToTmFields (t : Int) : Int × Int × Int × Int × Int × Int × Int × Int × Int :=
  let days := t / 86400
  let rem := t % 86400
  let hour := rem / 3600
  let min := (rem % 3600) / 60
  let sec := rem % 60
  let (yr, mon1, mday) := civilFromDays days
  let wday := (days + 4) % 7
  let yday := days - daysFromCivil yr 1 1
  (sec, min, hour, mday, mon1 - 1, yr - 1900, wday, yday, 0)

private def wdayAbbrs : List String := ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
private def wdayFulls : List String :=
  ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
private def monAbbrs : List String :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
private def monFulls : List String :=
  ["January", "February", "March", "April", "May", "June",
   "July", "August", "September", "October", "November", "December"]

private def maxPosixSec : Int := 2 ^ 62

private def isMonotonicClock (clkId : Int) : Bool :=
  clkId == 1 || clkId == 4 || clkId == 6 || clkId == 7

/-- `time_t time(time_t *tloc)`. -/
def time (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [tlocVal] =>
    let t : Int := if o.num > 0 then min o.num maxPosixSec else 1700000000
    match tlocVal with
    | .null => okI64 t m os
    | .ptr b off sub =>
      match m.writeBytes b off sub (leI64 t) with
      | some m' => okI64 t m' os
      | none => .ub
    | _ => .ub
  | _ => .ub

/-- `int gettimeofday(struct timeval *tv, struct timezone *tz)`. -/
def gettimeofday (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [tvVal, tzVal] =>
    let defSec : Int := if o.num > 0 then min o.num maxPosixSec else 1700000000
    let sec : Int := max 0 (min (o.nums[0]?.getD defSec) maxPosixSec)
    let usec : Int := max 0 (min (o.nums[1]?.getD 0) 999999)
    let m1? : Option Mem :=
      match tvVal with
      | .null => some m
      | .ptr b off sub => m.writeBytes b off sub (leI64 sec ++ leI64 usec)
      | _ => none
    match m1? with
    | none => .ub
    | some m1 =>
      let m2? : Option Mem :=
        match tzVal with
        | .null => some m1
        | .ptr b off sub => m1.writeBytes b off sub (List.replicate 8 (.byte 0))
        | _ => none
      match m2? with
      | none => .ub
      | some m2 =>
        if o.fail then errI32 (oracleErrno o errnoEINVAL) m os
        else okI32 0 m2 os
  | _ => .ub

/-- `int clock_gettime(clockid_t clockid, struct timespec *tp)`. -/
def clockGettime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 clkId, .ptr b off sub] =>
    if !writableAt m (.ptr b off sub) 16 then .ub
    else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os
    else
      let defSec : Int := if o.num > 0 then min o.num maxPosixSec else 1700000000
      let sec0 : Int := max 0 (min (o.nums[0]?.getD defSec) maxPosixSec)
      let nsec0 : Int := max 0 (min (o.nums[1]?.getD 0) 999999999)
      let (sec, nsec, os') :=
        if isMonotonicClock clkId.toInt then
          let (pSec, pNsec) :=
            match getExtVals os "__mono_clk" with
            | [.int .i64 sBv, .int .i64 nBv] => (sBv.toInt, nBv.toInt)
            | _ => (0, 0)
          let (s', n') :=
            if sec0 < pSec || (sec0 == pSec && nsec0 < pNsec) then (pSec, pNsec)
            else (sec0, nsec0)
          (s', n', setExtVals os "__mono_clk" [.int .i64 (BitVec.ofInt 64 s'), .int .i64 (BitVec.ofInt 64 n')])
        else (sec0, nsec0, os)
      match m.writeBytes b off sub (leI64 sec ++ leI64 nsec) with
      | some m' => okI32 0 m' os'
      | none => .ub
  | _ => .ub

/-- `int nanosleep(const struct timespec *req, struct timespec *rem)`. -/
def nanosleep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr, remVal] =>
    let remOk := match remVal with | .null => true | _ => writableAt m remVal 16
    if !remOk then .ub
    else
      match readLeI64 m br or_ sr, readLeI64 m br (offAdd or_ 8) sr with
      | some sec, some nsec =>
        if sec < 0 || nsec < 0 || nsec ≥ 1000000000 then errI32 errnoEINVAL m os
        else okI32 0 m os
      | _, _ => .ub
  | _ => .ub

/-- `int usleep(useconds_t usec)`. -/
def usleep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [uVal] =>
    match argAsInt? uVal with
    | some _ => okI32 0 m os
    | none => .ub
  | _ => .ub

/-- `unsigned int sleep(unsigned int seconds)`. -/
def sleep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [sVal] =>
    match argAsInt? sVal with
    | some _ => okU32 0 m os
    | none => .ub
  | _ => .ub

/-- `struct tm *gmtime_r(const time_t *timep, struct tm *result)`. -/
def gmtimeR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st, .ptr br or_ sr] =>
    match readLeI64 m bt ot st with
    | some t =>
      match getOrAllocRoStr o 0 "__tz_gmt" "GMT" m os with
      | some (tzPtr, m1, os1) =>
        let (sec, min, hour, mday, mon, year, wday, yday, isdst) := epochToTmFields t
        let bs := encodeTm sec min hour mday mon year wday yday isdst 0 tzPtr
        match m1.writeBytes br or_ sr bs with
        | some m2 => .ok (.ptr br or_ sr) m2 os1
        | none => .ub
      | none => .ub
    | none => .ub
  | _ => .ub

/-- `struct tm *localtime_r(const time_t *timep, struct tm *result)` (UTC/GMT model). -/
def localtimeR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  gmtimeR o args m os

/-- `struct tm *gmtime(const time_t *timep)` writing into cached static `struct tm`. -/
def gmtime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st] =>
    match readLeI64 m bt ot st with
    | some t =>
      match getOrAllocRoStr o 0 "__tz_gmt" "GMT" m os with
      | some (tzPtr, m1, os1) =>
        match getOrAllocStaticBuf o 1 "__static_tm" lp64SizeofTm 8 (by decide) m1 os1 with
        | some (.ptr bs os_ ss, m2, os2) =>
          let (sec, min, hour, mday, mon, year, wday, yday, isdst) := epochToTmFields t
          let bsTm := encodeTm sec min hour mday mon year wday yday isdst 0 tzPtr
          match m2.writeBytes bs os_ ss bsTm with
          | some m3 => .ok (.ptr bs os_ ss) m3 os2
          | none => .ub
        | _ => .ub
      | none => .ub
    | none => .ub
  | _ => .ub

/-- `struct tm *localtime(const time_t *timep)` (UTC/GMT model). -/
def localtime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  gmtime o args m os

/-- `time_t timegm(struct tm *tm)`: normalize broken-down UTC time and return epoch seconds. -/
def timegm (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st] =>
    if !writableAt m (.ptr bt ot st) lp64SizeofTm then .ub
    else
      let fields? : Option (Int × Int × Int × Int × Int × Int) := do
        let sec ← readLeI32 m bt ot st
        let min ← readLeI32 m bt (offAdd ot 4) st
        let hour ← readLeI32 m bt (offAdd ot 8) st
        let mday ← readLeI32 m bt (offAdd ot 12) st
        let mon ← readLeI32 m bt (offAdd ot 16) st
        let year ← readLeI32 m bt (offAdd ot 20) st
        return (sec, min, hour, mday, mon, year)
      match fields? with
      | some (sec, min, hour, mday, mon, year) =>
        let yAdj := mon / 12
        let normMon := mon % 12
        let fullYear := year + 1900 + yAdj
        let days := daysFromCivil fullYear (normMon + 1) 1 + (mday - 1)
        let epoch := days * 86400 + hour * 3600 + min * 60 + sec
        match getOrAllocRoStr o 0 "__tz_gmt" "GMT" m os with
        | some (tzPtr, m1, os1) =>
          let (s', mi', h', md', mo', yr', wd', yd', isd') := epochToTmFields epoch
          let tmBytes := encodeTm s' mi' h' md' mo' yr' wd' yd' isd' 0 tzPtr
          match m1.writeBytes bt ot st tmBytes with
          | some m2 => okI64 epoch m2 os1
          | none => .ub
        | none => .ub
      | none => .ub
  | _ => .ub

/-- `time_t mktime(struct tm *tm)` (UTC/GMT model). -/
def mktime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  timegm o args m os

/-- `char *ctime_r(const time_t *timep, char *buf)`: format `"Www Mmm dd hh:mm:ss yyyy\n\0"`. -/
def ctimeR (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st, .ptr bb ob sb] =>
    match readLeI64 m bt ot st with
    | some t =>
      let (sec, min, hour, mday, mon, year, wday, _, _) := epochToTmFields t
      let wdStr := wdayAbbrs[(wday % 7).toNat]?.getD "Thu"
      let moStr := monAbbrs[(mon % 12).toNat]?.getD "Jan"
      let fullYear := year + 1900
      let yrBytes :=
        if fullYear < 0 then 45 :: padNat 4 48 fullYear.natAbs
        else padNat 4 48 fullYear.toNat
      let out : List UInt8 :=
        stringToBytes wdStr ++ [32] ++ stringToBytes moStr ++ [32] ++
        padNat 2 32 mday.toNat ++ [32] ++
        padNat 2 48 hour.toNat ++ [58] ++ padNat 2 48 min.toNat ++ [58] ++
        padNat 2 48 sec.toNat ++ [32] ++ yrBytes ++ [10, 0]
      match m.writeBytes bb ob sb (out.map MemByte.byte) with
      | some m' => .ok (.ptr bb ob sb) m' os
      | none => .ub
    | none => .ub
  | _ => .ub

private def formatYear4 (fullYear : Int) : List UInt8 :=
  if fullYear < 0 then 45 :: padNat 4 48 fullYear.natAbs
  else padNat 4 48 fullYear.toNat

private def isoWeekYear (fullYear yday wday : Int) : Int × Nat :=
  let wd := wday % 7
  let isoWday : Int := if wd == 0 then 7 else wd
  let thuDays := daysFromCivil fullYear 1 1 + yday + (4 - isoWday)
  let (isoYr, _, _) := civilFromDays thuDays
  let jan1 := daysFromCivil isoYr 1 1
  let wk := ((thuDays - jan1) / 7 + 1).toNat
  (isoYr, wk)

private def formatStrftimeSpec (sec min hour mday mon year wday yday gmtoff : Int)
    (tzBytes : List UInt8) (spec : UInt8) : List UInt8 :=
  let fullYear := year + 1900
  let wdIdx := (wday % 7).toNat
  let moIdx := (mon % 12).toNat
  let h12 := let r := hour % 12; if r == 0 then 12 else r.toNat
  let fmtDate := formatYear4 fullYear ++ [45] ++ padNat 2 48 (mon + 1).toNat ++ [45] ++ padNat 2 48 mday.toNat
  let fmtTime := padNat 2 48 hour.toNat ++ [58] ++ padNat 2 48 min.toNat ++ [58] ++ padNat 2 48 sec.toNat
  match spec.toNat with
  | 89 => formatYear4 fullYear                                             -- %Y
  | 121 => padNat 2 48 (fullYear % 100).toNat                              -- %y
  | 67 =>                                                                  -- %C
    let c := fullYear / 100
    if c < 0 then 45 :: padNat 2 48 c.natAbs else padNat 2 48 c.toNat
  | 109 => padNat 2 48 (mon + 1).toNat                                     -- %m
  | 100 => padNat 2 48 mday.toNat                                          -- %d
  | 101 => padNat 2 32 mday.toNat                                          -- %e
  | 72 => padNat 2 48 hour.toNat                                           -- %H
  | 107 => padNat 2 32 hour.toNat                                          -- %k
  | 73 => padNat 2 48 h12                                                  -- %I
  | 108 => padNat 2 32 h12                                                 -- %l
  | 77 => padNat 2 48 min.toNat                                            -- %M
  | 83 => padNat 2 48 sec.toNat                                            -- %S
  | 97 => stringToBytes (wdayAbbrs[wdIdx]?.getD "Sun")                     -- %a
  | 65 => stringToBytes (wdayFulls[wdIdx]?.getD "Sunday")                  -- %A
  | 98 | 104 => stringToBytes (monAbbrs[moIdx]?.getD "Jan")                -- %b / %h
  | 66 => stringToBytes (monFulls[moIdx]?.getD "January")                  -- %B
  | 112 => stringToBytes (if hour < 12 then "AM" else "PM")                -- %p
  | 80 => stringToBytes (if hour < 12 then "am" else "pm")                 -- %P
  | 106 => padNat 3 48 (yday + 1).toNat                                    -- %j
  | 119 => stringToBytes (toString wdIdx)                                  -- %w
  | 117 => stringToBytes (toString (if wdIdx == 0 then 7 else wdIdx))      -- %u
  | 70 => fmtDate                                                          -- %F
  | 84 | 88 => fmtTime                                                     -- %T / %X
  | 82 => padNat 2 48 hour.toNat ++ [58] ++ padNat 2 48 min.toNat          -- %R
  | 68 | 120 =>                                                            -- %D / %x
    padNat 2 48 (mon + 1).toNat ++ [47] ++ padNat 2 48 mday.toNat ++ [47] ++
    padNat 2 48 (fullYear % 100).toNat
  | 114 =>                                                                 -- %r
    padNat 2 48 h12 ++ [58] ++ padNat 2 48 min.toNat ++ [58] ++ padNat 2 48 sec.toNat ++
    [32] ++ stringToBytes (if hour < 12 then "AM" else "PM")
  | 99 =>                                                                  -- %c
    stringToBytes (wdayAbbrs[wdIdx]?.getD "Sun") ++ [32] ++
    stringToBytes (monAbbrs[moIdx]?.getD "Jan") ++ [32] ++
    padNat 2 32 mday.toNat ++ [32] ++ fmtTime ++ [32] ++ formatYear4 fullYear
  | 43 =>                                                                  -- %+
    stringToBytes (wdayAbbrs[wdIdx]?.getD "Sun") ++ [32] ++
    stringToBytes (monAbbrs[moIdx]?.getD "Jan") ++ [32] ++
    padNat 2 32 mday.toNat ++ [32] ++ fmtTime ++ [32] ++ tzBytes ++ [32] ++ formatYear4 fullYear
  | 122 =>                                                                 -- %z
    let sign : UInt8 := if gmtoff < 0 then 45 else 43
    let absMin := gmtoff.natAbs / 60
    sign :: padNat 2 48 (absMin / 60) ++ padNat 2 48 (absMin % 60)
  | 90 => tzBytes                                                          -- %Z
  | 115 =>                                                                 -- %s
    let epoch := daysFromCivil fullYear (mon + 1) mday * 86400 + hour * 3600 + min * 60 + sec
    stringToBytes (toString epoch)
  | 85 => padNat 2 48 ((yday + 7 - (wday % 7)) / 7).toNat                  -- %U
  | 87 =>                                                                  -- %W
    let monWday : Int := let r := wday % 7; if r == 0 then 6 else r - 1
    padNat 2 48 ((yday + 7 - monWday) / 7).toNat
  | 86 => padNat 2 48 (isoWeekYear fullYear yday wday).2                   -- %V
  | 71 => formatYear4 (isoWeekYear fullYear yday wday).1                   -- %G
  | 103 => padNat 2 48 ((isoWeekYear fullYear yday wday).1 % 100).toNat    -- %g
  | 110 => [10]                                                            -- %n
  | 116 => [9]                                                             -- %t
  | 37 => [37]                                                             -- %%
  | _ => [37, spec]

private def runStrftime (sec min hour mday mon year wday yday gmtoff : Int)
    (tzBytes : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | 37 :: 69 :: c :: rest | 37 :: 79 :: c :: rest =>
    formatStrftimeSpec sec min hour mday mon year wday yday gmtoff tzBytes c ++
    runStrftime sec min hour mday mon year wday yday gmtoff tzBytes rest
  | 37 :: c :: rest =>
    formatStrftimeSpec sec min hour mday mon year wday yday gmtoff tzBytes c ++
    runStrftime sec min hour mday mon year wday yday gmtoff tzBytes rest
  | b :: rest =>
    b :: runStrftime sec min hour mday mon year wday yday gmtoff tzBytes rest

/-- `size_t strftime(char *s, size_t max, const char *format, const struct tm *tm)` with real
proleptic Gregorian calendar formatting (replaces oracle-backed `strftime`). -/
def strftimeReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, .int .u64 maxSz, .ptr bf of_ sf, .ptr bt ot st] =>
    match cstrBytes m bf of_ sf false, decodeTm m bt ot st with
    | some fmtBs, some (sec, min, hour, mday, mon, year, wday, yday, _) =>
      if !validStrftimeFmt fmtBs then .ub
      else
        let gmtoff := (readLeI64 m bt (offAdd ot 40) st).getD 0
        let tzBytes :=
          match readPtrAt m bt (offAdd ot 48) st with
          | some (.ptr bz oz sz) => (cstrBytes m bz oz sz false).getD (stringToBytes "GMT")
          | _ => stringToBytes "GMT"
        let out := runStrftime sec min hour mday mon year wday yday gmtoff tzBytes fmtBs
        if maxSz == 0 then
          if liveOrNull m dst then okU64 0 m os else .ub
        else
          match dst with
          | .ptr bd od sd =>
            if !writableAt m dst maxSz.toNat then .ub
            else if out.length < maxSz.toNat then
              match m.writeBytes bd od sd ((out ++ [0]).map MemByte.byte) with
              | some m' => okU64 out.length m' os
              | none => .ub
            else okU64 0 m os
          | _ => .ub
    | _, _ => .ub
  | _ => .ub

private structure ParsedTm where
  sec? : Option Int := none
  min? : Option Int := none
  hour? : Option Int := none
  mday? : Option Int := none
  mon? : Option Int := none
  year? : Option Int := none
  wday? : Option Int := none
  yday? : Option Int := none
  gmtoff? : Option Int := none
  hour12? : Option Int := none
  isPm? : Option Bool := none

private def parseDigitsMax (maxDigs : Nat) (inp : List UInt8) :
    Option (Int × Nat × List UInt8) :=
  let rec go (rem : Nat) (acc : Int) (cnt : Nat) : List UInt8 → Option (Int × Nat × List UInt8)
    | b :: rest =>
      if rem > 0 && 48 ≤ b && b ≤ 57 then
        go (rem - 1) (acc * 10 + Int.ofNat (b.toNat - 48)) (cnt + 1) rest
      else if cnt > 0 then some (acc, cnt, b :: rest)
      else none
    | [] => if cnt > 0 then some (acc, cnt, []) else none
  go maxDigs 0 0 inp

private def matchPrefixCI : List UInt8 → List UInt8 → Option (Nat × List UInt8)
  | [], inp => some (0, inp)
  | p :: ps, b :: bs =>
    if asciiLower p == asciiLower b then
      (matchPrefixCI ps bs).map fun (n, rest) => (n + 1, rest)
    else none
  | _ :: _, [] => none

private def matchNameListCI (names : List String) (inp : List UInt8) :
    Option (Nat × Nat × List UInt8) :=
  let rec go (idx : Nat) : List String → Option (Nat × Nat × List UInt8)
    | [] => none
    | nm :: rest =>
      match matchPrefixCI (stringToBytes nm) inp with
      | some (len, rem) => some (idx, len, rem)
      | none => go (idx + 1) rest
  go 0 names

private def skipWs (cnt : Nat) : List UInt8 → Nat × List UInt8
  | b :: rest => if isAsciiWs b then skipWs (cnt + 1) rest else (cnt, b :: rest)
  | [] => (cnt, [])

private def skipSpaces (cnt : Nat) : List UInt8 → Nat × List UInt8
  | 32 :: rest => skipSpaces (cnt + 1) rest
  | xs => (cnt, xs)

private def skipAlpha (cnt : Nat) : List UInt8 → Nat × List UInt8
  | b :: rest => if isAsciiAlpha b then skipAlpha (cnt + 1) rest else (cnt, b :: rest)
  | [] => (cnt, [])

private def parseTzOffset (inp : List UInt8) : Option (Int × Nat × List UInt8) :=
  match inp with
  | 90 :: rest | 122 :: rest => some (0, 1, rest) -- 'Z' / 'z'
  | signB :: rest =>
    if signB != 43 && signB != 45 then none
    else
      let sign : Int := if signB == 45 then -1 else 1
      match parseDigitsMax 2 rest with
      | some (hh, c1, r1) =>
        if hh < 0 || hh > 23 then none
        else
          let (colonCnt, r2) := match r1 with | 58 :: xs => (1, xs) | xs => (0, xs)
          match parseDigitsMax 2 r2 with
          | some (mm, c2, r3) =>
            if mm < 0 || mm > 59 then none
            else some (sign * (hh * 3600 + mm * 60), 1 + c1 + colonCnt + c2, r3)
          | none =>
            if colonCnt == 0 then some (sign * (hh * 3600), 1 + c1, r1)
            else none
      | none => none
  | [] => none

private def runStrptime : Nat → List UInt8 → List UInt8 → Nat → ParsedTm →
    Option (Nat × ParsedTm)
  | 0, [], _, cons, st => some (cons, st)
  | 0, _ :: _, _, _, _ => none
  | _ + 1, [], _, cons, st => some (cons, st)
  | fuel + 1, 37 :: 69 :: c :: frest, inp, cons, st
  | fuel + 1, 37 :: 79 :: c :: frest, inp, cons, st =>
    runStrptime fuel (37 :: c :: frest) inp cons st
  | fuel + 1, 37 :: c :: frest, inp, cons, st =>
    match c.toNat with
    | 37 => -- %%
      match inp with
      | 37 :: irest => runStrptime fuel frest irest (cons + 1) st
      | _ => none
    | 110 | 116 => -- %n / %t
      let (w, irest) := skipWs 0 inp
      runStrptime fuel frest irest (cons + w) st
    | 84 => -- %T -> %H:%M:%S
      runStrptime fuel (stringToBytes "%H:%M:%S" ++ frest) inp cons st
    | 82 => -- %R -> %H:%M
      runStrptime fuel (stringToBytes "%H:%M" ++ frest) inp cons st
    | 70 => -- %F -> %Y-%m-%d
      runStrptime fuel (stringToBytes "%Y-%m-%d" ++ frest) inp cons st
    | 68 => -- %D -> %m/%d/%y
      runStrptime fuel (stringToBytes "%m/%d/%y" ++ frest) inp cons st
    | 89 => -- %Y
      match parseDigitsMax 4 inp with
      | some (v, n, irest) =>
        runStrptime fuel frest irest (cons + n) { st with year? := some (v - 1900) }
      | none => none
    | 121 => -- %y
      match parseDigitsMax 2 inp with
      | some (v, n, irest) =>
        let yr := if v ≥ 69 then v else v + 100
        runStrptime fuel frest irest (cons + n) { st with year? := some yr }
      | none => none
    | 109 => -- %m
      match parseDigitsMax 2 inp with
      | some (v, n, irest) =>
        if 1 ≤ v && v ≤ 12 then
          runStrptime fuel frest irest (cons + n) { st with mon? := some (v - 1) }
        else none
      | none => none
    | 100 | 101 => -- %d / %e
      let (sp, inp') := if c == 101 then skipSpaces 0 inp else (0, inp)
      match parseDigitsMax 2 inp' with
      | some (v, n, irest) =>
        if 1 ≤ v && v ≤ 31 then
          runStrptime fuel frest irest (cons + sp + n) { st with mday? := some v }
        else none
      | none => none
    | 72 | 107 => -- %H / %k
      let (sp, inp') := if c == 107 then skipSpaces 0 inp else (0, inp)
      match parseDigitsMax 2 inp' with
      | some (v, n, irest) =>
        if 0 ≤ v && v ≤ 23 then
          runStrptime fuel frest irest (cons + sp + n) { st with hour? := some v }
        else none
      | none => none
    | 73 | 108 => -- %I / %l
      let (sp, inp') := if c == 108 then skipSpaces 0 inp else (0, inp)
      match parseDigitsMax 2 inp' with
      | some (v, n, irest) =>
        if 1 ≤ v && v ≤ 12 then
          runStrptime fuel frest irest (cons + sp + n) { st with hour12? := some v }
        else none
      | none => none
    | 112 => -- %p
      match matchPrefixCI (stringToBytes "AM") inp with
      | some (n, irest) =>
        runStrptime fuel frest irest (cons + n) { st with isPm? := some false }
      | none =>
        match matchPrefixCI (stringToBytes "PM") inp with
        | some (n, irest) =>
          runStrptime fuel frest irest (cons + n) { st with isPm? := some true }
        | none => none
    | 77 => -- %M
      match parseDigitsMax 2 inp with
      | some (v, n, irest) =>
        if 0 ≤ v && v ≤ 59 then
          runStrptime fuel frest irest (cons + n) { st with min? := some v }
        else none
      | none => none
    | 83 => -- %S
      match parseDigitsMax 2 inp with
      | some (v, n, irest) =>
        if 0 ≤ v && v ≤ 60 then
          runStrptime fuel frest irest (cons + n) { st with sec? := some v }
        else none
      | none => none
    | 98 | 66 | 104 => -- %b / %B / %h
      match matchNameListCI monFulls inp <|> matchNameListCI monAbbrs inp with
      | some (idx, n, irest) =>
        runStrptime fuel frest irest (cons + n) { st with mon? := some (Int.ofNat idx) }
      | none => none
    | 97 | 65 => -- %a / %A
      match matchNameListCI wdayFulls inp <|> matchNameListCI wdayAbbrs inp with
      | some (idx, n, irest) =>
        runStrptime fuel frest irest (cons + n) { st with wday? := some (Int.ofNat idx) }
      | none => none
    | 106 => -- %j
      match parseDigitsMax 3 inp with
      | some (v, n, irest) =>
        if 1 ≤ v && v ≤ 366 then
          runStrptime fuel frest irest (cons + n) { st with yday? := some (v - 1) }
        else none
      | none => none
    | 119 => -- %w
      match parseDigitsMax 1 inp with
      | some (v, n, irest) =>
        if 0 ≤ v && v ≤ 6 then
          runStrptime fuel frest irest (cons + n) { st with wday? := some v }
        else none
      | none => none
    | 122 => -- %z
      match parseTzOffset inp with
      | some (offSec, n, irest) =>
        runStrptime fuel frest irest (cons + n) { st with gmtoff? := some offSec }
      | none => none
    | 90 => -- %Z
      let (n, irest) := skipAlpha 0 inp
      if n > 0 then runStrptime fuel frest irest (cons + n) st else none
    | _ => none
  | _ + 1, [37], _, _, _ => none
  | fuel + 1, fb :: frest, inp, cons, st =>
    if isAsciiWs fb then
      let (w, irest) := skipWs 0 inp
      runStrptime fuel frest irest (cons + w) st
    else
      match inp with
      | ib :: irest =>
        if ib == fb then runStrptime fuel frest irest (cons + 1) st else none
      | [] => none

private def writeOptI32Field (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (fieldOff : Int) (v? : Option Int) : Option Mem :=
  match v? with
  | none => some m
  | some v => m.writeBytes b (offAdd off fieldOff) sub (leI32 v)

private def writeOptI64Field (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (fieldOff : Int) (v? : Option Int) : Option Mem :=
  match v? with
  | none => some m
  | some v => m.writeBytes b (offAdd off fieldOff) sub (leI64 v)

/-- `char *strptime(const char *s, const char *format, struct tm *tm)`: parse date/time string
into `struct tm` fields and return pointer to the first unconsumed byte (or `NULL` on mismatch). -/
def strptimeReal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss, .ptr bf of_ sf, .ptr bt ot st] =>
    if !writableAt m (.ptr bt ot st) lp64SizeofTm then .ub
    else
      match cstrBytes m bs os_ ss false, cstrBytes m bf of_ sf false with
      | some sBs, some fmtBs =>
        let fuel := fmtBs.length * 8 + sBs.length + 16
        match runStrptime fuel fmtBs sBs 0 {} with
        | none => .ok .null m os
        | some (consumed, pst) =>
          let finalHour? : Option Int :=
            match pst.hour? with
            | some h => some h
            | none =>
              match pst.hour12? with
              | none => none
              | some h12 =>
                match pst.isPm? with
                | some true => some (if h12 == 12 then 12 else h12 + 12)
                | some false => some (if h12 == 12 then 0 else h12)
                | none => some (h12 % 12)
          let patched? : Option Mem := do
            let m1 ← writeOptI32Field m bt ot st 0 pst.sec?
            let m2 ← writeOptI32Field m1 bt ot st 4 pst.min?
            let m3 ← writeOptI32Field m2 bt ot st 8 finalHour?
            let m4 ← writeOptI32Field m3 bt ot st 12 pst.mday?
            let m5 ← writeOptI32Field m4 bt ot st 16 pst.mon?
            let m6 ← writeOptI32Field m5 bt ot st 20 pst.year?
            let m7 ← writeOptI32Field m6 bt ot st 24 pst.wday?
            let m8 ← writeOptI32Field m7 bt ot st 28 pst.yday?
            writeOptI64Field m8 bt ot st 40 pst.gmtoff?
          match patched? with
          | some m' => .ok (.ptr bs (offAdd os_ (Int.ofNat consumed)) ss) m' os
          | none => .ub
      | _, _ => .ub
  | _ => .ub

/-! ### 3. Environment, Process, User & System Info -/

private def cacheEnvVal (o : Oracle) (name : String) (valBs : List UInt8) (m : Mem) (os : OSState) :
    Option (Val × Mem × OSState) :=
  let envKey := s!"__env_{name}"
  let pKey := s!"__env_ptr_{name}"
  (allocCstrBlock o 0 .ro .global valBs m).map fun (ptr, m') =>
    let os1 := setExtBytes os envKey valBs
    let os2 := setExtVals os1 pKey [ptr]
    (ptr, m', os2)

/-- `char *getenv(const char *name)`: look up `os.extBytes["__env_<name>"]` (`some [0]` = unset,
`some bs` = cached C-string pointer), falling back to the oracle when unseen. -/
def getenv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn] =>
    match cstrBytes m bn on sn false with
    | some nameBs =>
      let name := bytesToString nameBs
      let envKey := s!"__env_{name}"
      let pKey := s!"__env_ptr_{name}"
      match getExtBytes os envKey with
      | some [0] => .ok .null m os
      | some bs =>
        match getExtVals os pKey with
        | [.ptr pb po ps] =>
          if cstrBytes m pb po ps false == some bs then .ok (.ptr pb po ps) m os
          else
            match cacheEnvVal o name bs m os with
            | some (ptr, m', os') => .ok ptr m' os'
            | none => .ok .null m os
        | _ =>
          match cacheEnvVal o name bs m os with
          | some (ptr, m', os') => .ok ptr m' os'
          | none => .ok .null m os
      | none =>
        if o.fail || (o.bytes.isEmpty && o.num == 0) then .ok .null m os
        else
          let valBs := o.bytes.takeWhile (· != 0)
          match cacheEnvVal o name valBs m os with
          | some (ptr, m', os') => .ok ptr m' os'
          | none => .ok .null m os
    | none => .ub
  | _ => .ub

/-- `char *secure_getenv(const char *name)`. -/
def secureGetenv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  getenv o args m os

/-- `int setenv(const char *name, const char *value, int overwrite)`. -/
def setenv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null, .ptr bv ov sv, .int .i32 _] =>
    match cstrBytes m bv ov sv false with
    | some _ => errI32 errnoEINVAL m os
    | none => .ub
  | [.ptr bn on sn, .ptr bv ov sv, .int .i32 overwrite] =>
    match cstrBytes m bn on sn false, cstrBytes m bv ov sv false with
    | some nameBs, some valBs =>
      if nameBs.isEmpty || nameBs.contains 61 then errI32 errnoEINVAL m os
      else
        let name := bytesToString nameBs
        let envKey := s!"__env_{name}"
        let alreadySet :=
          match getExtBytes os envKey with
          | some [0] | none => false
          | some _ => true
        if alreadySet && overwrite.toInt == 0 then okI32 0 m os
        else
          match cacheEnvVal o name valBs m os with
          | some (_, m', os') => okI32 0 m' os'
          | none => errI32 errnoENOMEM m os
    | _, _ => .ub
  | _ => .ub

/-- `int unsetenv(const char *name)`. -/
def unsetenv (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null] => errI32 errnoEINVAL m os
  | [.ptr bn on sn] =>
    match cstrBytes m bn on sn false with
    | some nameBs =>
      if nameBs.isEmpty || nameBs.contains 61 then errI32 errnoEINVAL m os
      else
        let name := bytesToString nameBs
        let os1 := setExtBytes os s!"__env_{name}" [0]
        let os2 := dropExtVals os1 s!"__env_ptr_{name}"
        okI32 0 m os2
    | none => .ub
  | _ => .ub

/-- `int putenv(char *string)`. -/
def putenv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    match cstrBytes m bs os_ ss false with
    | some rawBs =>
      match rawBs.findIdx? (· == 61) with
      | some idx =>
        let nameBs := rawBs.take idx
        let valBs := rawBs.drop (idx + 1)
        if nameBs.isEmpty then errI32 errnoEINVAL m os
        else
          let name := bytesToString nameBs
          match cacheEnvVal o name valBs m os with
          | some (_, m', os') => okI32 0 m' os'
          | none => errI32 errnoENOMEM m os
      | none =>
        let name := bytesToString rawBs
        let os1 := setExtBytes os s!"__env_{name}" [0]
        let os2 := dropExtVals os1 s!"__env_ptr_{name}"
        okI32 0 m os2
    | none => .ub
  | _ => .ub

/-- `pid_t getpid(void)`. -/
def getpid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okI32 (if o.num > 0 then o.num else 1000) m os
  | _ => .ub

/-- `pid_t getppid(void)`. -/
def getppid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okI32 (if o.num > 0 then o.num else 1000) m os
  | _ => .ub

/-- `uid_t getuid(void)`. -/
def getuid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okU32 (if o.num > 0 then o.num.toNat else 1000) m os
  | _ => .ub

/-- `uid_t geteuid(void)`. -/
def geteuid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okU32 (if o.num > 0 then o.num.toNat else 1000) m os
  | _ => .ub

/-- `gid_t getgid(void)`. -/
def getgid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okU32 (if o.num > 0 then o.num.toNat else 1000) m os
  | _ => .ub

/-- `gid_t getegid(void)`. -/
def getegid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okU32 (if o.num > 0 then o.num.toNat else 1000) m os
  | _ => .ub

private def passwdFieldsFromOracle (o : Oracle) (defName : List UInt8) (defUid : Nat) :
    List UInt8 × List UInt8 × Nat × Nat × List UInt8 × List UInt8 × List UInt8 :=
  let clean (bs : List UInt8) := bs.takeWhile (· != 0)
  let name := clean (o.bytesList[0]?.getD defName)
  let passwd := clean (o.bytesList[1]?.getD (stringToBytes "x"))
  let gecos := clean (o.bytesList[2]?.getD [])
  let dir := clean (o.bytesList[3]?.getD (stringToBytes "/home/user"))
  let shell := clean (o.bytesList[4]?.getD (stringToBytes "/bin/sh"))
  let uid : Nat := match (o.nums[0]? : Option Int) with | some u => if u ≥ 0 then u.toNat else defUid | none => defUid
  let gid : Nat := match (o.nums[1]? : Option Int) with | some g => if g ≥ 0 then g.toNat else 1000 | none => 1000
  (name, passwd, uid, gid, gecos, dir, shell)

private def encodePasswd (pName pPasswd : Val) (uid gid : Nat)
    (pGecos pDir pShell : Val) : List MemByte :=
  encodePtrBytes pName ++ encodePtrBytes pPasswd ++ leU32 uid ++ leU32 gid ++
  encodePtrBytes pGecos ++ encodePtrBytes pDir ++ encodePtrBytes pShell

private def buildStaticPasswd (o : Oracle) (defName : List UInt8) (defUid : Nat)
    (m : Mem) (os : OSState) : ExtOutcome :=
  if o.fail then .ok .null m os
  else
    let (sName, sPasswd, uid, gid, sGecos, sDir, sShell) :=
      passwdFieldsFromOracle o defName defUid
    let built? : Option (Val × Mem × OSState) := do
      let (pName, m1) ← allocCstrBlock o 1 .ro .global sName m
      let (pPasswd, m2) ← allocCstrBlock o 2 .ro .global sPasswd m1
      let (pGecos, m3) ← allocCstrBlock o 3 .ro .global sGecos m2
      let (pDir, m4) ← allocCstrBlock o 4 .ro .global sDir m3
      let (pShell, m5) ← allocCstrBlock o 5 .ro .global sShell m4
      let (pwdPtr, m6, os1) ← getOrAllocStaticBuf o 0 "__static_passwd" 48 8 (by decide) m5 os
      match pwdPtr with
      | .ptr bp op sp =>
        let m7 ← m6.writeBytes bp op sp (encodePasswd pName pPasswd uid gid pGecos pDir pShell)
        return (pwdPtr, m7, os1)
      | _ => none
    match built? with
    | some (ptr, m', os') => .ok ptr m' os'
    | none => .ok .null m os

private def fillPasswdR (o : Oracle) (defName : List UInt8) (defUid : Nat)
    (bp : BlockId) (op : Int64) (sp : SubObj)
    (bufVal : Val) (buflen : Nat)
    (br : BlockId) (or_ : Int64) (sr : SubObj)
    (m : Mem) (os : OSState) : ExtOutcome :=
  let bufOk := if buflen > 0 then writableAt m bufVal buflen else liveOrNull m bufVal
  if !writableAt m (.ptr bp op sp) 48 || !writableAt m (.ptr br or_ sr) 8 || !bufOk then .ub
  else if o.fail then
    match writePtrAt m br or_ sr .null with
    | some m' => okI32 0 m' os
    | none => .ub
  else
    let (sName, sPasswd, uid, gid, sGecos, sDir, sShell) :=
      passwdFieldsFromOracle o defName defUid
    let o0 : Nat := 0
    let o1 : Nat := o0 + sName.length + 1
    let o2 : Nat := o1 + sPasswd.length + 1
    let o3 : Nat := o2 + sGecos.length + 1
    let o4 : Nat := o3 + sDir.length + 1
    let needed : Nat := o4 + sShell.length + 1
    if buflen < needed then
      match writePtrAt m br or_ sr .null with
      | some m' => okI32 errnoERANGE m' os
      | none => .ub
    else
      match bufVal with
      | .ptr bb ob sb =>
        let flat :=
          (sName ++ [0] ++ sPasswd ++ [0] ++ sGecos ++ [0] ++ sDir ++ [0] ++ sShell ++ [0]).map
            MemByte.byte
        let pName := Val.ptr bb (offAdd ob (Int.ofNat o0)) sb
        let pPasswd := Val.ptr bb (offAdd ob (Int.ofNat o1)) sb
        let pGecos := Val.ptr bb (offAdd ob (Int.ofNat o2)) sb
        let pDir := Val.ptr bb (offAdd ob (Int.ofNat o3)) sb
        let pShell := Val.ptr bb (offAdd ob (Int.ofNat o4)) sb
        let written? : Option Mem := do
          let m1 ← m.writeBytes bb ob sb flat
          let m2 ← m1.writeBytes bp op sp (encodePasswd pName pPasswd uid gid pGecos pDir pShell)
          writePtrAt m2 br or_ sr (.ptr bp op sp)
        match written? with
        | some m' => okI32 0 m' os
        | none => .ub
      | _ => .ub

/-- `struct passwd *getpwuid(uid_t uid)`. -/
def getpwuid (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [uidVal] =>
    match argAsInt? uidVal with
    | some u => buildStaticPasswd o (stringToBytes "user") u.toNat m os
    | none => .ub
  | _ => .ub

/-- `int getpwuid_r(uid_t uid, struct passwd *pwd, char *buf, size_t buflen, struct passwd **result)`. -/
def getpwuidR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [uidVal, .ptr bp op sp, bufVal, .int .u64 buflen, .ptr br or_ sr] =>
    match argAsInt? uidVal with
    | some u => fillPasswdR o (stringToBytes "user") u.toNat bp op sp bufVal buflen.toNat br or_ sr m os
    | none => .ub
  | _ => .ub

/-- `struct passwd *getpwnam(const char *name)`. -/
def getpwnam (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn] =>
    match cstrBytes m bn on sn false with
    | some nameBs => buildStaticPasswd o nameBs 1000 m os
    | none => .ub
  | _ => .ub

/-- `int getpwnam_r(const char *name, struct passwd *pwd, char *buf, size_t buflen, struct passwd **result)`. -/
def getpwnamR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn, .ptr bp op sp, bufVal, .int .u64 buflen, .ptr br or_ sr] =>
    match cstrBytes m bn on sn false with
    | some nameBs => fillPasswdR o nameBs 1000 bp op sp bufVal buflen.toNat br or_ sr m os
    | none => .ub
  | _ => .ub

/-- `long sysconf(int name)` with Linux x86-64 `_SC_*` constants. -/
def sysconf (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 name] =>
    match name.toInt with
    | 30 => okI64 4096 m os    -- _SC_PAGESIZE
    | 84 => okI64 1 m os       -- _SC_NPROCESSORS_ONLN
    | 83 => okI64 1 m os       -- _SC_NPROCESSORS_CONF
    | 4 => okI64 1024 m os     -- _SC_OPEN_MAX
    | 2 => okI64 100 m os      -- _SC_CLK_TCK
    | 70 => okI64 1024 m os    -- _SC_GETPW_R_SIZE_MAX
    | 69 => okI64 1024 m os    -- _SC_GETGR_R_SIZE_MAX
    | 180 => okI64 64 m os     -- _SC_HOST_NAME_MAX
    | 60 => okI64 1024 m os    -- _SC_IOV_MAX
    | 0 => okI64 2097152 m os  -- _SC_ARG_MAX
    | 1 => okI64 4096 m os     -- _SC_CHILD_MAX
    | 3 => okI64 65536 m os    -- _SC_NGROUPS_MAX
    | 5 => okI64 16 m os       -- _SC_STREAM_MAX
    | 29 => okI64 200809 m os  -- _SC_VERSION
    | _ =>
      if o.num > 0 then okI64 o.num m os
      else errI64 errnoEINVAL m os
  | _ => .ub

private def padUtsField65 (s : String) : List MemByte :=
  let bs := (stringToBytes s).take 64
  (bs ++ List.replicate (65 - bs.length) 0).map MemByte.byte

/-- `int uname(struct utsname *buf)` (390 bytes = 6 × 65-byte NUL-terminated fields). -/
def uname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bu ou su] =>
    if !writableAt m (.ptr bu ou su) 390 then .ub
    else if o.fail then errI32 (oracleErrno o errnoEFAULT) m os
    else
      let payload : List MemByte :=
        if o.bytes.length == 390 then o.bytes.map MemByte.byte
        else
          padUtsField65 "Linux" ++ padUtsField65 "localhost" ++ padUtsField65 "6.6.0" ++
          padUtsField65 "#1" ++ padUtsField65 "x86_64" ++ padUtsField65 "(none)"
      match m.writeBytes bu ou su payload with
      | some m' => okI32 0 m' os
      | none => .ub
  | _ => .ub

/-- `int getrlimit(int resource, struct rlimit *rlim)`. -/
def getrlimit (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [resVal, .ptr br or_ sr] =>
    match argAsInt? resVal with
    | none => .ub
    | some _ =>
      if !writableAt m (.ptr br or_ sr) 16 then .ub
      else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os
      else
        let cur := (BitVec.ofInt 64 (o.nums[0]?.getD 1024)).toNat
        let mx := (BitVec.ofInt 64 (o.nums[1]?.getD 4096)).toNat
        match m.writeBytes br or_ sr (leU64 cur ++ leU64 mx) with
        | some m' => okI32 0 m' os
        | none => .ub
  | _ => .ub

/-- `int setrlimit(int resource, const struct rlimit *rlim)`. -/
def setrlimit (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [resVal, .ptr br or_ sr] =>
    match argAsInt? resVal, readLeU64 m br or_ sr, readLeU64 m br (offAdd or_ 8) sr with
    | some _, some cur, some mx =>
      if cur > mx then errI32 errnoEINVAL m os
      else if o.fail then errI32 (oracleErrno o errnoEPERM) m os
      else okI32 0 m os
    | _, _, _ => .ub
  | _ => .ub

/-! ### 4. Randomness & PRNG -/

private def xorshift64 (x : UInt64) : UInt64 :=
  let x1 := x ^^^ (x <<< 13)
  let x2 := x1 ^^^ (x1 >>> 7)
  x2 ^^^ (x2 <<< 17)

private def prngSeed (o : Oracle) (os : OSState) : UInt64 :=
  let base : UInt64 :=
    match getExtVals os "__prng" with
    | [.int .u64 s] => if s.toNat == 0 then 0x9E3779B97F4A7C15 else UInt64.ofNat s.toNat
    | _ => 0x9E3779B97F4A7C15
  let mixed := base ^^^ UInt64.ofNat (BitVec.ofInt 64 o.num).toNat
  if mixed == 0 then 0x9E3779B97F4A7C15 else mixed

private def genXorshiftBytes : Nat → UInt64 → List UInt8 → List UInt8 × UInt64
  | 0, s, acc => (acc.reverse, s)
  | n + 1, s, acc =>
    let s' := xorshift64 s
    genXorshiftBytes n s' (UInt8.ofNat (s'.toNat &&& 0xFF) :: acc)

private def fillRandomBytes (o : Oracle) (n : Nat) (os : OSState) : List UInt8 × OSState :=
  let fromOracle := o.bytes.take n
  if fromOracle.length ≥ n then (fromOracle, os)
  else
    let rem := n - fromOracle.length
    let (extra, s') := genXorshiftBytes rem (prngSeed o os) []
    let os' := setExtVals os "__prng" [.int .u64 (BitVec.ofNat 64 s'.toNat)]
    (fromOracle ++ extra, os')

/-- `ssize_t getrandom(void *buf, size_t buflen, unsigned int flags)`. -/
def getrandom (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, lenVal, flagsVal] =>
    match argAsInt? lenVal, argAsInt? flagsVal with
    | some lenI, some _ =>
      if lenI < 0 then .ub
      else
        let n := lenI.toNat
        if n == 0 then
          if !liveOrNull m bufVal then .ub
          else if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os
          else okI64 0 m os
        else
          match bufVal with
          | .ptr bb ob sb =>
            if !writableAt m bufVal n then .ub
            else if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os
            else
              let (bs, os') := fillRandomBytes o n os
              match m.writeBytes bb ob sb (bs.map MemByte.byte) with
              | some m' => okI64 (Int.ofNat n) m' os'
              | none => .ub
          | _ => .ub
    | _, _ => .ub
  | _ => .ub

/-- `int getentropy(void *buffer, size_t length)`. -/
def getentropy (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, .int .u64 len] =>
    let n := len.toNat
    if n > 256 then errI32 errnoEIO m os
    else if n == 0 then
      if !liveOrNull m bufVal then .ub
      else if o.fail then errI32 (oracleErrno o errnoEIO) m os
      else okI32 0 m os
    else
      match bufVal with
      | .ptr bb ob sb =>
        if !writableAt m bufVal n then .ub
        else if o.fail then errI32 (oracleErrno o errnoEIO) m os
        else
          let (bs, os') := fillRandomBytes o n os
          match m.writeBytes bb ob sb (bs.map MemByte.byte) with
          | some m' => okI32 0 m' os'
          | none => .ub
      | _ => .ub
  | _ => .ub

/-- `uint32_t arc4random(void)`. -/
def arc4random (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    let (bs, os') := fillRandomBytes o 4 os
    let v : Nat :=
      (bs.getD 0 0).toNat |||
      ((bs.getD 1 0).toNat <<< 8) |||
      ((bs.getD 2 0).toNat <<< 16) |||
      ((bs.getD 3 0).toNat <<< 24)
    okU32 v m os'
  | _ => .ub

/-- `void arc4random_buf(void *buf, size_t nbytes)`. -/
def arc4randomBuf (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, .int .u64 len] =>
    let n := len.toNat
    if n == 0 then
      if liveOrNull m bufVal then .ok .void m os else .ub
    else
      match bufVal with
      | .ptr bb ob sb =>
        if !writableAt m bufVal n then .ub
        else
          let (bs, os') := fillRandomBytes o n os
          match m.writeBytes bb ob sb (bs.map MemByte.byte) with
          | some m' => .ok .void m' os'
          | none => .ub
      | _ => .ub
  | _ => .ub

/-- `long syscall(long number, ...)` dispatching Linux x86-64 `SYS_getrandom` (318) and
`SYS_gettid` (186); unsupported numbers fail with `ENOSYS`. -/
def linuxSyscall (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | numVal :: rest =>
    match argAsInt? numVal with
    | some 318 => getrandom o rest m os
    | some 186 => okI64 (if o.num > 0 then o.num else 1000) m os
    | some _ => errI64 errnoENOSYS m os
    | none => .ub
  | [] => .ub

/-- `void srand(unsigned int seed)`. -/
def srand (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [sVal] =>
    match argAsInt? sVal with
    | some s =>
      let os' := setExtVals os "__rand_seed" [.int .u64 (BitVec.ofInt 64 s)]
      .ok .void m os'
    | none => .ub
  | _ => .ub

/-- `void srandom(unsigned int seed)`. -/
def srandom (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  srand args m os

private def stepRandLcg (os : OSState) : Nat × OSState :=
  let cur : UInt64 :=
    match getExtVals os "__rand_seed" with
    | [.int .u64 s] => UInt64.ofNat s.toNat
    | _ => 1
  let next : UInt64 := cur * 1103515245 + 12345
  let out : Nat := (next.toNat >>> 16) &&& 0x7FFFFFFF
  (out, setExtVals os "__rand_seed" [.int .u64 (BitVec.ofNat 64 next.toNat)])

/-- `int rand(void)` using standard POSIX/glibc LCG. -/
def rand (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    let (v, os') := stepRandLcg os
    okI32 (Int.ofNat v) m os'
  | _ => .ub

/-- `long random(void)` using standard POSIX/glibc LCG. -/
def random (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    let (v, os') := stepRandLcg os
    okI64 (Int.ofNat v) m os'
  | _ => .ub

/-! ### 5. Lifecycle (`atexit` / `quick_exit`) & Signals -/

private def registerExitHandler (key : String) (args : List Val) (m : Mem) (os : OSState) :
    ExtOutcome :=
  match args with
  | [.fnPtr sym sig] =>
    if sig.unqual == .fnPtr .void [] false then
      let cur := getExtVals os key
      okI32 0 m (setExtVals os key (.fnPtr sym sig :: cur))
    else .ub
  | _ => .ub

/-- `int atexit(void (*func)(void))`. -/
def atexit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  registerExitHandler "__atexit" args m os

/-- `int at_quick_exit(void (*func)(void))`. -/
def atQuickExit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  registerExitHandler "__at_quick_exit" args m os

private def runAtExitLoop (key : String) (flushOut : Bool) (code : Int) : Nat → Mem → OSState → ExtOutcome
  | 0, m, os => .exit code m (if flushOut then flushStdioStdout os else os)
  | fuel + 1, m, os =>
    match getExtVals os key with
    | fn :: rest =>
      let os' := setExtVals os key rest
      .callFn fn [] m os' (fun _ m1 os1 => runAtExitLoop key flushOut code fuel m1 os1)
    | [] => .exit code m (if flushOut then flushStdioStdout os else os)

/-- Invoke registered `atexit` handlers LIFO (bounded by fuel 64) and flush stdio `stdout` before exiting with `code`. -/
def runExitWithAtExit (code : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  runAtExitLoop "__atexit" true code 64 m os

/-- `void quick_exit(int status)`: invoke `at_quick_exit` handlers LIFO before exiting without flushing stdio streams (C11 §7.22.4.7). -/
def quickExit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c] => runAtExitLoop "__at_quick_exit" false c.toInt 64 m os
  | _ => .ub

/-- Direct-call POSIX `__sigsetjmp(env, savemask)` / `setjmp(env)` / `_setjmp(env)`:
validates writable 200-byte x86-64 glibc `jmp_buf`/`sigjmp_buf`, records the buffer, and returns `0`.
(Non-local `longjmp`/`siglongjmp` jumps remain out-of-scope `.ub`.) -/
def sigsetjmp (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 savemask] =>
    if !writableAt m (.ptr b off sub) 200 then .ub
    else
      let payload := List.replicate 64 (.byte 0) ++ leI32 savemask.toInt ++ List.replicate 132 (.byte 0)
      match m.writeBytes b off sub payload with
      | some m' => okI32 0 m' os
      | none => .ub
  | [.ptr b off sub] =>
    if !writableAt m (.ptr b off sub) 200 then .ub
    else
      match m.writeBytes b off sub (List.replicate 200 (.byte 0)) with
      | some m' => okI32 0 m' os
      | none => .ub
  | _ => .ub

/-- `int sigaction(int signum, const struct sigaction *act, struct sigaction *oldact)`
(LP64 `sizeof(struct sigaction) = 152`). -/
def sigaction (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 signum, actVal, oldactVal] =>
    let actOk := match actVal with | .null => true | _ => readableAt m actVal 152
    let oldOk := match oldactVal with | .null => true | _ => writableAt m oldactVal 152
    if !actOk || !oldOk then .ub
    else
      let s := signum.toInt
      if s < 1 || s > 64 || (actVal != .null && (s == 9 || s == 19)) then
        errI32 errnoEINVAL m os
      else
        let maskKey := s!"__sigact_mask_{s}"
        let fnKey := s!"__sigact_fn_{s}"
        let newData? : Option (Option (Val × Val × List UInt8)) :=
          match actVal with
          | .null => some none
          | .ptr ba oa sa =>
            let h := (readPtrAt m ba oa sa).getD .null
            let r := (readPtrAt m ba (offAdd oa 144) sa).getD .null
            match readBytesOrZero m ba (offAdd oa 8) sa 128,
                  readBytesOrZero m ba (offAdd oa 136) sa 4 with
            | some maskBs, some flBs => some (some (h, r, maskBs ++ flBs))
            | _, _ => none
          | _ => none
        match newData? with
        | none => .ub
        | some newOpt =>
          let m1? : Option Mem :=
            match oldactVal with
            | .null => some m
            | .ptr bo oo so =>
              let (oldH, oldR) : Val × Val :=
                match getExtVals os fnKey with
                | [h, r] => (h, r)
                | _ => (.null, .null)
              let oldMF := (getExtBytes os maskKey).getD (List.replicate 132 0)
              let oldMF132 := (oldMF.take 132) ++ List.replicate (132 - (oldMF.take 132).length) 0
              let payload : List MemByte :=
                encodePtrBytes oldH ++ oldMF132.map MemByte.byte ++
                List.replicate 4 (.byte 0) ++ encodePtrBytes oldR
              m.writeBytes bo oo so payload
            | _ => none
          match m1? with
          | none => .ub
          | some m1 =>
            let os1 :=
              match newOpt with
              | none => os
              | some (h, r, mfBs) =>
                setExtVals (setExtBytes os maskKey mfBs) fnKey [h, r]
            okI32 0 m1 os1
  | _ => .ub

/-- `int sigemptyset(sigset_t *set)` (128 zero bytes on Linux x86-64). -/
def sigemptyset (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    match m.writeBytes bs os_ ss (List.replicate 128 (.byte 0)) with
    | some m' => okI32 0 m' os
    | none => .ub
  | _ => .ub

/-- `int sigaddset(sigset_t *set, int signum)`. -/
def sigaddset (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss, .int .i32 signum] =>
    if !writableAt m (.ptr bs os_ ss) 128 then .ub
    else
      let s := signum.toInt
      if s < 1 || s > 64 then errI32 errnoEINVAL m os
      else
        let bit := (s - 1).toNat
        let byteIdx := bit / 8
        let mask := UInt8.ofNat (1 <<< (bit % 8))
        let addrOff := offAdd os_ (Int.ofNat byteIdx)
        match m.readBytes bs addrOff ss 1 with
        | some [.byte cur] =>
          match m.writeBytes bs addrOff ss [.byte (cur ||| mask)] with
          | some m' => okI32 0 m' os
          | none => .ub
        | _ => .ub
  | _ => .ub

/-- `int sigprocmask(int how, const sigset_t *set, sigset_t *oldset)`. -/
def sigprocmask (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 how, setVal, oldsetVal] =>
    let setOk := match setVal with | .null => true | _ => readableAt m setVal 128
    let oldOk := match oldsetVal with | .null => true | _ => writableAt m oldsetVal 128
    if !setOk || !oldOk then .ub
    else
      let h := how.toInt
      if setVal != .null && h != 0 && h != 1 && h != 2 then
        errI32 errnoEINVAL m os
      else
        let newBs? : Option (Option (List UInt8)) :=
          match setVal with
          | .null => some none
          | .ptr bs os_ ss => (readBytesOrZero m bs os_ ss 128).map some
          | _ => none
        match newBs? with
        | none => .ub
        | some newOpt =>
          let curMask := (getExtBytes os "__sigmask").getD (List.replicate 128 0)
          let m1? : Option Mem :=
            match oldsetVal with
            | .null => some m
            | .ptr bo oo so => m.writeBytes bo oo so (curMask.map MemByte.byte)
            | _ => none
          match m1? with
          | none => .ub
          | some m1 =>
            let os1 :=
              match newOpt with
              | none => os
              | some nbs =>
                let updated :=
                  if h == 0 then List.zipWith (· ||| ·) curMask nbs
                  else if h == 1 then
                    List.zipWith (fun a b => UInt8.ofNat (a.toNat &&& (0xFF - b.toNat))) curMask nbs
                  else nbs
                setExtBytes os "__sigmask" updated
            okI32 0 m1 os1
  | _ => .ub

/-- `int raise(int sig)`: `SIGABRT` (6) terminates with `128 + 6`, others succeed. -/
def raise (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 sig] =>
    let s := sig.toInt
    if s == 6 then .exit (128 + s) m os
    else if s < 0 || s > 64 then errI32 errnoEINVAL m os
    else okI32 0 m os
  | _ => .ub

/-- `int kill(pid_t pid, int sig)`. -/
def kill (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _pid, .int .i32 sig] =>
    let s := sig.toInt
    if s < 0 || s > 64 then errI32 errnoEINVAL m os
    else okI32 0 m os
  | _ => .ub

/-- `unsigned int alarm(unsigned int seconds)`. -/
def alarm (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 _sec] => okU32 0 m os
  | _ => .ub

/-- Precondition check for `signalExt`. -/
def signalExtOk (args : List Val) : Bool :=
  let sigTy : CTy := .fnPtr .void [.int .i32] false
  match args with
  | [.int .i32 _, .null] => true
  | [.int .i32 _, .fnPtr _ sig] => sig.unqual == sigTy
  | _ => false

/-- Total transition for `signalExt` when `signalExtOk` holds. -/
def signalExtRun (args : List Val) (m : Mem) (os : OSState) : Val × Mem × OSState :=
  let sigTy : CTy := .fnPtr .void [.int .i32] false
  let sigErr : Val := .fnPtr ⟨some "__posix__", "SIG_ERR"⟩ sigTy
  match args with
  | [.int .i32 signum, handler] =>
    let s := signum.toInt
    if s < 1 || s > 64 || s == 9 || s == 19 then (sigErr, setErrno m os errnoEINVAL, os)
    else
      let key := s!"__sig_h_{s}"
      let prev := (getExtVals os key).headD .null
      (prev, m, setExtVals os key [handler])
  | _ => (sigErr, m, os)

/-- Extended `signal(int signum, sighandler_t handler)` for `SIG_DFL` and C handler pointers. -/
def signalExt (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  if signalExtOk args then
    let r := signalExtRun args m os
    .ok r.1 r.2.1 r.2.2
  else .ub

/-! ### 6. Single-Threaded POSIX `pthread_*` -/

/-- `int pthread_once(pthread_once_t *once_control, void (*init_routine)(void))`:
invoke `init_routine` exactly once via `ExtOutcome.callFn` when `*once_control == 0`. -/
def pthreadOnce (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bOnce oOnce sOnce, .fnPtr sym sig] =>
    if sig.unqual != .fnPtr .void [] false then .ub
    else
      match readLeI32 m bOnce oOnce sOnce with
      | some st =>
        if st != 0 then okI32 0 m os
        else
          match m.writeBytes bOnce oOnce sOnce (leI32 2) with
          | some m' =>
            .callFn (.fnPtr sym sig) [] m' os (fun _ m2 os2 => okI32 0 m2 os2)
          | none => .ub
      | none => .ub
  | _ => .ub

/-- `int pthread_key_create(pthread_key_t *key, void (*destructor)(void *))`. -/
def pthreadKeyCreate (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bk ok sk, dtorVal] =>
    let dtorOk := match dtorVal with | .null | .fnPtr _ _ => true | _ => false
    if !dtorOk then .ub
    else
      let nextId : Nat :=
        match getExtVals os "__pkey_next" with
        | [.int .u32 n] => n.toNat
        | _ => 1
      match m.writeBytes bk ok sk (leU32 nextId) with
      | some m' =>
        let os1 := setExtVals os "__pkey_next" [.int .u32 (BitVec.ofNat 32 (nextId + 1))]
        let os2 := setExtVals os1 s!"__pkey_val_{nextId}" [.null]
        let os3 :=
          if dtorVal != .null then setExtVals os2 s!"__pkey_dtor_{nextId}" [dtorVal]
          else os2
        okI32 0 m' os3
      | none => .ub
  | _ => .ub

/-- `int pthread_key_delete(pthread_key_t key)`. -/
def pthreadKeyDelete (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 key] =>
    let os1 := dropExtVals os s!"__pkey_val_{key.toNat}"
    let os2 := dropExtVals os1 s!"__pkey_dtor_{key.toNat}"
    okI32 0 m os2
  | _ => .ub

/-- `int pthread_setspecific(pthread_key_t key, const void *value)`. -/
def pthreadSetspecific (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 key, val] =>
    match val with
    | .null | .ptr _ _ _ | .fnPtr _ _ =>
      okI32 0 m (setExtVals os s!"__pkey_val_{key.toNat}" [val])
    | _ => .ub
  | _ => .ub

/-- `void *pthread_getspecific(pthread_key_t key)`. -/
def pthreadGetspecific (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 key] =>
    match getExtVals os s!"__pkey_val_{key.toNat}" with
    | [v] => .ok v m os
    | _ => .ok .null m os
  | _ => .ub

private def getMutexState (os : OSState) (key : String) : Int × Int :=
  match getExtVals os key with
  | [.int .i32 cnt, .int .i32 kind] => (cnt.toInt, kind.toInt)
  | [.int .i32 cnt] => (cnt.toInt, 0)
  | _ => (0, 0)

private def setMutexState (os : OSState) (key : String) (cnt kind : Int) : OSState :=
  setExtVals os key [.int .i32 (BitVec.ofInt 32 cnt), .int .i32 (BitVec.ofInt 32 kind)]

/-- `int pthread_mutexattr_init(pthread_mutexattr_t *attr)`. -/
def pthreadMutexattrInit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa] =>
    if !writableAt m (.ptr ba oa sa) 1 then .ub
    else okI32 0 m (setExtVals os s!"__mtxattr_{ptrKey ba oa}" [.int .i32 0])
  | _ => .ub

/-- `int pthread_mutexattr_destroy(pthread_mutexattr_t *attr)`. -/
def pthreadMutexattrDestroy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa] =>
    if !writableAt m (.ptr ba oa sa) 1 then .ub
    else okI32 0 m (dropExtVals os s!"__mtxattr_{ptrKey ba oa}")
  | _ => .ub

/-- `int pthread_mutexattr_settype(pthread_mutexattr_t *attr, int type)`. -/
def pthreadMutexattrSettype (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .i32 kind] =>
    if !writableAt m (.ptr ba oa sa) 1 then .ub
    else okI32 0 m (setExtVals os s!"__mtxattr_{ptrKey ba oa}" [.int .i32 kind])
  | _ => .ub

/-- `int pthread_mutex_init(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr)`. -/
def pthreadMutexInit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm, attrVal] =>
    let attrOk := match attrVal with | .null => true | _ => readableAt m attrVal 1
    if !writableAt m (.ptr bm om sm) 1 || !attrOk then .ub
    else
      let kind : Int :=
        match attrVal with
        | .ptr ba oa _ =>
          match getExtVals os s!"__mtxattr_{ptrKey ba oa}" with
          | [.int .i32 k] => k.toInt
          | _ => 0
        | _ => 0
      okI32 0 m (setMutexState os s!"__mtx_{ptrKey bm om}" 0 kind)
  | _ => .ub

/-- `int pthread_mutex_destroy(pthread_mutex_t *mutex)`. -/
def pthreadMutexDestroy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm] =>
    if !writableAt m (.ptr bm om sm) 1 then .ub
    else okI32 0 m (dropExtVals os s!"__mtx_{ptrKey bm om}")
  | _ => .ub

/-- `int pthread_mutex_lock(pthread_mutex_t *mutex)`. -/
def pthreadMutexLock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm] =>
    if !writableAt m (.ptr bm om sm) 1 then .ub
    else
      let k := s!"__mtx_{ptrKey bm om}"
      let (cnt, kind) := getMutexState os k
      okI32 0 m (setMutexState os k (cnt + 1) kind)
  | _ => .ub

/-- `int pthread_mutex_trylock(pthread_mutex_t *mutex)`: returns `EBUSY` (16) if a non-recursive
mutex is already locked. -/
def pthreadMutexTrylock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm] =>
    if !writableAt m (.ptr bm om sm) 1 then .ub
    else
      let k := s!"__mtx_{ptrKey bm om}"
      let (cnt, kind) := getMutexState os k
      if cnt > 0 && kind != 1 then okI32 errnoEBUSY m os
      else okI32 0 m (setMutexState os k (cnt + 1) kind)
  | _ => .ub

/-- `int pthread_mutex_unlock(pthread_mutex_t *mutex)`. -/
def pthreadMutexUnlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm] =>
    if !writableAt m (.ptr bm om sm) 1 then .ub
    else
      let k := s!"__mtx_{ptrKey bm om}"
      let (cnt, kind) := getMutexState os k
      let cnt' := if cnt > 0 then cnt - 1 else 0
      okI32 0 m (setMutexState os k cnt' kind)
  | _ => .ub

private def getRwlockState (os : OSState) (key : String) : Int × Int :=
  match getExtVals os key with
  | [.int .i32 rd, .int .i32 wr] => (rd.toInt, wr.toInt)
  | _ => (0, 0)

private def setRwlockState (os : OSState) (key : String) (rd wr : Int) : OSState :=
  setExtVals os key [.int .i32 (BitVec.ofInt 32 rd), .int .i32 (BitVec.ofInt 32 wr)]

/-- `int pthread_rwlock_init(pthread_rwlock_t *rwlock, const pthread_rwlockattr_t *attr)`. -/
def pthreadRwlockInit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr, attrVal] =>
    let attrOk := match attrVal with | .null => true | _ => readableAt m attrVal 1
    if !writableAt m (.ptr br or_ sr) 1 || !attrOk then .ub
    else okI32 0 m (setRwlockState os s!"__rwl_{ptrKey br or_}" 0 0)
  | _ => .ub

/-- `int pthread_rwlock_destroy(pthread_rwlock_t *rwlock)`. -/
def pthreadRwlockDestroy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr] =>
    if !writableAt m (.ptr br or_ sr) 1 then .ub
    else okI32 0 m (dropExtVals os s!"__rwl_{ptrKey br or_}")
  | _ => .ub

/-- `int pthread_rwlock_rdlock(pthread_rwlock_t *rwlock)`. -/
def pthreadRwlockRdlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr] =>
    if !writableAt m (.ptr br or_ sr) 1 then .ub
    else
      let k := s!"__rwl_{ptrKey br or_}"
      let (rd, wr) := getRwlockState os k
      okI32 0 m (setRwlockState os k (rd + 1) wr)
  | _ => .ub

/-- `int pthread_rwlock_tryrdlock(pthread_rwlock_t *rwlock)`. -/
def pthreadRwlockTryrdlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr] =>
    if !writableAt m (.ptr br or_ sr) 1 then .ub
    else
      let k := s!"__rwl_{ptrKey br or_}"
      let (rd, wr) := getRwlockState os k
      if wr > 0 then okI32 errnoEBUSY m os
      else okI32 0 m (setRwlockState os k (rd + 1) wr)
  | _ => .ub

/-- `int pthread_rwlock_wrlock(pthread_rwlock_t *rwlock)`. -/
def pthreadRwlockWrlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr] =>
    if !writableAt m (.ptr br or_ sr) 1 then .ub
    else
      let k := s!"__rwl_{ptrKey br or_}"
      let (rd, wr) := getRwlockState os k
      okI32 0 m (setRwlockState os k rd (wr + 1))
  | _ => .ub

/-- `int pthread_rwlock_trywrlock(pthread_rwlock_t *rwlock)`. -/
def pthreadRwlockTrywrlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr] =>
    if !writableAt m (.ptr br or_ sr) 1 then .ub
    else
      let k := s!"__rwl_{ptrKey br or_}"
      let (rd, wr) := getRwlockState os k
      if rd > 0 || wr > 0 then okI32 errnoEBUSY m os
      else okI32 0 m (setRwlockState os k rd 1)
  | _ => .ub

/-- `int pthread_rwlock_unlock(pthread_rwlock_t *rwlock)`. -/
def pthreadRwlockUnlock (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr] =>
    if !writableAt m (.ptr br or_ sr) 1 then .ub
    else
      let k := s!"__rwl_{ptrKey br or_}"
      let (rd, wr) := getRwlockState os k
      let (rd', wr') := if wr > 0 then (rd, wr - 1) else if rd > 0 then (rd - 1, wr) else (0, 0)
      okI32 0 m (setRwlockState os k rd' wr')
  | _ => .ub

/-- `int pthread_cond_init(pthread_cond_t *cond, const pthread_condattr_t *attr)`. -/
def pthreadCondInit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bc oc sc, attrVal] =>
    let attrOk := match attrVal with | .null => true | _ => readableAt m attrVal 1
    if !writableAt m (.ptr bc oc sc) 1 || !attrOk then .ub
    else okI32 0 m os
  | _ => .ub

/-- `int pthread_cond_destroy(pthread_cond_t *cond)`. -/
def pthreadCondDestroy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bc oc sc] => if writableAt m (.ptr bc oc sc) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_cond_signal(pthread_cond_t *cond)`. -/
def pthreadCondSignal (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bc oc sc] => if writableAt m (.ptr bc oc sc) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_cond_broadcast(pthread_cond_t *cond)`. -/
def pthreadCondBroadcast (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bc oc sc] => if writableAt m (.ptr bc oc sc) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_cond_wait(pthread_cond_t *cond, pthread_mutex_t *mutex)`. -/
def pthreadCondWait (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bc oc sc, .ptr bm om sm] =>
    if writableAt m (.ptr bc oc sc) 1 && writableAt m (.ptr bm om sm) 1 then okI32 0 m os
    else .ub
  | _ => .ub

/-- `int pthread_cond_timedwait(pthread_cond_t *cond, pthread_mutex_t *mutex, const struct timespec *abstime)`. -/
def pthreadCondTimedwait (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bc oc sc, .ptr bm om sm, .ptr bt ot st] =>
    if writableAt m (.ptr bc oc sc) 1 && writableAt m (.ptr bm om sm) 1 &&
       readableAt m (.ptr bt ot st) 16 then
      okI32 errnoETIMEDOUT m os
    else .ub
  | _ => .ub

/-- `int pthread_attr_init(pthread_attr_t *attr)`. -/
def pthreadAttrInit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa] => if writableAt m (.ptr ba oa sa) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_attr_destroy(pthread_attr_t *attr)`. -/
def pthreadAttrDestroy (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa] => if writableAt m (.ptr ba oa sa) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_attr_setdetachstate(pthread_attr_t *attr, int detachstate)`. -/
def pthreadAttrSetdetachstate (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .i32 _] => if writableAt m (.ptr ba oa sa) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_attr_setguardsize(pthread_attr_t *attr, size_t guardsize)`. -/
def pthreadAttrSetguardsize (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .u64 _] => if writableAt m (.ptr ba oa sa) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `int pthread_attr_setstacksize(pthread_attr_t *attr, size_t stacksize)`. -/
def pthreadAttrSetstacksize (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .u64 _] => if writableAt m (.ptr ba oa sa) 1 then okI32 0 m os else .ub
  | _ => .ub

/-- `pthread_t pthread_self(void)`. -/
def pthreadSelf (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okU64 1 m os
  | _ => .ub

/-- `int pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start)(void *), void *arg)`:
returns `EAGAIN` (11) under single-threaded semantics. -/
def pthreadCreate (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st, attrVal, .fnPtr _ _, _argVal] =>
    let attrOk := match attrVal with | .null => true | _ => readableAt m attrVal 1
    if writableAt m (.ptr bt ot st) 8 && attrOk then okI32 errnoEAGAIN m os
    else .ub
  | _ => .ub

/-- `int pthread_detach(pthread_t thread)`. -/
def pthreadDetach (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 _] => okI32 errnoESRCH m os
  | _ => .ub

/-- `int pthread_join(pthread_t thread, void **retval)`. -/
def pthreadJoin (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 _, retVal] =>
    let retOk := match retVal with | .null => true | _ => writableAt m retVal 8
    if retOk then okI32 errnoESRCH m os else .ub
  | _ => .ub

/-- `int pthread_kill(pthread_t thread, int sig)`. -/
def pthreadKill (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u64 _, .int .i32 _] => okI32 errnoESRCH m os
  | _ => .ub

/-- `void pthread_exit(void *retval)`. -/
def pthreadExit (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [_] => .exit 0 m os
  | _ => .ub

/-- `int pthread_getconcurrency(void)`. -/
def pthreadGetconcurrency (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okI32 0 m os
  | _ => .ub

/-- `int pthread_setconcurrency(int new_level)`. -/
def pthreadSetconcurrency (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _] => okI32 0 m os
  | _ => .ub

/-- `int sched_yield(void)`. -/
def schedYield (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => okI32 0 m os
  | _ => .ub

/-! ### 7. Iconv, Locale, Dlopen, Zstd Trace & IEEE-754 Math -/

private inductive IconvEnc where
  | utf8 | ascii | latin1 | utf16le | utf16be | cp1252
  deriving DecidableEq

private def iconvEncToByte : IconvEnc → UInt8
  | .utf8 => 0
  | .ascii => 1
  | .latin1 => 2
  | .utf16le => 3
  | .utf16be => 4
  | .cp1252 => 5

private def iconvEncOfByte : UInt8 → Option IconvEnc
  | 0 => some .utf8
  | 1 => some .ascii
  | 2 => some .latin1
  | 3 => some .utf16le
  | 4 => some .utf16be
  | 5 => some .cp1252
  | _ => none

private def splitDoubleSlash : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | 47 :: 47 :: rest => ([], rest)
  | b :: rest =>
    let (pre, suf) := splitDoubleSlash rest
    (b :: pre, suf)

private def parseIconvSpec (bs : List UInt8) : Option (IconvEnc × Bool) :=
  let (encBs, sufBs) := splitDoubleSlash (bs.map asciiUpper)
  let encStr := bytesToString encBs
  let sufStr := bytesToString sufBs
  let ignoreErr :=
    sufStr == "IGNORE" || sufStr == "TRANSLIT//IGNORE" || sufStr == "IGNORE//TRANSLIT"
  let enc? : Option IconvEnc :=
    match encStr with
    | "UTF-8" | "UTF8" | "" => some .utf8
    | "ASCII" | "US-ASCII" | "ANSI_X3.4-1968" => some .ascii
    | "ISO-8859-1" | "ISO8859-1" | "ISO88591" | "ISO_8859-1" | "LATIN1" | "L1" => some .latin1
    | "UTF-16LE" | "UTF16LE" => some .utf16le
    | "UTF-16BE" | "UTF16BE" | "UTF-16" | "UTF16" => some .utf16be
    | "CP1252" | "WINDOWS-1252" | "WINDOWS1252" => some .cp1252
    | _ => none
  enc?.map fun e => (e, ignoreErr)

private def cp1252Table : List (UInt8 × Nat) :=
  [(0x80, 0x20AC), (0x82, 0x201A), (0x83, 0x0192), (0x84, 0x201E), (0x85, 0x2026),
   (0x86, 0x2020), (0x87, 0x2021), (0x88, 0x02C6), (0x89, 0x2030), (0x8A, 0x0160),
   (0x8B, 0x2039), (0x8C, 0x0152), (0x8E, 0x017D), (0x91, 0x2018), (0x92, 0x2019),
   (0x93, 0x201C), (0x94, 0x201D), (0x95, 0x2022), (0x96, 0x2013), (0x97, 0x2014),
   (0x98, 0x02DC), (0x99, 0x2122), (0x9A, 0x0161), (0x9B, 0x203A), (0x9C, 0x0153),
   (0x9E, 0x017E), (0x9F, 0x0178)]

private inductive IconvDec where
  | done
  | ok (cp : Nat) (step : Nat) (rest : List UInt8)
  | incomplete
  | illegal

private def decodeUtf16Unit (le : Bool) (b0 b1 : UInt8) : Nat :=
  if le then b0.toNat ||| (b1.toNat <<< 8) else (b0.toNat <<< 8) ||| b1.toNat

private def decodeOne (enc : IconvEnc) (inp : List UInt8) : IconvDec :=
  match inp with
  | [] => .done
  | b0 :: rest =>
    match enc with
    | .ascii => if b0 < 0x80 then .ok b0.toNat 1 rest else .illegal
    | .latin1 => .ok b0.toNat 1 rest
    | .cp1252 =>
      if b0 < 0x80 || b0 ≥ 0xA0 then .ok b0.toNat 1 rest
      else
        match cp1252Table.find? (fun p => p.1 == b0) with
        | some (_, cp) => .ok cp 1 rest
        | none => .illegal
    | .utf8 =>
      let c0 := b0.toNat
      if c0 < 0x80 then .ok c0 1 rest
      else if 0xC2 ≤ c0 && c0 ≤ 0xDF then
        match rest with
        | [] => .incomplete
        | b1 :: r1 =>
          let c1 := b1.toNat
          if 0x80 ≤ c1 && c1 ≤ 0xBF then
            .ok (((c0 &&& 0x1F) <<< 6) ||| (c1 &&& 0x3F)) 2 r1
          else .illegal
      else if 0xE0 ≤ c0 && c0 ≤ 0xEF then
        match rest with
        | [] => .incomplete
        | b1 :: r1 =>
          let c1 := b1.toNat
          if !(0x80 ≤ c1 && c1 ≤ 0xBF) || (c0 == 0xE0 && c1 < 0xA0) ||
             (c0 == 0xED && c1 ≥ 0xA0) then .illegal
          else
            match r1 with
            | [] => .incomplete
            | b2 :: r2 =>
              let c2 := b2.toNat
              if 0x80 ≤ c2 && c2 ≤ 0xBF then
                .ok (((c0 &&& 0x0F) <<< 12) ||| ((c1 &&& 0x3F) <<< 6) ||| (c2 &&& 0x3F)) 3 r2
              else .illegal
      else if 0xF0 ≤ c0 && c0 ≤ 0xF4 then
        match rest with
        | [] => .incomplete
        | b1 :: r1 =>
          let c1 := b1.toNat
          if !(0x80 ≤ c1 && c1 ≤ 0xBF) || (c0 == 0xF0 && c1 < 0x90) ||
             (c0 == 0xF4 && c1 ≥ 0x90) then .illegal
          else
            match r1 with
            | [] => .incomplete
            | b2 :: r2 =>
              let c2 := b2.toNat
              if !(0x80 ≤ c2 && c2 ≤ 0xBF) then .illegal
              else
                match r2 with
                | [] => .incomplete
                | b3 :: r3 =>
                  let c3 := b3.toNat
                  if 0x80 ≤ c3 && c3 ≤ 0xBF then
                    .ok (((c0 &&& 0x07) <<< 18) ||| ((c1 &&& 0x3F) <<< 12) |||
                         ((c2 &&& 0x3F) <<< 6) ||| (c3 &&& 0x3F)) 4 r3
                  else .illegal
      else .illegal
    | .utf16le | .utf16be =>
      let isLe := enc == .utf16le
      match rest with
      | [] => .incomplete
      | b1 :: r1 =>
        let u1 := decodeUtf16Unit isLe b0 b1
        if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
          match r1 with
          | [] | [_] => .incomplete
          | b2 :: b3 :: r2 =>
            let u2 := decodeUtf16Unit isLe b2 b3
            if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
              .ok (0x10000 + ((u1 - 0xD800) <<< 10) + (u2 - 0xDC00)) 4 r2
            else .illegal
        else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then .illegal
        else .ok u1 2 r1

private def encodeUtf16Unit (le : Bool) (u : Nat) : List UInt8 :=
  let lo := UInt8.ofNat (u &&& 0xFF)
  let hi := UInt8.ofNat ((u >>> 8) &&& 0xFF)
  if le then [lo, hi] else [hi, lo]

private def encodeOne (enc : IconvEnc) (cp : Nat) : Option (List UInt8) :=
  match enc with
  | .ascii => if cp < 0x80 then some [UInt8.ofNat cp] else none
  | .latin1 => if cp < 0x100 then some [UInt8.ofNat cp] else none
  | .cp1252 =>
    if cp < 0x80 || (0xA0 ≤ cp && cp < 0x100) then some [UInt8.ofNat cp]
    else (cp1252Table.find? (fun p => p.2 == cp)).map fun p => [p.1]
  | .utf8 =>
    if cp < 0x80 then some [UInt8.ofNat cp]
    else if cp < 0x800 then
      some [UInt8.ofNat (0xC0 ||| (cp >>> 6)), UInt8.ofNat (0x80 ||| (cp &&& 0x3F))]
    else if cp < 0x10000 then
      if 0xD800 ≤ cp && cp ≤ 0xDFFF then none
      else
        some [UInt8.ofNat (0xE0 ||| (cp >>> 12)),
              UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3F)),
              UInt8.ofNat (0x80 ||| (cp &&& 0x3F))]
    else if cp ≤ 0x10FFFF then
      some [UInt8.ofNat (0xF0 ||| (cp >>> 18)),
            UInt8.ofNat (0x80 ||| ((cp >>> 12) &&& 0x3F)),
            UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3F)),
            UInt8.ofNat (0x80 ||| (cp &&& 0x3F))]
    else none
  | .utf16le | .utf16be =>
    let isLe := enc == .utf16le
    if cp < 0x10000 then
      if 0xD800 ≤ cp && cp ≤ 0xDFFF then none
      else some (encodeUtf16Unit isLe cp)
    else if cp ≤ 0x10FFFF then
      let v := cp - 0x10000
      some (encodeUtf16Unit isLe (0xD800 + (v >>> 10)) ++
            encodeUtf16Unit isLe (0xDC00 + (v &&& 0x3FF)))
    else none

private def iconvLoop (fromEnc toEnc : IconvEnc) (ignoreErr : Bool) (outCap : Nat) :
    Nat → List UInt8 → Nat → Nat → List UInt8 → Nat × List UInt8 × Option Int
  | 0, _, inCons, _, outRev => (inCons, outRev.reverse, none)
  | fuel + 1, inp, inCons, outLen, outRev =>
    match decodeOne fromEnc inp with
    | .done => (inCons, outRev.reverse, none)
    | .incomplete => (inCons, outRev.reverse, some errnoEINVAL)
    | .illegal =>
      if ignoreErr then
        match inp with
        | _ :: rest => iconvLoop fromEnc toEnc ignoreErr outCap fuel rest (inCons + 1) outLen outRev
        | [] => (inCons, outRev.reverse, none)
      else (inCons, outRev.reverse, some errnoEILSEQ)
    | .ok cp step rest =>
      match encodeOne toEnc cp with
      | none =>
        if ignoreErr then
          iconvLoop fromEnc toEnc ignoreErr outCap fuel rest (inCons + step) outLen outRev
        else (inCons, outRev.reverse, some errnoEILSEQ)
      | some encBs =>
        if outLen + encBs.length ≤ outCap then
          iconvLoop fromEnc toEnc ignoreErr outCap fuel rest (inCons + step)
            (outLen + encBs.length) (encBs.reverse ++ outRev)
        else (inCons, outRev.reverse, some errnoE2BIG)

/-- `iconv_t iconv_open(const char *tocode, const char *fromcode)`: allocate a `.customHeap "iconv"`
handle for supported encodings (UTF-8, ASCII, ISO-8859-1/LATIN1, UTF-16LE, UTF-16BE, CP1252). -/
def iconvOpen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st, .ptr bf of_ sf] =>
    match cstrBytes m bt ot st false, cstrBytes m bf of_ sf false with
    | some toBs, some fromBs =>
      match parseIconvSpec toBs, parseIconvSpec fromBs with
      | some (toEnc, toIgn), some (fromEnc, fromIgn) =>
        match allocRawBlock o 0 8 (by decide) .rw (.customHeap "iconv")
                (List.replicate 8 (.byte 0)) m with
        | some (.ptr bid off sub, m') =>
          let ignByte : UInt8 := if toIgn || fromIgn then 1 else 0
          let os' := setExtBytes os s!"__iconv_{bid}"
            [iconvEncToByte fromEnc, iconvEncToByte toEnc, ignByte]
          .ok (.ptr bid off sub) m' os'
        | _ => .ok .null (setErrno m os errnoENOMEM) os
      | _, _ => .ok .null (setErrno m os errnoEINVAL) os
    | _, _ => .ub
  | _ => .ub

/-- `size_t iconv(iconv_t cd, char **inbuf, size_t *inbytesleft, char **outbuf, size_t *outbytesleft)`:
real byte transcoding updating all four caller pointers/counters in memory. -/
def iconv (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bcd ocd _, inbufPtr, inleftPtr, outbufPtr, outleftPtr] =>
    if ocd != 0 then .ub
    else
      match m.blocks bcd, getExtBytes os s!"__iconv_{bcd}" with
      | some blk, some [fB, tB, ignB] =>
        if blk.domain != .customHeap "iconv" then .ub
        else
          match iconvEncOfByte fB, iconvEncOfByte tB with
          | some fromEnc, some toEnc =>
            match inbufPtr with
            | .null => okU64 0 m os
            | .ptr biP oiP siP =>
              match readPtrAt m biP oiP siP with
              | some .null => okU64 0 m os
              | some (.ptr bIn oIn sIn) =>
                match inleftPtr, outbufPtr, outleftPtr with
                | .ptr biL oiL siL, .ptr boP ooP soP, .ptr boL ooL soL =>
                  match readLeU64 m biL oiL siL, readPtrAt m boP ooP soP,
                        readLeU64 m boL ooL soL with
                  | some inLeft, some (.ptr bOut oOut sOut), some outLeft =>
                    if inLeft == 0 then okU64 0 m os
                    else
                      let outOk :=
                        if outLeft > 0 then writableAt m (.ptr bOut oOut sOut) outLeft
                        else liveOrNull m (.ptr bOut oOut sOut)
                      if !outOk then .ub
                      else
                        match (m.readBytes bIn oIn sIn inLeft).bind allConcreteBytes with
                        | some inBs =>
                          let (inCons, outBs, err?) :=
                            iconvLoop fromEnc toEnc (ignB != 0) outLeft (inBs.length + 1) inBs 0 0 []
                          let updated? : Option Mem := do
                            let m1 ←
                              if outBs.isEmpty then some m
                              else m.writeBytes bOut oOut sOut (outBs.map MemByte.byte)
                            let m2 ← writePtrAt m1 biP oiP siP
                              (.ptr bIn (offAdd oIn (Int.ofNat inCons)) sIn)
                            let m3 ← m2.writeBytes biL oiL siL (leU64 (inLeft - inCons))
                            let m4 ← writePtrAt m3 boP ooP soP
                              (.ptr bOut (offAdd oOut (Int.ofNat outBs.length)) sOut)
                            m4.writeBytes boL ooL soL (leU64 (outLeft - outBs.length))
                          match updated? with
                          | some mFinal =>
                            match err? with
                            | some err =>
                              .ok (.int .u64 (BitVec.ofInt 64 (-1))) (setErrno mFinal os err) os
                            | none => okU64 0 mFinal os
                          | none => .ub
                        | none => .ub
                  | _, _, _ => .ub
                | _, _, _ => .ub
              | _ => .ub
            | _ => .ub
          | _, _ => .ub
      | _, _ => .ub
  | _ => .ub

/-- `int iconv_close(iconv_t cd)`. -/
def iconvClose (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bcd ocd _] =>
    if ocd != 0 then .ub
    else
      match m.freeInDomain bcd (.customHeap "iconv") with
      | some m' => okI32 0 m' (dropExtBytes os s!"__iconv_{bcd}")
      | none => .ub
  | _ => .ub

/-- `char *setlocale(int category, const char *locale)`. -/
def setlocale (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _cat, locVal] =>
    let locOk :=
      match locVal with
      | .null => true
      | .ptr bl ol sl => (cstrBytes m bl ol sl false).isSome
      | _ => false
    if !locOk then .ub
    else
      match getOrAllocRoStr o 0 "__loc_C" "C" m os with
      | some (ptr, m', os') => .ok ptr m' os'
      | none => .ok .null m os
  | _ => .ub

/-- `char *nl_langinfo(nl_item item)` with Linux x86-64 glibc `nl_item` values. -/
def nlLanginfo (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 item] =>
    let i := item.toInt
    let str : String :=
      if i == 14 then "UTF-8"                          -- CODESET
      else if i == 131112 then "%a %b %e %H:%M:%S %Y"  -- D_T_FMT
      else if i == 131113 then "%m/%d/%y"              -- D_FMT
      else if i == 131114 then "%H:%M:%S"              -- T_FMT
      else if i == 131115 then "%I:%M:%S %p"           -- T_FMT_AMPM
      else if i == 131110 then "AM"                    -- AM_STR
      else if i == 131111 then "PM"                    -- PM_STR
      else if i == 65536 then "."                      -- RADIXCHAR
      else if i == 65537 then ""                       -- THOUSEP
      else if 131072 ≤ i && i ≤ 131078 then wdayAbbrs[(i - 131072).toNat]?.getD ""
      else if 131079 ≤ i && i ≤ 131085 then wdayFulls[(i - 131079).toNat]?.getD ""
      else if 131086 ≤ i && i ≤ 131097 then monAbbrs[(i - 131086).toNat]?.getD ""
      else if 131098 ≤ i && i ≤ 131109 then monFulls[(i - 131098).toNat]?.getD ""
      else ""
    match getOrAllocRoStr o 0 s!"__nl_{i}" str m os with
    | some (ptr, m', os') => .ok ptr m' os'
    | none => .ub
  | _ => .ub

private def buildLocaleconv (o : Oracle) (m : Mem) (os : OSState) :
    Option (Val × Mem × OSState) := do
  let (dotPtr, m1, os1) ← getOrAllocRoStr o 0 "__lconv_dot" "." m os
  let (empPtr, m2, os2) ← getOrAllocRoStr o 1 "__lconv_emp" "" m1 os1
  let emp := encodePtrBytes empPtr
  let payload : List MemByte :=
    encodePtrBytes dotPtr ++ emp ++ emp ++ emp ++ emp ++ emp ++ emp ++ emp ++ emp ++ emp ++
    List.replicate 14 (.byte 127) ++ List.replicate 2 (.byte 0)
  let (lcPtr, m3) ← allocRawBlock o 2 8 (by decide) .rw .global payload m2
  return (lcPtr, m3, setExtVals os2 "__static_lconv" [lcPtr])

/-- `struct lconv *localeconv(void)`: return cached C-locale `struct lconv` (96 bytes on LP64). -/
def localeconv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    let cached? : Option Val :=
      match getExtVals os "__static_lconv" with
      | [.ptr bl ol sl] => if (m.blocks bl).isSome then some (.ptr bl ol sl) else none
      | _ => none
    match cached? with
    | some v => .ok v m os
    | none =>
      match buildLocaleconv o m os with
      | some (ptr, m', os') => .ok ptr m' os'
      | none => .ub
  | _ => .ub

/-- `char *gettext(const char *msgid)`: C-locale passthrough returning `msgid`. -/
def gettext (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b o s] =>
    match cstrBytes m b o s false with
    | some _ => .ok (.ptr b o s) m os
    | none => .ub
  | _ => .ub

/-- `char *dgettext(const char *domainname, const char *msgid)`: C-locale passthrough. -/
def dgettext (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [domVal, .ptr b o s] =>
    let domOk :=
      match domVal with
      | .null => true
      | .ptr bd od sd => (cstrBytes m bd od sd false).isSome
      | _ => false
    if !domOk then .ub
    else
      match cstrBytes m b o s false with
      | some _ => .ok (.ptr b o s) m os
      | none => .ub
  | _ => .ub

/-- `char *bindtextdomain(const char *domainname, const char *dirname)`. -/
def bindtextdomain (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bd od sd, dirVal] =>
    match cstrBytes m bd od sd false with
    | none => .ub
    | some _ =>
      match dirVal with
      | .null => .ok .null m os
      | .ptr bp op sp =>
        match cstrBytes m bp op sp false with
        | some _ => .ok (.ptr bp op sp) m os
        | none => .ub
      | _ => .ub
  | _ => .ub

private def dlUnsupportedMsg : List UInt8 :=
  stringToBytes "dlopen unsupported in static build"

/-- `void *dlopen(const char *filename, int flags)` (static-build stub returning `NULL`). -/
def dlopen (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [fnVal, .int .i32 _flags] =>
    let fnOk :=
      match fnVal with
      | .null => true
      | .ptr bf of_ sf => (cstrBytes m bf of_ sf false).isSome
      | _ => false
    if !fnOk then .ub
    else .ok .null m (setExtBytes os "__dlerror" dlUnsupportedMsg)
  | _ => .ub

/-- `void *dlsym(void *handle, const char *symbol)` (static-build stub returning `NULL`). -/
def dlsym (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [handleVal, .ptr bs os_ ss] =>
    if !liveOrNull m handleVal then .ub
    else
      match cstrBytes m bs os_ ss false with
      | some _ => .ok .null m (setExtBytes os "__dlerror" dlUnsupportedMsg)
      | none => .ub
  | _ => .ub

/-- `int dlclose(void *handle)`. -/
def dlclose (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [handleVal] => if liveOrNull m handleVal then okI32 0 m os else .ub
  | _ => .ub

/-- `int dladdr(const void *addr, Dl_info *info)`. -/
def dladdr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [addrVal, infoVal] =>
    let addrOk :=
      match addrVal with
      | .fnPtr _ _ => true
      | _ => liveOrNull m addrVal
    if addrOk && liveOrNull m infoVal then okI32 0 m os else .ub
  | _ => .ub

/-- `char *dlerror(void)`: pop and return the pending `dl*` error string, or `NULL`. -/
def dlerror (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    match getExtBytes os "__dlerror" with
    | none => .ok .null m os
    | some bs =>
      let os1 := dropExtBytes os "__dlerror"
      match getOrAllocRoStr o 0 s!"__dlerr_str_{bytesToString bs}" (bytesToString bs) m os1 with
      | some (ptr, m', os2) => .ok ptr m' os2
      | none => .ok .null m os1
  | _ => .ub

/-- `ZSTD_trace_Ctx ZSTD_trace_*_begin(...)`: return `0` (tracing disabled). -/
def zstdTraceBegin (_args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  okU64 0 m os

/-- `void ZSTD_trace_*_end(...)`: no-op tracing hook. -/
def zstdTraceEnd (_args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok .void m os

/-! #### IEEE-754 `<math.h>` Functions -/

private def floatUnary (f : Float → Float) (args : List Val) (m : Mem) (os : OSState) :
    ExtOutcome :=
  match args with
  | [.flt fv] => .ok (.flt (FloatVal.ofFloat fv.kind (f fv.toFloat))) m os
  | _ => .ub

/-- `double fabs(double x)`. -/
def fabs (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  floatUnary Float.abs args m os

/-- `double floor(double x)`. -/
def floor (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  floatUnary Float.floor args m os

/-- `double ceil(double x)`. -/
def ceil (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  floatUnary Float.ceil args m os

/-- `double sqrt(double x)`. -/
def sqrt (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  floatUnary Float.sqrt args m os

/-- `double pow(double x, double y)`. -/
def pow (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.flt a, .flt b] =>
    let k := if a.kind == .f32 && b.kind == .f32 then FloatKind.f32 else FloatKind.f64
    .ok (.flt (FloatVal.ofFloat k (Float.pow a.toFloat b.toFloat))) m os
  | _ => .ub

/-- `double exp(double x)`. -/
def exp (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  floatUnary Float.exp args m os

/-- `double log(double x)`. -/
def log (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  floatUnary Float.log args m os

/-- `double ldexp(double x, int exp)`: compute `x * 2^exp`. -/
def ldexp (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.flt fv, .int .i32 e] =>
    .ok (.flt (FloatVal.ofFloat fv.kind (Float.scaleB fv.toFloat e.toInt))) m os
  | _ => .ub

/-- `double frexp(double x, int *exp)`: split `x` into normalized significand and base-2 exponent. -/
def frexp (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.flt fv, .ptr be oe se] =>
    let x := fv.toFloat
    let (sig, e) : Float × Int :=
      if x == 0.0 || !x.isFinite then (x, 0) else x.frExp
    match m.writeBytes be oe se (leI32 e) with
    | some m' => .ok (.flt (FloatVal.ofFloat fv.kind sig)) m' os
    | none => .ub
  | _ => .ub

/-- `double modf(double x, double *iptr)`: split `x` into integral (`*iptr`) and fractional parts. -/
def modf (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.flt fv, .ptr bi oi si] =>
    let x := fv.toFloat
    let signNeg : Bool := ((x.toBits.toNat >>> 63) &&& 1) == 1
    let signedZero : Float := if signNeg then Float.ofBits ((1 : UInt64) <<< 63) else 0.0
    let (ipart, fpart) : Float × Float :=
      if x.isNaN then (x, x)
      else if x.isInf then (x, signedZero)
      else if x == 0.0 then (x, x)
      else
        let ip := if signNeg then x.ceil else x.floor
        let fp := if x == ip then signedZero else x - ip
        (ip, fp)
    let ipBytes : List MemByte :=
      match fv.kind with
      | .f64 => leU64 ipart.toBits.toNat
      | .f32 => leU32 ipart.toFloat32.toBits.toNat
    match m.writeBytes bi oi si ipBytes with
    | some m' => .ok (.flt (FloatVal.ofFloat fv.kind fpart)) m' os
    | none => .ub
  | _ => .ub

/-- `int isnan(double x)` / `__isnan`. -/
def isnan (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.flt fv] => okI32 (if fv.isNaN then 1 else 0) m os
  | _ => .ub

/-- `int isinf(double x)` / `__isinf` (returns `+1` for `+Inf`, `-1` for `-Inf`, `0` otherwise). -/
def isinf (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.flt fv] =>
    if fv.isInf then
      let neg :=
        match fv.kind with
        | .f32 => ((fv.bits.toNat >>> 31) &&& 1) == 1
        | .f64 => ((fv.bits.toNat >>> 63) &&& 1) == 1
      okI32 (if neg then -1 else 1) m os
    else okI32 0 m os
  | _ => .ub

end Libc
