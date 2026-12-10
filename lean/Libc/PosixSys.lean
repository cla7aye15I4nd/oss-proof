import Libc.Common

/-!
# POSIX System, Clock, Environment, Random & Signal Model (`Libc.PosixSys`)

Executable model of system clock/nanosleep syscalls, environment, user/passwd lookup, kernel
randomness (`getrandom`/`getentropy`/`arc4random*`), lifecycle (`atexit`/`quick_exit`), and
signal management. Calendar time, `rand`/`random`, `nl_langinfo`, `localeconv`, `sleep`/`usleep`,
`sigemptyset`/`sigaddset`, single-threaded `pthread_*`, `iconv*`, `setlocale`/`gettext`/`dl*`,
and IEEE-754 `<math.h>` run via compiled `Musl`.
-/

namespace Libc

open Core Semantics

/-! ### Internal Constants & Helpers -/

private def okI32 (v : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i32 (BitVec.ofInt 32 v)) m os

private def okU32 (v : Nat) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .u32 (BitVec.ofNat 32 v)) m os

private def okI64 (v : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i64 (BitVec.ofInt 64 v)) m os

private def errI32 (err : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os err) os

private def errI64 (err : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os err) os

private def offAdd (off : Int64) (d : Int) : Int64 :=
  Int64.ofInt (off.toInt + d)

private def encodePtrBytes : Val → List MemByte
  | .null => Mem.encodeNull
  | .ptr b o s => Mem.encodePtr b o s
  | .fnPtr sym sig => Mem.encodeFnPtr sym sig
  | _ => Mem.encodeNull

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

end Libc
