import Libc.Common

/-!
# POSIX System, Clock, Environment, Random & Signal Syscall Model (`Libc.PosixSys`)

Thin executable model of kernel syscalls (`clock_gettime`, `nanosleep`, `getenv`/`setenv`/`unsetenv`,
`get*id`, `getpw*_r`, `sysconf`, `uname`, `getrlimit`/`setrlimit`, `getrandom`, `syscall`,
`sigsetjmp`, `sigaction`, `sigprocmask`, `kill`, `alarm`, `signalExt`).
User-space wrappers (`time`, `gettimeofday`, `getentropy`, `arc4random*`, `secure_getenv`, `putenv`,
`getpwuid`/`getpwnam`, `raise`, `__assert_fail`, `atexit`/`exit`, `sleep`/`usleep`, `sig*set`,
`pthread_*`, `iconv*`, `setlocale`/`gettext`/`dl*`, `<math.h>`) run via compiled `Musl`.
-/

namespace Libc

open Core Semantics

private def readBytesOrZero (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) (n : Nat) : Option (List UInt8) :=
  (m.readBytes b off sub n).map (·.map fun | .byte x => x | _ => 0)

/-! ### 1. Errno & Clock/Sleep Syscalls -/

/-- `int *__errno_location(void)`: return pointer to the thread-local 4-byte `errno` block. -/
def errnoLocation (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [] => .ok (.ptr os.errnoBlk 0 ⟨0, 4, by decide⟩) m os | _ => .ub

private def maxPosixSec : Int := 2 ^ 62
private def isMonotonicClock (clkId : Int) : Bool := clkId == 1 || clkId == 4 || clkId == 6 || clkId == 7

/-- `int clock_gettime(clockid_t clockid, struct timespec *tp)`.
Per POSIX.1-2008 / Linux LP64, `CLOCK_REALTIME` (`clockid == 0`) is mandatory and always succeeds
on a valid writable 16-byte `timespec *`; other clocks may fail with `EINVAL` under `o.fail`. -/
def clockGettime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 clkId, .ptr b off sub] =>
    if !writableAt m (.ptr b off sub) 16 then .ub
    else if o.fail && clkId.toInt != 0 then errI32 (oracleErrno o errnoEINVAL) m os
    else
      let defSec : Int := if o.num > 0 then min o.num maxPosixSec else 1700000000
      let sec0 : Int := max 0 (min (o.nums[0]?.getD defSec) maxPosixSec)
      let nsec0 : Int := max 0 (min (o.nums[1]?.getD 0) 999999999)
      let (sec, nsec, os') :=
        if isMonotonicClock clkId.toInt then
          let (pSec, pNsec) := match getExtVals os "__mono_clk" with
            | [.int .i64 sBv, .int .i64 nBv] => (max 0 (min sBv.toInt maxPosixSec), max 0 (min nBv.toInt 999999999))
            | _ => (0, 0)
          let (s', n') := if sec0 < pSec || (sec0 == pSec && nsec0 < pNsec) then (pSec, pNsec) else (sec0, nsec0)
          (s', n', setExtVals os "__mono_clk" [.int .i64 (BitVec.ofInt 64 s'), .int .i64 (BitVec.ofInt 64 n')])
        else (sec0, nsec0, os)
      match m.writeBytes b off sub (leI64 sec ++ leI64 nsec) with | some m' => okI32 0 m' os' | none => .ub
  | _ => .ub

/-- `int nanosleep(const struct timespec *req, struct timespec *rem)`. -/
def nanosleep (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr br or_ sr, remVal] =>
    let remOk := match remVal with | .null => true | _ => writableAt m remVal 16
    if !remOk then .ub
    else match readLeI64 m br or_ sr, readLeI64 m br (offAdd or_ 8) sr with
      | some sec, some nsec =>
        if sec < 0 || nsec < 0 || nsec ≥ 1000000000 then errI32 errnoEINVAL m os else okI32 0 m os
      | _, _ => .ub
  | _ => .ub

/-! ### 2. Environment, Process, User & System Info -/

private def cacheEnvVal (o : Oracle) (name : String) (valBs : List UInt8) (m : Mem) (os : OSState) :
    Option (Val × Mem × OSState) :=
  (allocCstrBlock o 0 .ro .global valBs m).map fun (ptr, m') =>
    (ptr, m', setExtVals (setExtBytes os s!"__env_{name}" valBs) s!"__env_ptr_{name}" [ptr])

/-- `char *getenv(const char *name)`. -/
def getenv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn] =>
    match cstrBytes m bn on sn false with
    | none => .ub
    | some nameBs =>
      let name := bytesToString nameBs
      match getExtBytes os s!"__env_{name}" with
      | some [0] => .ok .null m os
      | some bs =>
        match getExtVals os s!"__env_ptr_{name}" with
        | [.ptr pb po ps] =>
          if cstrBytes m pb po ps false == some bs then .ok (.ptr pb po ps) m os
          else match cacheEnvVal o name bs m os with | some (p, m', os') => .ok p m' os' | none => .ok .null m os
        | _ => match cacheEnvVal o name bs m os with | some (p, m', os') => .ok p m' os' | none => .ok .null m os
      | none =>
        if o.fail || (o.bytes.isEmpty && o.num == 0) then .ok .null m os
        else match cacheEnvVal o name (o.bytes.takeWhile (· != 0)) m os with
          | some (p, m', os') => .ok p m' os' | none => .ok .null m os
  | _ => .ub

/-- `int setenv(const char *name, const char *value, int overwrite)`. -/
def setenv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null, .ptr bv ov sv, .int .i32 _] =>
    if (cstrBytes m bv ov sv false).isSome then errI32 errnoEINVAL m os else .ub
  | [.ptr bn on sn, .ptr bv ov sv, .int .i32 overwrite] =>
    match cstrBytes m bn on sn false, cstrBytes m bv ov sv false with
    | some nameBs, some valBs =>
      if nameBs.isEmpty || nameBs.contains 61 then errI32 errnoEINVAL m os
      else
        let name := bytesToString nameBs
        let alreadySet := match getExtBytes os s!"__env_{name}" with | some [0] | none => false | some _ => true
        if alreadySet && overwrite.toInt == 0 then okI32 0 m os
        else match cacheEnvVal o name valBs m os with | some (_, m', os') => okI32 0 m' os' | none => errI32 errnoENOMEM m os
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
        okI32 0 m (dropExtVals (setExtBytes os s!"__env_{name}" [0]) s!"__env_ptr_{name}")
    | none => .ub
  | _ => .ub

/-- `getpid`/`getppid` (`i32`) and `getuid`/`geteuid`/`getgid`/`getegid` (`u32`). -/
def getPosixId (signed : Bool) (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => if signed then okI32 (if o.num > 0 then o.num else 1000) m os
          else okU32 (if o.num > 0 then o.num.toNat else 1000) m os
  | _ => .ub

private def fillPasswdR (o : Oracle) (defName : List UInt8) (defUid : Nat)
    (bp : BlockId) (op : Int64) (sp : SubObj) (bufVal : Val) (buflen : Nat)
    (br : BlockId) (or_ : Int64) (sr : SubObj) (m : Mem) (os : OSState) : ExtOutcome :=
  let bufOk := if buflen > 0 then writableAt m bufVal buflen else liveOrNull m bufVal
  if !writableAt m (.ptr bp op sp) 48 || !writableAt m (.ptr br or_ sr) 8 || !bufOk then .ub
  else if o.fail then
    match writePtrAt m br or_ sr .null with | some m' => okI32 0 m' os | none => .ub
  else
    let clean (bs : List UInt8) := bs.takeWhile (· != 0)
    let sName := clean (o.bytesList[0]?.getD defName)
    let sPasswd := clean (o.bytesList[1]?.getD (stringToBytes "x"))
    let sGecos := clean (o.bytesList[2]?.getD [])
    let sDir := clean (o.bytesList[3]?.getD (stringToBytes "/home/user"))
    let sShell := clean (o.bytesList[4]?.getD (stringToBytes "/bin/sh"))
    let uid : Nat := match o.nums[0]? with | some u => if u ≥ 0 then u.toNat else defUid | none => defUid
    let gid : Nat := match o.nums[1]? with | some g => if g ≥ 0 then g.toNat else 1000 | none => 1000
    let o1 := sName.length + 1; let o2 := o1 + sPasswd.length + 1
    let o3 := o2 + sGecos.length + 1; let o4 := o3 + sDir.length + 1
    if buflen < o4 + sShell.length + 1 then
      match writePtrAt m br or_ sr .null with | some m' => okI32 errnoERANGE m' os | none => .ub
    else match bufVal with
      | .ptr bb ob sb =>
        let flat := (sName ++ [0] ++ sPasswd ++ [0] ++ sGecos ++ [0] ++ sDir ++ [0] ++ sShell ++ [0]).map MemByte.byte
        let mkP (d : Nat) := Val.ptr bb (offAdd ob (Int.ofNat d)) sb
        let pwdBs := encodeValPtr (mkP 0) ++ encodeValPtr (mkP o1) ++ leU32 uid ++ leU32 gid ++
          encodeValPtr (mkP o2) ++ encodeValPtr (mkP o3) ++ encodeValPtr (mkP o4)
        match (m.writeBytes bb ob sb flat).bind (·.writeBytes bp op sp pwdBs) |>.bind (writePtrAt · br or_ sr (.ptr bp op sp)) with
        | some m' => okI32 0 m' os | none => .ub
      | _ => .ub

/-- `int getpwuid_r(uid_t uid, struct passwd *pwd, char *buf, size_t buflen, struct passwd **result)`. -/
def getpwuidR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [uidVal, .ptr bp op sp, bufVal, .int .u64 buflen, .ptr br or_ sr] =>
    match argAsInt? uidVal with
    | some u => fillPasswdR o (stringToBytes "user") u.toNat bp op sp bufVal buflen.toNat br or_ sr m os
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
    let val? : Option Int := match name.toInt with
      | 30 => some 4096 | 84 | 83 => some 1 | 4 | 70 | 69 | 60 => some 1024 | 2 => some 100
      | 180 => some 64 | 0 => some 2097152 | 1 => some 4096 | 3 => some 65536 | 5 => some 16
      | 29 => some 200809 | _ => if o.num > 0 then some o.num else none
    match val? with | some v => okI64 v m os | none => errI64 errnoEINVAL m os
  | _ => .ub

/-- `int uname(struct utsname *buf)` (390 bytes = 6 × 65-byte NUL-terminated fields). -/
def uname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bu ou su] =>
    if !writableAt m (.ptr bu ou su) 390 then .ub
    else if o.fail then errI32 (oracleErrno o errnoEFAULT) m os
    else
      let pad65 (s : String) := let bs := (stringToBytes s).take 64; (bs ++ List.replicate (65 - bs.length) 0).map MemByte.byte
      let payload := if o.bytes.length == 390 then o.bytes.map MemByte.byte
        else ["Linux", "localhost", "6.6.0", "#1", "x86_64", "(none)"].flatMap pad65
      match m.writeBytes bu ou su payload with | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

/-- `int getrlimit(int resource, struct rlimit *rlim)`. -/
def getrlimit (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [resVal, .ptr br or_ sr] =>
    if (argAsInt? resVal).isNone || !writableAt m (.ptr br or_ sr) 16 then .ub
    else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os
    else
      let cur := (BitVec.ofInt 64 (o.nums[0]?.getD 1024)).toNat
      let mx := (BitVec.ofInt 64 (o.nums[1]?.getD 4096)).toNat
      match m.writeBytes br or_ sr (leU64 cur ++ leU64 mx) with | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

/-- `int setrlimit(int resource, const struct rlimit *rlim)`. -/
def setrlimit (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [resVal, .ptr br or_ sr] =>
    match argAsInt? resVal, readLeU64 m br or_ sr, readLeU64 m br (offAdd or_ 8) sr with
    | some _, some cur, some mx =>
      if cur > mx then errI32 errnoEINVAL m os
      else if o.fail then errI32 (oracleErrno o errnoEPERM) m os else okI32 0 m os
    | _, _, _ => .ub
  | _ => .ub

/-! ### 3. Kernel Randomness & `syscall` -/

private def fillRandomBytes (o : Oracle) (n : Nat) (os : OSState) : List UInt8 × OSState :=
  let fromOracle := o.bytes.take n
  if fromOracle.length ≥ n then (fromOracle, os)
  else
    let seed0 : UInt64 := match getExtVals os "__prng" with
      | [.int .u64 s] => if s.toNat == 0 then 0x9E3779B97F4A7C15 else UInt64.ofNat s.toNat
      | _ => 0x9E3779B97F4A7C15
    let mixed := seed0 ^^^ UInt64.ofNat (BitVec.ofInt 64 o.num).toNat
    let rec gen : Nat → UInt64 → List UInt8 → List UInt8 × UInt64
      | 0, s, acc => (acc.reverse, s)
      | k + 1, s, acc =>
        let s1 := s ^^^ (s <<< 13); let s2 := s1 ^^^ (s1 >>> 7); let s' := s2 ^^^ (s2 <<< 17)
        gen k s' (UInt8.ofNat (s'.toNat &&& 0xFF) :: acc)
    let (extra, s') := gen (n - fromOracle.length) (if mixed == 0 then 0x9E3779B97F4A7C15 else mixed) []
    (fromOracle ++ extra, setExtVals os "__prng" [.int .u64 (BitVec.ofNat 64 s'.toNat)])

/-- `ssize_t getrandom(void *buf, size_t buflen, unsigned int flags)`. -/
def getrandom (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, lenVal, flagsVal] =>
    match argAsInt? lenVal, argAsInt? flagsVal with
    | some lenI, some _ =>
      if lenI < 0 then .ub
      else if lenI == 0 then
        if !liveOrNull m bufVal then .ub else if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os else okI64 0 m os
      else match bufVal with
        | .ptr bb ob sb =>
          let n := lenI.toNat
          if !writableAt m bufVal n then .ub
          else if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os
          else
            let (bs, os') := fillRandomBytes o n os
            match m.writeBytes bb ob sb (bs.map MemByte.byte) with | some m' => okI64 (Int.ofNat n) m' os' | none => .ub
        | _ => .ub
    | _, _ => .ub
  | _ => .ub

/-- `long syscall(long number, ...)` (`SYS_getrandom = 318`, `SYS_gettid = 186`). -/
def linuxSyscall (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | numVal :: rest =>
    match argAsInt? numVal with
    | some 318 => getrandom o rest m os
    | some 186 => okI64 (if o.num > 0 then o.num else 1000) m os
    | some _ => errI64 errnoENOSYS m os
    | none => .ub
  | [] => .ub

/-! ### 4. Signals & `sigsetjmp` -/

/-- Direct-call POSIX `__sigsetjmp(env, savemask)` / `setjmp(env)` / `_setjmp(env)`. -/
def sigsetjmp (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b off sub, .int .i32 savemask] =>
    if !writableAt m (.ptr b off sub) 200 then .ub
    else match m.writeBytes b off sub (List.replicate 64 (.byte 0) ++ leI32 savemask.toInt ++ List.replicate 132 (.byte 0)) with
      | some m' => okI32 0 m' os | none => .ub
  | [.ptr b off sub] =>
    if !writableAt m (.ptr b off sub) 200 then .ub
    else match m.writeBytes b off sub (List.replicate 200 (.byte 0)) with | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

/-- `sa_flags` the delivery rule does not model: `SA_SIGINFO`, `SA_ONSTACK`, `SA_NODEFER`, `SA_RESETHAND`. -/
private def unmodelledSaFlags : Nat := 0x4 ||| 0x08000000 ||| 0x40000000 ||| 0x80000000

/-- `int sigaction(int signum, const struct sigaction *act, struct sigaction *oldact)`. A non-null `act`
sets the handler table (`setSigHandler`). Its `sa_handler` must hold a pointer value, and installing
a function is UB unless `sa_flags` is initialised and has no unmodelled flag. -/
def sigaction (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 signum, actVal, oldactVal] =>
    let actOk := match actVal with | .null => true | _ => readableAt m actVal 152
    let oldOk := match oldactVal with | .null => true | _ => writableAt m oldactVal 152
    let s := signum.toInt
    if !actOk || !oldOk then .ub
    else if s < 1 || s > 64 || (actVal != .null && (s == 9 || s == 19)) then errI32 errnoEINVAL m os
    else
      let (maskKey, fnKey) := (s!"__sigact_mask_{s}", s!"__sigact_fn_{s}")
      let newData? : Option (Option (Val × Val × List UInt8)) := match actVal with
        | .null => some none
        | .ptr ba oa sa =>
          match readPtrAt m ba oa sa, readBytesOrZero m ba (offAdd oa 8) sa 128, readBytesOrZero m ba (offAdd oa 136) sa 4 with
          | some h, some maskBs, some flBs =>
            let flagsOk := match h with
              | .fnPtr sym _ => sym.tu? == some "__posix__" ||
                (readLeU32 m ba (offAdd oa 136) sa).any (· &&& unmodelledSaFlags == 0)
              | _ => true
            if flagsOk then some (some (h, (readPtrAt m ba (offAdd oa 144) sa).getD .null, maskBs ++ flBs)) else none
          | _, _, _ => none
        | _ => none
      let m1? : Option Mem := match oldactVal with
        | .null => some m
        | .ptr bo oo so =>
          let (oldH, oldR) := match getExtVals os fnKey with | [h, r] => (h, r) | _ => (.null, .null)
          let oldMF := ((getExtBytes os maskKey).getD (List.replicate 132 0)).take 132
          let pad := oldMF ++ List.replicate (132 - oldMF.length) 0
          m.writeBytes bo oo so (encodeValPtr oldH ++ pad.map MemByte.byte ++ List.replicate 4 (.byte 0) ++ encodeValPtr oldR)
        | _ => none
      match newData?, m1? with
      | some newOpt, some m1 =>
        let os1 := match newOpt with
          | none => os
          | some (h, r, mf) => setSigHandler (setExtVals (setExtBytes os maskKey mf) fnKey [h, r]) s h
        okI32 0 m1 os1
      | _, _ => .ub
  | _ => .ub

/-- `int sigprocmask(int how, const sigset_t *set, sigset_t *oldset)`. -/
def sigprocmask (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 how, setVal, oldsetVal] =>
    let setOk := match setVal with | .null => true | _ => readableAt m setVal 128
    let oldOk := match oldsetVal with | .null => true | _ => writableAt m oldsetVal 128
    let h := how.toInt
    if !setOk || !oldOk then .ub
    else if setVal != .null && h != 0 && h != 1 && h != 2 then errI32 errnoEINVAL m os
    else
      let curMask := (getExtBytes os "__sigmask").getD (List.replicate 128 0)
      let newBs? : Option (Option (List UInt8)) := match setVal with
        | .null => some none | .ptr bs os_ ss => (readBytesOrZero m bs os_ ss 128).map some | _ => none
      let m1? : Option Mem := match oldsetVal with
        | .null => some m | .ptr bo oo so => m.writeBytes bo oo so (curMask.map MemByte.byte) | _ => none
      match newBs?, m1? with
      | some newOpt, some m1 =>
        let os1 := match newOpt with
          | none => os
          | some nbs =>
            let upd := if h == 0 then List.zipWith (· ||| ·) curMask nbs
              else if h == 1 then List.zipWith (fun a b => UInt8.ofNat (a.toNat &&& (0xFF - b.toNat))) curMask nbs
              else nbs
            setExtBytes os "__sigmask" upd
        okI32 0 m1 os1
      | _, _ => .ub
  | _ => .ub

/-- `int kill(pid_t pid, int sig)`: validates `sig` and sends nothing. A signal the process sends to
itself needs no rule here: `Semantics.step` already delivers any signal before any step. -/
def kill (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 sig] => if sig.toInt < 0 || sig.toInt > 64 then errI32 errnoEINVAL m os else okI32 0 m os
  | _ => .ub

/-- `unsigned int alarm(unsigned int seconds)`: the seconds left of a previous alarm are not tracked,
so the result is the environment's choice. It arms nothing: `SIGALRM` may be delivered at any step. -/
def alarm (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .u32 _] => okU32 (min o.num.toNat (2 ^ 32 - 1)) m os | _ => .ub

/-- Precondition check, total transition, and entry point for `signalExt`: `signal(signum, handler)`
returns the previously recorded disposition and sets the handler table (`setSigHandler`). -/
def signalExtOk (args : List Val) : Bool :=
  let sigTy : CTy := .fnPtr .void [.int .i32] false
  match args with | [.int .i32 _, .null] => true | [.int .i32 _, .fnPtr _ sig] => sig.unqual == sigTy | _ => false

def signalExtRun (args : List Val) (m : Mem) (os : OSState) : Val × Mem × OSState :=
  let sigErr : Val := .fnPtr ⟨some "__posix__", "SIG_ERR"⟩ (.fnPtr .void [.int .i32] false)
  match args with
  | [.int .i32 signum, handler] =>
    let s := signum.toInt
    if s < 1 || s > 64 || s == 9 || s == 19 then (sigErr, setErrno m os errnoEINVAL, os)
    else
      let key := s!"__sig_h_{s}"
      ((getExtVals os key).headD .null, m, setSigHandler (setExtVals os key [handler]) s handler)
  | _ => (sigErr, m, os)

def signalExt (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  if signalExtOk args then let r := signalExtRun args m os; .ok r.1 r.2.1 r.2.2 else .ub

end Libc
