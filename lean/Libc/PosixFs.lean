import Libc.PosixFd

/-!
# POSIX File-Descriptor, Filesystem, Directory, TTY & Event Syscall Model (`Libc.PosixFs`)

Thin executable model of Linux x86-64 fd/filesystem syscalls (`write`, `pread`, `pwrite`, `lseek`,
`ftruncate`, `fsync`, `flock`, `sync`, `dup`, `dup2`, `pipe2`, `fcntlExt`, `ioctl`, `fsetxattr`,
`stat`/`lstat`/`fstat`, `access`/`faccessat`, `chmod`/`fchmod`, `unlink`, `rmdir`, `chdir`, `mkdir`,
`link`, `rename`, `getcwd`, `realpath`, `readlink`, `utime`, `utimes`, `futimens`, `umask`,
`opendir`/`readdir`/`closedir`, `isatty`/`tcgetattr`/`tcsetattr`, `eventfd`, `inotify_*`).
(`pipe` and `mkstemp` run via compiled `Musl`.)
-/

namespace Libc

open Core Semantics

private def linuxSizeofStat : Nat := 144
private def linuxSizeofTermios : Nat := 60
private def linuxSizeofDirent : Nat := 280
private def linuxAtFdcwd : Int := -100
private def maxSsizeT : Nat := 2 ^ 63 - 1

private def freshFdMin (os : OSState) (used : List Int32) (minFd : Int) (hint? : Option Int) : Int32 :=
  let taken (d : Int32) := os.openFds.contains d || used.contains d
  let fallback := ((List.range 1024).map fun (i : Nat) => Int32.ofInt (minFd + (i : Int))).find?
    (fun d => decide (0 ≤ d.toInt) && !taken d) |>.getD (-1)
  match hint? with
  | some h => let d := Int32.ofInt h; if decide (minFd ≤ d.toInt) && decide (0 ≤ d.toInt) && !taken d then d else fallback
  | none => fallback

private def allocFreshFd (o : Oracle) (defErr : Int) (m : Mem) (os : OSState) : ExtOutcome :=
  if o.fail then errI32 (oracleErrno o defErr) m os
  else
    let fd := openResult o os
    if fd.toInt < 0 then errI32 (oracleErrno o defErr) m os
    else okI32 fd.toInt m { os with openFds := fd :: os.openFds }

private def cstrOk (m : Mem) : Val → Bool
  | .ptr b off sub => (cstrBytes m b off sub false).isSome
  | _ => false

private def optReadableAt (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with | .null => true | .ptr _ _ _ => readableAt m v n | _ => false

private def readOutBuf (m : Mem) (bufVal : Val) (cnt : Nat) : Option (List UInt8) :=
  if cnt == 0 then if liveOrNull m bufVal then some [] else none
  else match bufVal with | .ptr b off sub => (m.readBytes b off sub cnt).bind (memBytesConcrete m) | _ => none

private def writeStatBuf (o : Oracle) (bufVal : Val) (m : Mem) (os : OSState) (defErr : Int) : ExtOutcome :=
  match bufVal with
  | .ptr b off sub =>
    if !writableAt m bufVal linuxSizeofStat then .ub
    else if o.fail then errI32 (oracleErrno o defErr) m os
    else
      let raw := o.bytes.take linuxSizeofStat
      let padded0 := raw ++ List.replicate (linuxSizeofStat - raw.length) 0
      -- Clear sign bit of `st_size` (Linux x86-64 `struct stat` offset 48..55) so `st_size ≥ 0`.
      let padded := padded0.set 55 (padded0.getD 55 0 &&& 0x7f)
      match m.writeBytes b off sub (padded.map MemByte.byte) with | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

/-! ### 1. File-Descriptor I/O & Control -/

/-- `write(fd, buf, cnt)` (`1` → `stdoutBuf`, `2` → `stderrBuf`). -/
def write (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 cnt] =>
    match readOutBuf m bufVal cnt.toNat with
    | none => .ub
    | some data =>
      if !isOpenFd os fd then errI64 errnoEBADF m os
      else if o.fail then errI64 (oracleErrno o errnoEIO) m os
      else if fd.toInt == 1 then okI64 (min data.length maxSsizeT) m (appendStdout os data)
      else if fd.toInt == 2 then okI64 (min data.length maxSsizeT) m (appendStderr os data)
      else okI64 (min (if o.num > 0 then min data.length o.num.toNat else data.length) maxSsizeT) m os
  | _ => .ub

/-- `pread(fd, buf, cnt, off)` and `pwrite(fd, buf, cnt, off)`. -/
def pread (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 cnt, .int .i64 off] =>
    let n := cnt.toNat
    if !(if n == 0 then liveOrNull m bufVal else writableAt m bufVal n) then .ub
    else if !isOpenFd os fd then errI64 errnoEBADF m os
    else if off.toInt < 0 then errI64 errnoEINVAL m os
    else if o.fail then errI64 (oracleErrno o errnoEIO) m os
    else if n == 0 then okI64 0 m os
    else match bufVal with
      | .ptr b bo sub =>
        let chunk := o.bytes.take (min n maxSsizeT)
        if chunk.isEmpty then okI64 0 m os
        else match m.writeBytes b bo sub (chunk.map MemByte.byte) with | some m' => okI64 chunk.length m' os | none => .ub
      | _ => .ub
  | _ => .ub

def pwrite (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 cnt, .int .i64 off] =>
    match readOutBuf m bufVal cnt.toNat with
    | none => .ub
    | some data =>
      if !isOpenFd os fd then errI64 errnoEBADF m os
      else if off.toInt < 0 then errI64 errnoEINVAL m os
      else if o.fail then errI64 (oracleErrno o errnoEIO) m os
      else okI64 (min (if o.num > 0 then min data.length o.num.toNat else data.length) maxSsizeT) m os
  | _ => .ub

/-- `lseek` / `lseek64`. -/
def lseek (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i64 offset, .int .i32 whence] =>
    let w := whence.toInt
    if !isOpenFd os fd then errI64 errnoEBADF m os
    else if w != 0 && w != 1 && w != 2 then errI64 errnoEINVAL m os
    else if o.fail then errI64 (oracleErrno o errnoESPIPE) m os
    else if w == 0 && offset.toInt < 0 then errI64 errnoEINVAL m os
    else
      let res0 := if o.num > 0 then o.num else if w == 0 then offset.toInt else max 0 o.num
      okI64 (max 0 (min res0 (2 ^ 62))) m os
  | _ => .ub

/-- `ftruncate` / `ftruncate64`, `fsync`, `flock`, `sync`, `dup`, `dup2`, `pipe2`. -/
def ftruncate (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i64 len] =>
    if !isOpenFd os fd then errI32 errnoEBADF m os
    else if len.toInt < 0 then errI32 errnoEINVAL m os
    else if o.fail then errI32 (oracleErrno o errnoEIO) m os else okI32 0 m os
  | _ => .ub

def fsync (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd] =>
    if !isOpenFd os fd then errI32 errnoEBADF m os else if o.fail then errI32 (oracleErrno o errnoEIO) m os else okI32 0 m os
  | _ => .ub

def flock (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _] =>
    if !isOpenFd os fd then errI32 errnoEBADF m os else if o.fail then errI32 (oracleErrno o errnoEAGAIN) m os else okI32 0 m os
  | _ => .ub

def sync (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [] => .ok .void m os | _ => .ub

def dup (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 oldfd] => if !isOpenFd os oldfd then errI32 errnoEBADF m os else allocFreshFd o errnoEMFILE m os
  | _ => .ub

def dup2 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 oldfd, .int .i32 newfd] =>
    if !isOpenFd os oldfd || newfd.toInt < 0 then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoEBADF) m os
    else
      let nfd32 := Int32.ofInt newfd.toInt
      let fds' := if os.openFds.contains nfd32 then os.openFds else nfd32 :: os.openFds
      .ok (.int .i32 newfd) m { os with openFds := fds' }
  | _ => .ub

def pipe2 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bf of_ sf, .int .i32 _] =>
    if !writableAt m (.ptr bf of_ sf) 8 then .ub
    else if o.fail then errI32 (oracleErrno o errnoEMFILE) m os
    else
      let fd0 := freshFdMin os [] 3 o.nums[0]?
      let fd1 := freshFdMin os [fd0] 3 o.nums[1]?
      if fd0.toInt < 0 ∨ fd1.toInt < 0 then errI32 errnoEMFILE m os
      else match m.writeBytes bf of_ sf (leI32 fd0.toInt ++ leI32 fd1.toInt) with
        | some m' => okI32 0 m' { os with openFds := fd1 :: fd0 :: os.openFds } | none => .ub
  | _ => .ub

/-- Precondition check, total transition, and entry point for `fcntlExt`. -/
def fcntlExtOk (args : List Val) (m : Mem) (os : OSState) : Bool :=
  match args with
  | .int .i32 fd :: .int .i32 cmd :: rest =>
    if !isOpenFd os fd then true
    else
      let c := cmd.toInt
      if c == 0 || c == 1030 || c == 2 || c == 4 then (rest.head?.bind argAsInt?).isSome
      else if c == 5 || c == 6 || c == 7 then
        match rest with | p :: _ => if c == 5 then writableAt m p 32 else readableAt m p 32 | [] => false
      else true
  | _ => false

def fcntlExtRun (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : Val × Mem × OSState :=
  let fail (e : Int) := (Val.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os e, os)
  match args with
  | .int .i32 fd :: .int .i32 cmd :: rest =>
    if !isOpenFd os fd then fail errnoEBADF
    else match cmd.toInt with
      | 0 | 1030 =>
        let minFd := (rest.head?.bind argAsInt?).getD 0
        if minFd < 0 then fail errnoEINVAL
        else if o.fail then fail (oracleErrno o errnoEMFILE)
        else
          let nfd := freshFdMin os [] minFd (if o.num ≥ minFd then some o.num else none)
          if nfd.toInt < 0 then fail errnoEMFILE
          else (.int .i32 (BitVec.ofInt 32 nfd.toInt), m, { os with openFds := nfd :: os.openFds })
      | 1 | 3 => if o.fail then fail (oracleErrno o errnoEBADF) else (.int .i32 (BitVec.ofInt 32 (max 0 o.num)), m, os)
      | 2 | 4 => if o.fail then fail (oracleErrno o errnoEINVAL) else (.int .i32 0, m, os)
      | 5 | 6 | 7 => if o.fail then fail (oracleErrno o errnoEAGAIN) else (.int .i32 0, m, os)
      | _ => if o.fail then fail (oracleErrno o errnoEINVAL) else (.int .i32 (BitVec.ofInt 32 o.num), m, os)
  | _ => (.int .i32 (BitVec.ofInt 32 (-1)), m, os)

def fcntlExt (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  if fcntlExtOk args m os then let r := fcntlExtRun o args m os; .ok r.1 r.2.1 r.2.2 else .ub

/-- `ioctl(fd, req, ...)` and `fsetxattr(fd, name, val, size, flags)`. -/
def ioctl (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .int .i32 fd :: reqVal :: rest =>
    if (argAsInt? reqVal).isNone then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoENOTTY) m os
    else match rest with
      | .ptr b off sub :: _ =>
        if !o.bytes.isEmpty then
          if !writableAt m (.ptr b off sub) o.bytes.length then .ub
          else match m.writeBytes b off sub (o.bytes.map MemByte.byte) with | some m' => okI32 o.num m' os | none => .ub
        else if !liveOrNull m (.ptr b off sub) then .ub else okI32 o.num m os
      | _ => okI32 o.num m os
  | _ => .ub

def fsetxattr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, nameVal, valPtr, .int .u64 size, .int .i32 _] =>
    let valOk := if size.toNat == 0 then liveOrNull m valPtr else readableAt m valPtr size.toNat
    if !(cstrOk m nameVal && valOk) then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoENOSYS) m os else okI32 0 m os
  | _ => .ub

/-! ### 2. Filesystem Metadata, Path Ops & Symlinks -/

def stat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [pathVal, bufVal] => if cstrOk m pathVal then writeStatBuf o bufVal m os errnoENOENT else .ub | _ => .ub

def lstat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := stat o args m os

def fstat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal] =>
    if !writableAt m bufVal linuxSizeofStat then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os else writeStatBuf o bufVal m os errnoEBADF
  | _ => .ub

private def pathSimpleOp (o : Oracle) (defErr : Int) (ok : Bool) (m : Mem) (os : OSState) : ExtOutcome :=
  if !ok then .ub else if o.fail then errI32 (oracleErrno o defErr) m os else okI32 0 m os

def access (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p, .int .i32 _] => pathSimpleOp o errnoENOENT (cstrOk m p) m os | _ => .ub

def faccessat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 dirfd, .ptr bp op sp, .int .i32 _, .int .i32 _] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some pathBs =>
      if !(dirfd.toInt == linuxAtFdcwd || isOpenFd os dirfd || pathBs.head? == some 47) then errI32 errnoEBADF m os
      else if o.fail then errI32 (oracleErrno o errnoENOENT) m os else okI32 0 m os
  | _ => .ub

def chmod (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p, mv] => pathSimpleOp o errnoENOENT (cstrOk m p && (argAsInt? mv).isSome) m os | _ => .ub

def fchmod (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, mv] =>
    if (argAsInt? mv).isNone then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoEPERM) m os else okI32 0 m os
  | _ => .ub

def unlink (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p] => pathSimpleOp o errnoENOENT (cstrOk m p) m os | _ => .ub
def rmdir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := unlink o args m os
def chdir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := unlink o args m os

def mkdir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p, mv] => pathSimpleOp o errnoEEXIST (cstrOk m p && (argAsInt? mv).isSome) m os | _ => .ub

def link (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p1, p2] => pathSimpleOp o errnoENOENT (cstrOk m p1 && cstrOk m p2) m os | _ => .ub
def rename (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := link o args m os

def utime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p, tv] => pathSimpleOp o errnoENOENT (cstrOk m p && optReadableAt m tv 16) m os | _ => .ub

def utimes (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [p, tv] => pathSimpleOp o errnoENOENT (cstrOk m p && optReadableAt m tv 32) m os | _ => .ub

def futimens (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, tv] =>
    if !optReadableAt m tv 32 then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoEPERM) m os else okI32 0 m os
  | _ => .ub

def getcwd (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, .int .u64 size] =>
    let pathBs := if o.bytes.isEmpty then [47] else o.bytes
    let need := pathBs.length + 1
    match bufVal with
    | .null =>
      if o.fail then .ok .null (setErrno m os (oracleErrno o errnoENOMEM)) os
      else if size.toNat != 0 && size.toNat < need then .ok .null (setErrno m os errnoERANGE) os
      else
        let allocSz := if size.toNat == 0 then need else size.toNat
        let initBs := (pathBs ++ [0]).map MemByte.byte ++ List.replicate (allocSz - need) (.byte 0)
        match allocRawBlock o 0 16 (by decide) .rw .libcHeap initBs m with
        | some (ptr, m') => .ok ptr m' os | none => .ok .null (setErrno m os errnoENOMEM) os
    | .ptr b off sub =>
      if size.toNat == 0 then if liveOrNull m bufVal then .ok .null (setErrno m os errnoEINVAL) os else .ub
      else if !writableAt m bufVal size.toNat then .ub
      else if o.fail then .ok .null (setErrno m os (oracleErrno o errnoEACCES)) os
      else if size.toNat < need then .ok .null (setErrno m os errnoERANGE) os
      else match m.writeBytes b off sub ((pathBs ++ [0]).map MemByte.byte) with | some m' => .ok bufVal m' os | none => .ub
    | _ => .ub
  | _ => .ub

def realpath (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, resolvedVal] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some pathBs =>
      if o.fail then .ok .null (setErrno m os (oracleErrno o errnoENOENT)) os
      else
        let res := if o.bytes.isEmpty then pathBs else o.bytes
        match resolvedVal with
        | .null => match allocCstrBlock o 0 .rw .libcHeap res m with
            | some (ptr, m') => .ok ptr m' os | none => .ok .null (setErrno m os errnoENOMEM) os
        | .ptr bd od sd =>
          if !writableAt m resolvedVal (res.length + 1) then .ub
          else match m.writeBytes bd od sd ((res ++ [0]).map MemByte.byte) with | some m' => .ok resolvedVal m' os | none => .ub
        | _ => .ub
  | _ => .ub

def readlink (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [pathVal, dstVal, .int .u64 bufsiz] =>
    if !cstrOk m pathVal then .ub
    else if bufsiz.toNat == 0 then
      if !liveOrNull m dstVal then .ub else if o.fail then errI64 (oracleErrno o errnoENOENT) m os else okI64 0 m os
    else match dstVal with
      | .ptr bd od sd =>
        if !writableAt m dstVal bufsiz.toNat then .ub
        else if o.fail then errI64 (oracleErrno o errnoENOENT) m os
        else
          let chunk := o.bytes.take (min bufsiz.toNat maxSsizeT)
          if chunk.isEmpty then okI64 0 m os
          else match m.writeBytes bd od sd (chunk.map MemByte.byte) with | some m' => okI64 chunk.length m' os | none => .ub
      | _ => .ub
  | _ => .ub

def umask (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 mask] =>
    let oldMask := match getExtVals os "__umask" with | [.int .u32 prev] => prev | _ => BitVec.ofNat 32 18
    .ok (.int .u32 oldMask) m (setExtVals os "__umask" [.int .u32 (BitVec.ofNat 32 (mask.toNat &&& 0x1FF))])
  | _ => .ub

/-! ### 3. Directories, TTY & Linux Event/Inotify Descriptors -/

private def splitNulEntries : List UInt8 → List (List UInt8)
  | [] => []
  | bs => go [] bs
where
  go (cur : List UInt8) : List UInt8 → List (List UInt8)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | 0 :: rest => cur.reverse :: go [] rest
    | b :: rest => go (b :: cur) rest

def opendir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [pathVal] =>
    if !cstrOk m pathVal then .ub
    else if o.fail then .ok .null (setErrno m os (oracleErrno o errnoENOENT)) os
    else
      match allocRawBlock o 0 8 (by decide) .rw (.customHeap "DIR") (List.replicate 8 (.byte 0)) m with
      | some (.ptr dirBid dirOff dirSub, m1) =>
        match allocRawBlock o 1 8 (by decide) .rw (.customHeap "DIRENT") (List.replicate linuxSizeofDirent (.byte 0)) m1 with
        | some (.ptr entBid _ _, m2) =>
          let ser := o.bytesList.flatMap fun e => (e.takeWhile (· != 0)) ++ [0]
          let os' := setExtVals (setExtBytes os s!"__dir_{dirBid}" ser) s!"__dirmeta_{dirBid}" [.int .u64 0, .int .u64 (BitVec.ofNat 64 entBid)]
          .ok (.ptr dirBid dirOff dirSub) m2 os'
        | _ => .ok .null (setErrno m os errnoENOMEM) os
      | _ => .ok .null (setErrno m os errnoENOMEM) os
  | _ => .ub

def readdir (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr dirBid dirOff _] =>
    if !(dirOff == 0 && (m.blocks dirBid).isSome) then .ub
    else match getExtVals os s!"__dirmeta_{dirBid}" with
      | [.int .u64 idxBv, .int .u64 entBidBv] =>
        match m.blocks entBidBv.toNat with
        | none => .ub
        | some entBlk =>
          let idx := idxBv.toNat
          match (splitNulEntries ((getExtBytes os s!"__dir_{dirBid}").getD []))[idx]? with
          | none => .ok .null m os
          | some nameRaw =>
            let nb := nameRaw.take 255
            let bs := leU64 (idx + 1) ++ leI64 (idx + 1 : Nat) ++ leU16 linuxSizeofDirent ++ [.byte 0] ++
              nb.map MemByte.byte ++ [.byte 0] ++ List.replicate (260 - nb.length) (.byte 0)
            let entSub := Mem.fullSubObj entBlk
            match m.writeBytes entBidBv.toNat 0 entSub bs with
            | none => .ub
            | some m' =>
              .ok (.ptr entBidBv.toNat 0 entSub) m'
                (setExtVals os s!"__dirmeta_{dirBid}" [.int .u64 (BitVec.ofNat 64 (idx + 1)), .int .u64 entBidBv])
      | _ => .ub
  | _ => .ub

def closedir (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr dirBid dirOff _] =>
    if dirOff != 0 then .ub
    else match getExtVals os s!"__dirmeta_{dirBid}" with
      | [_, .int .u64 entBidBv] =>
        match (m.freeInDomain dirBid (.customHeap "DIR")).bind (·.freeInDomain entBidBv.toNat (.customHeap "DIRENT")) with
        | some m2 => okI32 0 m2 (dropExtVals (dropExtBytes os s!"__dir_{dirBid}") s!"__dirmeta_{dirBid}")
        | none => .ub
      | _ => .ub
  | _ => .ub

def isatty (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd] =>
    if !isOpenFd os fd then okI32 0 (setErrno m os errnoEBADF) os
    else if o.fail || o.num == 0 then okI32 0 (setErrno m os errnoENOTTY) os else okI32 1 m os
  | _ => .ub

def tcgetattr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr b off sub] =>
    if !writableAt m (.ptr b off sub) linuxSizeofTermios then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoENOTTY) m os
    else
      let raw := o.bytes.take linuxSizeofTermios
      match m.writeBytes b off sub ((raw ++ List.replicate (linuxSizeofTermios - raw.length) 0).map MemByte.byte) with
      | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

def tcsetattr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _, bufVal] =>
    if !readableAt m bufVal linuxSizeofTermios then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoENOTTY) m os else okI32 0 m os
  | _ => .ub

def eventfd (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [iv, .int .i32 _] => if (argAsInt? iv).isSome then allocFreshFd o errnoEMFILE m os else .ub | _ => .ub

def inotify_init1 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .i32 _] => allocFreshFd o errnoEMFILE m os | _ => .ub

def inotify_add_watch (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, pathVal, maskVal] =>
    if !(cstrOk m pathVal && (argAsInt? maskVal).isSome) then .ub
    else if !isOpenFd os fd then errI32 errnoEBADF m os
    else if o.fail then errI32 (oracleErrno o errnoENOENT) m os else okI32 (max 1 o.num) m os
  | _ => .ub

end Libc
