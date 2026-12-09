import Libc.PosixFd

/-!
# POSIX File-Descriptor, Filesystem, Directory, TTY & Event Model (`Libc.PosixFs`)

Executable model of POSIX/Linux file-descriptor I/O (`write`, `pread`, `pwrite`, `lseek`,
`ftruncate`, `fsync`, `flock`, `sync`, `dup`, `dup2`, `pipe`, `pipe2`, `fcntlExt`, `ioctl`,
`fsetxattr`), filesystem operations (`stat`, `lstat`, `fstat`, `access`, `faccessat`, `chmod`,
`fchmod`, `unlink`, `rmdir`, `chdir`, `mkdir`, `link`, `rename`, `getcwd`, `realpath`, `readlink`,
`utime`, `utimes`, `futimens`, `umask`, `mkstemp`), directory traversal (`opendir`, `readdir`,
`closedir`), terminal queries (`isatty`, `tcgetattr`, `tcsetattr`), and Linux event/inotify
descriptors (`eventfd`, `inotify_init1`, `inotify_add_watch`).
-/

namespace Libc

open Core Semantics

/-- Linux x86-64 `sizeof(struct stat)` (`144`). -/
private def linuxSizeofStat : Nat := 144
/-- Linux x86-64 `sizeof(struct termios)` (`60`). -/
private def linuxSizeofTermios : Nat := 60
/-- Linux x86-64 `sizeof(struct dirent)` (`280`). -/
private def linuxSizeofDirent : Nat := 280
/-- Linux x86-64 `AT_FDCWD` (`-100`). -/
private def linuxAtFdcwd : Int := -100
/-- Maximum positive `ssize_t` on LP64 (`2^63 - 1`). -/
private def maxSsizeT : Nat := 2 ^ 63 - 1

/-- Check whether `fd` is currently open in `os.openFds`. -/
private def isOpenFd (os : OSState) (fd : BitVec 32) : Bool :=
  os.openFds.contains (Int32.ofInt fd.toInt)

/-- Return `i32` `-1` with `errno` set to `err`. -/
private def errI32 (m : Mem) (os : OSState) (err : Int) : ExtOutcome :=
  .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os err) os

/-- Return `i64` `-1` with `errno` set to `err`. -/
private def errI64 (m : Mem) (os : OSState) (err : Int) : ExtOutcome :=
  .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os err) os

/-- Pick a fresh file descriptor `≥ minFd` avoiding `os.openFds` and `used`,
preferring `hint?` when valid and unused. -/
private def freshFdMin (os : OSState) (used : List Int32) (minFd : Int)
    (hint? : Option Int) : Int32 :=
  let taken (d : Int32) : Bool := os.openFds.contains d || used.contains d
  let fallback : Int32 :=
    ((List.range 1024).map fun (i : Nat) => Int32.ofInt (minFd + (i : Int))).find?
      (fun d => decide (0 ≤ d.toInt) && !taken d) |>.getD (-1)
  match hint? with
  | some h =>
    let d := Int32.ofInt h
    if decide (minFd ≤ d.toInt) && decide (0 ≤ d.toInt) && !taken d then d
    else fallback
  | none => fallback

/-- Write a 144-byte `struct stat` payload from `o.bytes` (zero-padded) into `bufVal`. -/
private def writeStatBuf (o : Oracle) (bufVal : Val) (m : Mem) (os : OSState)
    (defErr : Int) : ExtOutcome :=
  match bufVal with
  | .ptr b off sub =>
    if !writableAt m bufVal linuxSizeofStat then .ub
    else if o.fail then errI32 m os (oracleErrno o defErr)
    else
      let raw := o.bytes.take linuxSizeofStat
      let padded0 := raw ++ List.replicate (linuxSizeofStat - raw.length) 0
      -- Clear sign bit of `st_size` (Linux x86-64 `struct stat` offset 48..55) so `st_size ≥ 0`.
      let padded := padded0.set 55 (padded0.getD 55 0 &&& 0x7f)
      match m.writeBytes b off sub (padded.map MemByte.byte) with
      | some m' => .ok (.int .i32 0) m' os
      | none => .ub
  | _ => .ub

/-- Strip any embedded NUL byte and trailing bytes from a directory entry name. -/
private def stripAfterNul : List UInt8 → List UInt8
  | [] => []
  | 0 :: _ => []
  | b :: rest => b :: stripAfterNul rest

/-- Decode NUL-terminated directory entry names stored in `os.extBytes["__dir_{bid}"]`. -/
private def splitNulEntries : List UInt8 → List (List UInt8)
  | [] => []
  | bs => go [] bs
where
  go (cur : List UInt8) : List UInt8 → List (List UInt8)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | 0 :: rest => cur.reverse :: go [] rest
    | b :: rest => go (b :: cur) rest

/-- Shared implementation for `pipe` and `pipe2`. -/
private def pipeImpl (o : Oracle) (fdsVal : Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match fdsVal with
  | .ptr bf of_ sf =>
    if !writableAt m fdsVal 8 then .ub
    else if o.fail then errI32 m os (oracleErrno o errnoEMFILE)
    else
      let fd0 := freshFdMin os [] 3 o.nums[0]?
      let fd1 := freshFdMin os [fd0] 3 o.nums[1]?
      if fd0.toInt < 0 ∨ fd1.toInt < 0 then errI32 m os errnoEMFILE
      else
        match m.writeBytes bf of_ sf (leI32 fd0.toInt ++ leI32 fd1.toInt) with
        | some m' =>
          .ok (.int .i32 0) m' { os with openFds := fd1 :: fd0 :: os.openFds }
        | none => .ub
  | _ => .ub

/-- `write`: write `cnt` concrete bytes to an open fd (`1` → `stdoutBuf`, `2` → `stderrBuf`). -/
def write (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 cnt] =>
    let data? : Option (List UInt8) :=
      if cnt.toNat == 0 then
        if liveOrNull m bufVal then some [] else none
      else
        match bufVal with
        | .ptr b off sub => (m.readBytes b off sub cnt.toNat).bind (memBytesConcrete m)
        | _ => none
    match data? with
    | none => .ub
    | some data =>
      if !isOpenFd os fd then errI64 m os errnoEBADF
      else if o.fail then errI64 m os (oracleErrno o errnoEIO)
      else if fd.toInt == (1 : Int) then
        .ok (.int .i64 (BitVec.ofNat 64 (min data.length maxSsizeT))) m (appendStdout os data)
      else if fd.toInt == (2 : Int) then
        .ok (.int .i64 (BitVec.ofNat 64 (min data.length maxSsizeT))) m (appendStderr os data)
      else
        let n := if o.num > 0 then min data.length o.num.toNat else data.length
        .ok (.int .i64 (BitVec.ofNat 64 (min n maxSsizeT))) m os
  | _ => .ub

/-- `pread`: positional read of up to `cnt` bytes at offset `off` from an open fd. -/
def pread (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 cnt, .int .i64 off] =>
    let bufOk :=
      if cnt.toNat == 0 then liveOrNull m bufVal
      else writableAt m bufVal cnt.toNat
    if !bufOk then .ub
    else if !isOpenFd os fd then errI64 m os errnoEBADF
    else if off.toInt < 0 then errI64 m os errnoEINVAL
    else if o.fail then errI64 m os (oracleErrno o errnoEIO)
    else if cnt.toNat == 0 then .ok (.int .i64 0) m os
    else
      match bufVal with
      | .ptr b bo sub =>
        let toWrite := o.bytes.take (min cnt.toNat maxSsizeT)
        if toWrite.isEmpty then .ok (.int .i64 0) m os
        else
          match m.writeBytes b bo sub (toWrite.map MemByte.byte) with
          | some m' => .ok (.int .i64 (BitVec.ofNat 64 toWrite.length)) m' os
          | none => .ub
      | _ => .ub
  | _ => .ub

/-- `pwrite`: positional write of `cnt` concrete bytes at offset `off` to an open fd. -/
def pwrite (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 cnt, .int .i64 off] =>
    let data? : Option (List UInt8) :=
      if cnt.toNat == 0 then
        if liveOrNull m bufVal then some [] else none
      else
        match bufVal with
        | .ptr b bo sub => (m.readBytes b bo sub cnt.toNat).bind (memBytesConcrete m)
        | _ => none
    match data? with
    | none => .ub
    | some data =>
      if !isOpenFd os fd then errI64 m os errnoEBADF
      else if off.toInt < 0 then errI64 m os errnoEINVAL
      else if o.fail then errI64 m os (oracleErrno o errnoEIO)
      else
        let n := if o.num > 0 then min data.length o.num.toNat else data.length
        .ok (.int .i64 (BitVec.ofNat 64 (min n maxSsizeT))) m os
  | _ => .ub

/-- `lseek` / `lseek64`: reposition an open fd (`SEEK_SET=0`, `SEEK_CUR=1`, `SEEK_END=2`). -/
def lseek (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i64 offset, .int .i32 whence] =>
    if !isOpenFd os fd then errI64 m os errnoEBADF
    else
      let w := whence.toInt
      if w != (0 : Int) && w != (1 : Int) && w != (2 : Int) then errI64 m os errnoEINVAL
      else if o.fail then errI64 m os (oracleErrno o errnoESPIPE)
      else if w == (0 : Int) && decide (offset.toInt < 0) then errI64 m os errnoEINVAL
      else
        let maxOff : Int := 2 ^ 62
        let res0 : Int :=
          if o.num > 0 then o.num
          else if w == (0 : Int) then offset.toInt
          else max (0 : Int) o.num
        let res : Int := max 0 (min res0 maxOff)
        .ok (.int .i64 (BitVec.ofInt 64 res)) m os
  | _ => .ub

/-- `ftruncate` / `ftruncate64`: resize an open file descriptor to `len ≥ 0` bytes. -/
def ftruncate (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i64 len] =>
    if !isOpenFd os fd then errI32 m os errnoEBADF
    else if len.toInt < 0 then errI32 m os errnoEINVAL
    else if o.fail then errI32 m os (oracleErrno o errnoEIO)
    else .ok (.int .i32 0) m os
  | _ => .ub

/-- `fsync`: synchronize an open file descriptor's state to storage. -/
def fsync (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd] =>
    if !isOpenFd os fd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoEIO)
    else .ok (.int .i32 0) m os
  | _ => .ub

/-- `flock`: apply or remove an advisory lock on an open file descriptor. -/
def flock (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _] =>
    if !isOpenFd os fd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoEAGAIN)
    else .ok (.int .i32 0) m os
  | _ => .ub

/-- `sync`: commit all filesystem buffers to disk. -/
def sync (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] => .ok .void m os
  | _ => .ub

/-- `dup`: duplicate an open file descriptor to a fresh descriptor. -/
def dup (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 oldfd] =>
    if !isOpenFd os oldfd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoEMFILE)
    else
      let nfd := openResult o os
      if nfd.toInt < 0 then errI32 m os (oracleErrno o errnoEMFILE)
      else .ok (.int .i32 (BitVec.ofInt 32 nfd.toInt)) m { os with openFds := nfd :: os.openFds }
  | _ => .ub

/-- `dup2`: duplicate `oldfd` onto `newfd ≥ 0`, registering `newfd` in `os.openFds`. -/
def dup2 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 oldfd, .int .i32 newfd] =>
    if !isOpenFd os oldfd || decide (newfd.toInt < 0) then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoEBADF)
    else
      let nfd32 := Int32.ofInt newfd.toInt
      let fds' := if os.openFds.contains nfd32 then os.openFds else nfd32 :: os.openFds
      .ok (.int .i32 newfd) m { os with openFds := fds' }
  | _ => .ub

/-- `pipe`: create a unidirectional pipe and store its two open fds into `fds[2]`. -/
def pipe (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [fdsVal] => pipeImpl o fdsVal m os
  | _ => .ub

/-- `pipe2`: create a pipe with flags and store its two open fds into `fds[2]`. -/
def pipe2 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [fdsVal, .int .i32 _] => pipeImpl o fdsVal m os
  | _ => .ub

/-- Precondition check for `fcntlExt` (pure in `args, m, os`, independent of `Oracle`). -/
def fcntlExtOk (args : List Val) (m : Mem) (os : OSState) : Bool :=
  match args with
  | .int .i32 fd :: .int .i32 cmd :: rest =>
    if !isOpenFd os fd then true
    else
      let c := cmd.toInt
      if c == (0 : Int) || c == (1030 : Int) || c == (2 : Int) || c == (4 : Int) then
        match rest with | arg :: _ => (argAsInt? arg).isSome | [] => false
      else if c == (5 : Int) || c == (6 : Int) || c == (7 : Int) then
        match rest with
        | p :: _ => if c == (5 : Int) then writableAt m p 32 else readableAt m p 32
        | [] => false
      else true
  | _ => false

/-- Total transition for `fcntlExt` when `fcntlExtOk` holds. -/
def fcntlExtRun (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : Val × Mem × OSState :=
  match args with
  | .int .i32 fd :: .int .i32 cmd :: rest =>
    if !isOpenFd os fd then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os errnoEBADF, os)
    else
      let c := cmd.toInt
      if c == (0 : Int) || c == (1030 : Int) then
        let minFd := (rest.head?.bind argAsInt?).getD 0
        if minFd < 0 then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os errnoEINVAL, os)
        else if o.fail then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os (oracleErrno o errnoEMFILE), os)
        else
          let hint? : Option Int := if o.num ≥ minFd then some o.num else none
          let nfd := freshFdMin os [] minFd hint?
          if nfd.toInt < 0 then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os errnoEMFILE, os)
          else (.int .i32 (BitVec.ofInt 32 nfd.toInt), m, { os with openFds := nfd :: os.openFds })
      else if c == (1 : Int) || c == (3 : Int) then
        if o.fail then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os (oracleErrno o errnoEBADF), os)
        else (.int .i32 (BitVec.ofInt 32 (max (0 : Int) o.num)), m, os)
      else if c == (2 : Int) || c == (4 : Int) then
        if o.fail then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os (oracleErrno o errnoEINVAL), os)
        else (.int .i32 0, m, os)
      else if c == (5 : Int) || c == (6 : Int) || c == (7 : Int) then
        if o.fail then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os (oracleErrno o errnoEAGAIN), os)
        else (.int .i32 0, m, os)
      else if o.fail then (.int .i32 (BitVec.ofInt 32 (-1)), setErrno m os (oracleErrno o errnoEINVAL), os)
      else (.int .i32 (BitVec.ofInt 32 o.num), m, os)
  | _ => (.int .i32 (BitVec.ofInt 32 (-1)), m, os)

/-- Extended `fcntl` / `fcntl64` supporting `F_DUPFD=0`, `F_GETFD=1`,
`F_SETFD=2`, `F_GETFL=3`, `F_SETFL=4`, `F_GETLK/F_SETLK/F_SETLKW=5..7`, and
`F_DUPFD_CLOEXEC=1030`. -/
def fcntlExt (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  if fcntlExtOk args m os then
    let r := fcntlExtRun o args m os
    .ok r.1 r.2.1 r.2.2
  else .ub

/-- `ioctl`: device control on an open fd; writes `o.bytes` into an optional output pointer. -/
def ioctl (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .int .i32 fd :: reqVal :: rest =>
    if (argAsInt? reqVal).isNone then .ub
    else if !isOpenFd os fd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoENOTTY)
    else
      match rest with
      | .ptr b off sub :: _ =>
        if !o.bytes.isEmpty then
          if !writableAt m (.ptr b off sub) o.bytes.length then .ub
          else
            match m.writeBytes b off sub (o.bytes.map MemByte.byte) with
            | some m' => .ok (.int .i32 (BitVec.ofInt 32 o.num)) m' os
            | none => .ub
        else if !liveOrNull m (.ptr b off sub) then .ub
        else .ok (.int .i32 (BitVec.ofInt 32 o.num)) m os
      | _ => .ok (.int .i32 (BitVec.ofInt 32 o.num)) m os
  | _ => .ub

/-- `fsetxattr`: set an extended attribute on an open file descriptor. -/
def fsetxattr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bn on sn, valPtr, .int .u64 size, .int .i32 _] =>
    match cstrBytes m bn on sn false with
    | none => .ub
    | some _ =>
      let valOk :=
        if size.toNat == 0 then liveOrNull m valPtr
        else readableAt m valPtr size.toNat
      if !valOk then .ub
      else if !isOpenFd os fd then errI32 m os errnoEBADF
      else if o.fail then errI32 m os (oracleErrno o errnoENOSYS)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `stat` / `stat64`: query file status by path into a 144-byte `struct stat`. -/
def stat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, bufVal] =>
    match cstrBytes m bp op sp false with
    | some _ => writeStatBuf o bufVal m os errnoENOENT
    | none => .ub
  | _ => .ub

/-- `lstat`: query symlink/file status without following the final symlink. -/
def lstat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  stat o args m os

/-- `fstat` / `fstat64`: query file status by open file descriptor into a 144-byte `struct stat`. -/
def fstat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal] =>
    if !writableAt m bufVal linuxSizeofStat then .ub
    else if !isOpenFd os fd then errI32 m os errnoEBADF
    else writeStatBuf o bufVal m os errnoEBADF
  | _ => .ub

/-- `access`: check user permissions for a path. -/
def access (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, .int .i32 _] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `faccessat`: check user permissions for a path relative to `dirfd` (or `AT_FDCWD = -100`). -/
def faccessat (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 dirfd, .ptr bp op sp, .int .i32 _, .int .i32 _] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some pathBs =>
      let dirOk :=
        dirfd.toInt == linuxAtFdcwd || isOpenFd os dirfd || pathBs.head? == some (47 : UInt8)
      if !dirOk then errI32 m os errnoEBADF
      else if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `chmod`: change file mode bits by path. -/
def chmod (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, modeVal] =>
    if (argAsInt? modeVal).isNone then .ub
    else
      match cstrBytes m bp op sp false with
      | none => .ub
      | some _ =>
        if o.fail then errI32 m os (oracleErrno o errnoENOENT)
        else .ok (.int .i32 0) m os
  | _ => .ub

/-- `fchmod`: change file mode bits by open file descriptor. -/
def fchmod (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, modeVal] =>
    if (argAsInt? modeVal).isNone then .ub
    else if !isOpenFd os fd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoEPERM)
    else .ok (.int .i32 0) m os
  | _ => .ub

/-- `unlink`: remove a directory entry by path. -/
def unlink (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `rmdir`: remove an empty directory by path. -/
def rmdir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `chdir`: change current working directory. -/
def chdir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `mkdir`: create a directory with the given mode bits. -/
def mkdir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, modeVal] =>
    if (argAsInt? modeVal).isNone then .ub
    else
      match cstrBytes m bp op sp false with
      | none => .ub
      | some _ =>
        if o.fail then errI32 m os (oracleErrno o errnoEEXIST)
        else .ok (.int .i32 0) m os
  | _ => .ub

/-- `link`: create a hard link between two validated C-string paths. -/
def link (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match cstrBytes m b1 o1 s1 false, cstrBytes m b2 o2 s2 false with
    | some _, some _ =>
      if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
    | _, _ => .ub
  | _ => .ub

/-- `rename`: rename a file or directory between two validated C-string paths. -/
def rename (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
    match cstrBytes m b1 o1 s1 false, cstrBytes m b2 o2 s2 false with
    | some _, some _ =>
      if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
    | _, _ => .ub
  | _ => .ub

/-- `getcwd`: copy the current working directory (default `"/"`) into `buf`, or allocate in
`.libcHeap` when `buf` is `NULL` (glibc extension). -/
def getcwd (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, .int .u64 size] =>
    let pathBs := if o.bytes.isEmpty then [47] else o.bytes -- "/"
    let need := pathBs.length + 1
    match bufVal with
    | .null =>
      if o.fail then
        .ok .null (setErrno m os (oracleErrno o errnoENOMEM)) os
      else if size.toNat != 0 && decide (size.toNat < need) then
        .ok .null (setErrno m os errnoERANGE) os
      else
        let allocSz := if size.toNat == 0 then need else size.toNat
        let initBs :=
          (pathBs ++ [0]).map MemByte.byte ++ List.replicate (allocSz - need) (.byte 0)
        match allocRawBlock o 0 16 (by decide) .rw .libcHeap initBs m with
        | some (ptr, m') => .ok ptr m' os
        | none => .ok .null (setErrno m os errnoENOMEM) os
    | .ptr b off sub =>
      if size.toNat == 0 then
        if liveOrNull m bufVal then .ok .null (setErrno m os errnoEINVAL) os
        else .ub
      else if !writableAt m bufVal size.toNat then .ub
      else if o.fail then .ok .null (setErrno m os (oracleErrno o errnoEACCES)) os
      else if size.toNat < need then .ok .null (setErrno m os errnoERANGE) os
      else
        match m.writeBytes b off sub ((pathBs ++ [0]).map MemByte.byte) with
        | some m' => .ok (.ptr b off sub) m' os
        | none => .ub
    | _ => .ub
  | _ => .ub

/-- `realpath`: canonicalize a path, allocating in `.libcHeap` if `resolved_path` is `NULL`. -/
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
        | .null =>
          match allocCstrBlock o 0 .rw .libcHeap res m with
          | some (ptr, m') => .ok ptr m' os
          | none => .ok .null (setErrno m os errnoENOMEM) os
        | .ptr bd od sd =>
          if !writableAt m resolvedVal (res.length + 1) then .ub
          else
            match m.writeBytes bd od sd ((res ++ [0]).map MemByte.byte) with
            | some m' => .ok (.ptr bd od sd) m' os
            | none => .ub
        | _ => .ub
  | _ => .ub

/-- `readlink`: read a symbolic link target into `dst` (not NUL-terminated). -/
def readlink (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, dstVal, .int .u64 bufsiz] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      if bufsiz.toNat == 0 then
        if !liveOrNull m dstVal then .ub
        else if o.fail then errI64 m os (oracleErrno o errnoENOENT)
        else .ok (.int .i64 0) m os
      else
        match dstVal with
        | .ptr bd od sd =>
          if !writableAt m dstVal bufsiz.toNat then .ub
          else if o.fail then errI64 m os (oracleErrno o errnoENOENT)
          else
            let toWrite := o.bytes.take (min bufsiz.toNat maxSsizeT)
            if toWrite.isEmpty then .ok (.int .i64 0) m os
            else
              match m.writeBytes bd od sd (toWrite.map MemByte.byte) with
              | some m' => .ok (.int .i64 (BitVec.ofNat 64 toWrite.length)) m' os
              | none => .ub
        | _ => .ub
  | _ => .ub

/-- `utime`: update file access and modification times using an optional 16-byte `struct utimbuf`. -/
def utime (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, timesVal] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      let timesOk :=
        match timesVal with
        | .null => true
        | .ptr _ _ _ => readableAt m timesVal 16
        | _ => false
      if !timesOk then .ub
      else if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `utimes`: update file timestamps using an optional 32-byte `struct timeval[2]`. -/
def utimes (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, timesVal] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      let timesOk :=
        match timesVal with
        | .null => true
        | .ptr _ _ _ => readableAt m timesVal 32
        | _ => false
      if !timesOk then .ub
      else if o.fail then errI32 m os (oracleErrno o errnoENOENT)
      else .ok (.int .i32 0) m os
  | _ => .ub

/-- `futimens`: update timestamps of an open fd using an optional 32-byte `struct timespec[2]`. -/
def futimens (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, timesVal] =>
    let timesOk :=
      match timesVal with
      | .null => true
      | .ptr _ _ _ => readableAt m timesVal 32
      | _ => false
    if !timesOk then .ub
    else if !isOpenFd os fd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoEPERM)
    else .ok (.int .i32 0) m os
  | _ => .ub

/-- `umask`: swap the process file-creation mask stored in `os.extVals["__umask"]` (default `0o22`). -/
def umask (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 mask] =>
    let oldMask : BitVec 32 :=
      match getExtVals os "__umask" with
      | [.int .u32 prev] => prev
      | _ => BitVec.ofNat 32 18 -- 0o22
    let newMask : BitVec 32 := BitVec.ofNat 32 (mask.toNat &&& 0x1FF)
    .ok (.int .u32 oldMask) m (setExtVals os "__umask" [.int .u32 newMask])
  | _ => .ub

/-- `mkstemp`: validate a writable template ending in `"XXXXXX"`, update it, and return a fresh fd. -/
def mkstemp (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bt ot st] =>
    match cstrBytes m bt ot st false with
    | none => .ub
    | some tmplBs =>
      let len := tmplBs.length
      if !writableAt m (.ptr bt ot st) (len + 1) then .ub
      else if len < 6 then errI32 m os errnoEINVAL
      else if tmplBs.drop (len - 6) != [88, 88, 88, 88, 88, 88] then errI32 m os errnoEINVAL
      else if o.fail then errI32 m os (oracleErrno o errnoEEXIST)
      else
        let fd := openResult o os
        if fd.toInt < 0 then errI32 m os (oracleErrno o errnoEMFILE)
        else
          let newBs :=
            if o.bytes.length == len then o.bytes
            else if !o.bytes.isEmpty then
              let t := o.bytes.take 6
              tmplBs.take (len - 6) ++ t ++ List.replicate (6 - t.length) 97
            else
              let suf := (List.range 6).map fun i =>
                UInt8.ofNat (97 + ((fd.toInt.toNat + i) % 26))
              tmplBs.take (len - 6) ++ suf
          match m.writeBytes bt ot st ((newBs ++ [0]).map MemByte.byte) with
          | some m' =>
            .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m'
              { os with openFds := fd :: os.openFds }
          | none => .ub
  | _ => .ub

/-- `opendir`: open a directory stream, allocating `.customHeap "DIR"` and `.customHeap "DIRENT"`
blocks and serializing oracle directory entries into `os.extBytes["__dir_{bid}"]`. -/
def opendir (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some _ =>
      if o.fail then .ok .null (setErrno m os (oracleErrno o errnoENOENT)) os
      else
        match allocRawBlock o 0 8 (by decide) .rw (.customHeap "DIR")
            (List.replicate 8 (.byte 0)) m with
        | some (.ptr dirBid dirOff dirSub, m1) =>
          match allocRawBlock o 1 8 (by decide) .rw (.customHeap "DIRENT")
              (List.replicate linuxSizeofDirent (.byte 0)) m1 with
          | some (.ptr entBid _ _, m2) =>
            let serialized := o.bytesList.flatMap fun e => stripAfterNul e ++ [0]
            let os1 := setExtBytes os s!"__dir_{dirBid}" serialized
            let os2 := setExtVals os1 s!"__dirmeta_{dirBid}"
              [.int .u64 0, .int .u64 (BitVec.ofNat 64 entBid)]
            .ok (.ptr dirBid dirOff dirSub) m2 os2
          | _ => .ok .null (setErrno m os errnoENOMEM) os
        | _ => .ok .null (setErrno m os errnoENOMEM) os
  | _ => .ub

/-- `readdir` / `readdir64`: populate the stream's Linux x86-64 `struct dirent` buffer with the
next entry (`d_ino` 8B, `d_off` 8B, `d_reclen` 2B = 280, `d_type` 1B, `d_name` at 19), or `NULL`. -/
def readdir (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr dirBid dirOff _] =>
    if !(dirOff == 0 && (m.blocks dirBid).isSome) then .ub
    else
      match getExtVals os s!"__dirmeta_{dirBid}" with
      | [.int .u64 idxBv, .int .u64 entBidBv] =>
        match m.blocks entBidBv.toNat with
        | none => .ub
        | some entBlk =>
          let entries := splitNulEntries ((getExtBytes os s!"__dir_{dirBid}").getD [])
          let idx := idxBv.toNat
          match entries[idx]? with
          | none => .ok .null m os
          | some nameRaw =>
            let nameBytes := nameRaw.take 255
            let direntBytes : List MemByte :=
              leU64 (idx + 1) ++
              leI64 ((idx + 1 : Nat) : Int) ++
              leU16 linuxSizeofDirent ++
              [.byte 0] ++
              nameBytes.map MemByte.byte ++ [.byte 0] ++
              List.replicate (255 - nameBytes.length) (.byte 0) ++
              List.replicate 5 (.byte 0)
            let entSub := Mem.fullSubObj entBlk
            match m.writeBytes entBidBv.toNat 0 entSub direntBytes with
            | none => .ub
            | some m' =>
              let os' := setExtVals os s!"__dirmeta_{dirBid}"
                [.int .u64 (BitVec.ofNat 64 (idx + 1)), .int .u64 entBidBv]
              .ok (.ptr entBidBv.toNat 0 entSub) m' os'
      | _ => .ub
  | _ => .ub

/-- `closedir`: free the `DIR*` and `DIRENT` blocks and clear directory traversal state. -/
def closedir (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr dirBid dirOff _] =>
    if dirOff != 0 then .ub
    else
      match getExtVals os s!"__dirmeta_{dirBid}" with
      | [_, .int .u64 entBidBv] =>
        match m.freeInDomain dirBid (.customHeap "DIR") with
        | none => .ub
        | some m1 =>
          match m1.freeInDomain entBidBv.toNat (.customHeap "DIRENT") with
          | none => .ub
          | some m2 =>
            let os' := dropExtVals (dropExtBytes os s!"__dir_{dirBid}") s!"__dirmeta_{dirBid}"
            .ok (.int .i32 0) m2 os'
      | _ => .ub
  | _ => .ub

/-- `isatty`: test whether an open fd refers to a terminal (`1` on tty, `0` + `ENOTTY`/`EBADF`). -/
def isatty (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd] =>
    if !isOpenFd os fd then
      .ok (.int .i32 0) (setErrno m os errnoEBADF) os
    else if o.fail || o.num == (0 : Int) then
      .ok (.int .i32 0) (setErrno m os errnoENOTTY) os
    else
      .ok (.int .i32 1) m os
  | _ => .ub

/-- `tcgetattr`: read 60-byte Linux `struct termios` parameters for an open fd. -/
def tcgetattr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal] =>
    match bufVal with
    | .ptr b off sub =>
      if !writableAt m bufVal linuxSizeofTermios then .ub
      else if !isOpenFd os fd then errI32 m os errnoEBADF
      else if o.fail then errI32 m os (oracleErrno o errnoENOTTY)
      else
        let raw := o.bytes.take linuxSizeofTermios
        let padded := raw ++ List.replicate (linuxSizeofTermios - raw.length) 0
        match m.writeBytes b off sub (padded.map MemByte.byte) with
        | some m' => .ok (.int .i32 0) m' os
        | none => .ub
    | _ => .ub
  | _ => .ub

/-- `tcsetattr`: validate an open fd and readable 60-byte Linux `struct termios` buffer. -/
def tcsetattr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _, bufVal] =>
    if !readableAt m bufVal linuxSizeofTermios then .ub
    else if !isOpenFd os fd then errI32 m os errnoEBADF
    else if o.fail then errI32 m os (oracleErrno o errnoENOTTY)
    else .ok (.int .i32 0) m os
  | _ => .ub

/-- `eventfd`: allocate a fresh Linux eventfd descriptor and register it in `os.openFds`. -/
def eventfd (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [initVal, .int .i32 _] =>
    if (argAsInt? initVal).isNone then .ub
    else if o.fail then errI32 m os (oracleErrno o errnoEMFILE)
    else
      let fd := openResult o os
      if fd.toInt < 0 then errI32 m os (oracleErrno o errnoEMFILE)
      else .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m { os with openFds := fd :: os.openFds }
  | _ => .ub

/-- `inotify_init1`: allocate a fresh Linux inotify descriptor and register it in `os.openFds`. -/
def inotify_init1 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _] =>
    if o.fail then errI32 m os (oracleErrno o errnoEMFILE)
    else
      let fd := openResult o os
      if fd.toInt < 0 then errI32 m os (oracleErrno o errnoEMFILE)
      else .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m { os with openFds := fd :: os.openFds }
  | _ => .ub

/-- `inotify_add_watch`: add a watch on a validated C-string path for an open inotify fd. -/
def inotify_add_watch (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bp op sp, maskVal] =>
    if (argAsInt? maskVal).isNone then .ub
    else
      match cstrBytes m bp op sp false with
      | none => .ub
      | some _ =>
        if !isOpenFd os fd then errI32 m os errnoEBADF
        else if o.fail then errI32 m os (oracleErrno o errnoENOENT)
        else .ok (.int .i32 (BitVec.ofInt 32 (max (1 : Int) o.num))) m os
  | _ => .ub

end Libc
