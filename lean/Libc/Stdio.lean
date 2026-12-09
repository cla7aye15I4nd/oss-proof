import Libc.PosixFd

/-!
# C11 / POSIX `<stdio.h>` Stream Model (`Libc.Stdio`)

Executable model of C11 and POSIX `<stdio.h>` stream operations using the `FILE*` metadata
convention in `Libc.Common` (`__file_{bid}` stores `[fd, flags, pos, eof, err, ungetc]`):
- `fd = 0, 1, 2` correspond to `stdin`, `stdout`, `stderr`;
- `fd ≥ 3` correspond to open OS descriptors tracked in `OSState.openFds`;
- `fd = -2` corresponds to in-memory `fmemopen` (and in-memory `tmpfile`) streams backed by
  `os.extBytes["__fmem_{bid}"]` and `os.extVals["__fmembuf_{bid}"] = [bufVal, cap]`;
- `fd = -1` marks a closed `.global` standard stream.
-/

namespace Libc

open Core Semantics

/-- Parse a C11/POSIX `fopen` mode string into a bitmask:
bit 0 = read, bit 1 = write, bit 2 = append, bit 3 = truncate. -/
private def modeFlags (modeBs : List UInt8) : Option Int :=
  match modeBs with
  | [] => none
  | c :: rest =>
    let hasPlus := rest.contains 43 -- '+'
    if c == 114 then some (if hasPlus then 3 else 1)        -- 'r'
    else if c == 119 then some (if hasPlus then 11 else 10) -- 'w'
    else if c == 97 then some (if hasPlus then 7 else 6)    -- 'a'
    else none

/-- Validate a `FILE*` pointer and retrieve `(bid, fd, fl, pos, eof, err, ungetc)` if live. -/
private def lookupLiveStream (m : Mem) (os : OSState) :
    Val → Option (BlockId × Int × Int × Int × Int × Int × Int)
  | .ptr bs off _ =>
    if off == 0 && (m.blocks bs).isSome then
      match lookupFileMeta os bs with
      | some (fd, fl, pos, eof, err, ung) =>
        if fd == (-1 : Int) then none else some (bs, fd, fl, pos, eof, err, ung)
      | none => none
    else none
  | _ => none

/-- Allocate an 8-byte `FILE` handle in `.customHeap "FILE"` and initialize its metadata. -/
def allocFileStream (o : Oracle) (fd fl pos : Int) (m : Mem) (os : OSState) :
    Option (Val × Mem × OSState) :=
  match allocRawBlock o 0 8 (by decide) .rw (.customHeap "FILE") (List.replicate 8 (.byte 0)) m with
  | some (.ptr bid off sub, m') =>
    let os' := storeFileMeta os bid fd fl pos 0 0 (-1)
    some (.ptr bid off sub, m', os')
  | _ => none

/-- Take up to `limit` bytes from `bs`, stopping right after the first occurrence of `delim`.
Returns `(taken, hitDelim)`. -/
private def takeUntilDelim (delim : UInt8) : Nat → List UInt8 → List UInt8 × Bool
  | 0, _ => ([], false)
  | _, [] => ([], false)
  | n + 1, b :: rest =>
    if b == delim then ([b], true)
    else
      let (tail, hit) := takeUntilDelim delim n rest
      (b :: tail, hit)

/-- Splice `data` at offset `pos` into `cur`, zero-padding any gap past the prior end. -/
private def spliceBytes (cur : List UInt8) (pos : Nat) (data : List UInt8) : List UInt8 :=
  if pos ≤ cur.length then
    cur.take pos ++ data ++ cur.drop (pos + data.length)
  else
    cur ++ List.replicate (pos - cur.length) 0 ++ data

/-- Flush an `fmemopen` stream's bytes back into its caller-supplied buffer when writable. -/
private def flushFmem (m : Mem) (os : OSState) (bs : BlockId) (fl : Int) : Option Mem :=
  if (fl.toNat &&& 2) == 0 then some m
  else
    match getExtVals os s!"__fmembuf_{bs}" with
    | [.ptr bb ob sb, .int .u64 cap] =>
      let cur := (getExtBytes os s!"__fmem_{bs}").getD []
      let toFlush :=
        if cur.length < cap.toNat then cur ++ [0]
        else cur.take cap.toNat
      if toFlush.isEmpty then some m
      else m.writeBytes bb ob sb (toFlush.map MemByte.byte)
    | _ => some m

/-- Extract initial bytes and starting position for `fmemopen` with a caller-supplied buffer. -/
private def fmemInitBytes (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (sz : Nat) (fl : Int) : Option (List UInt8 × Int) :=
  let isTrunc := (fl.toNat &&& 8) != 0
  let isAppend := (fl.toNat &&& 4) != 0
  let isWrite := (fl.toNat &&& 2) != 0
  if sz == 0 then
    if liveOrNull m (.ptr b off sub) then some ([], 0) else none
  else if isTrunc then
    if writableAt m (.ptr b off sub) sz then some ([], 0) else none
  else
    let accessOk :=
      if isWrite then writableAt m (.ptr b off sub) sz
      else readableAt m (.ptr b off sub) sz
    if !accessOk then none
    else
      let bytes? : Option (List UInt8) :=
        match (m.readBytes b off sub sz).bind (memBytesConcrete m) with
        | some bs => some bs
        | none => strnBytes m b off sub sz 0
      bytes?.map fun bs =>
        if isAppend then
          match bs.findIdx? (· == 0) with
          | some idx => (bs.take idx, (idx : Int))
          | none => (bs, (bs.length : Int))
        else
          (bs, 0)

/-- Read up to `want` bytes from a live stream (honoring `ungetc`, optional delimiter,
`fmemopen` backing bytes, and oracle bytes for OS descriptors).
Returns `(bytesRead, hadError, m', os')`. -/
private def readStreamBytes (o : Oracle) (m : Mem) (os : OSState)
    (bid : BlockId) (fd fl pos eof err ung : Int) (want : Nat) (delim? : Option UInt8) :
    List UInt8 × Bool × Mem × OSState :=
  if want == 0 then ([], false, m, os)
  else
    let (gotUng, rem) : List UInt8 × Nat :=
      if ung ≥ 0 then
        let ub := UInt8.ofNat (ung.toNat % 256)
        let hit := match delim? with | some d => ub == d | none => false
        ([ub], if hit then 0 else want - 1)
      else ([], want)
    if rem == 0 then
      let os' := storeFileMeta os bid fd fl pos eof err (-1)
      (gotUng, false, m, os')
    else if fd == (-2 : Int) then
      let cur := (getExtBytes os s!"__fmem_{bid}").getD []
      let avail := cur.drop pos.toNat
      let (chunk, hitDelim) :=
        match delim? with
        | none => (avail.take rem, false)
        | some d => takeUntilDelim d rem avail
      let hitEof := decide (chunk.length < rem) && !hitDelim
      let newPos : Int := pos + (chunk.length : Int)
      let newEof : Int := if hitEof then 1 else eof
      let os' := storeFileMeta os bid fd fl newPos newEof err (-1)
      (gotUng ++ chunk, false, m, os')
    else if fd ≥ 0 then
      if o.fail then
        let os' := storeFileMeta os bid fd fl pos eof 1 (-1)
        (gotUng, true, setErrno m os' (oracleErrno o errnoEIO), os')
      else
        let (chunk, hitDelim) :=
          match delim? with
          | none => (o.bytes.take rem, false)
          | some d => takeUntilDelim d rem o.bytes
        let hitEof := decide (chunk.length < rem) && !hitDelim
        let newPos : Int := pos + (chunk.length : Int)
        let newEof : Int := if hitEof then 1 else eof
        let os' := storeFileMeta os bid fd fl newPos newEof err (-1)
        (gotUng ++ chunk, false, m, os')
    else
      let os' := storeFileMeta os bid fd fl pos eof 1 (-1)
      ([], true, setErrno m os' errnoEBADF, os')

/-- Write concrete bytes to a live stream (`stdoutBuf`, `stderrBuf`, `fmemopen`, or OS fd).
Returns `(bytesWritten, m', os')`. -/
private def writeStreamBytes (o : Oracle) (m : Mem) (os : OSState)
    (bid : BlockId) (fd fl pos eof err : Int) (data : List UInt8) :
    Nat × Mem × OSState :=
  if data.isEmpty then (0, m, os)
  else if fd == (1 : Int) then
    if o.fail then
      let os' := storeFileMeta os bid fd fl pos eof 1 (-1)
      (0, setErrno m os' (oracleErrno o errnoEIO), os')
    else
      let os1 := appendStdioStdout os data
      let os2 := storeFileMeta os1 bid fd fl (pos + (data.length : Int)) eof err (-1)
      (data.length, m, os2)
  else if fd == (2 : Int) then
    if o.fail then
      let os' := storeFileMeta os bid fd fl pos eof 1 (-1)
      (0, setErrno m os' (oracleErrno o errnoEIO), os')
    else
      let os1 := appendStderr os data
      let os2 := storeFileMeta os1 bid fd fl (pos + (data.length : Int)) eof err (-1)
      (data.length, m, os2)
  else if fd == (-2 : Int) then
    let cap : Nat :=
      match getExtVals os s!"__fmembuf_{bid}" with
      | [_, .int .u64 c] => c.toNat
      | _ => 0
    let cur := (getExtBytes os s!"__fmem_{bid}").getD []
    let writePos : Nat := if (fl.toNat &&& 4) != 0 then cur.length else pos.toNat
    if writePos ≥ cap then
      let os' := storeFileMeta os bid fd fl (writePos : Int) eof 1 (-1)
      (0, setErrno m os' errnoENOSPC, os')
    else
      let avail := cap - writePos
      let toWrite := data.take avail
      let cur' := spliceBytes cur writePos toWrite
      let os1 := setExtBytes os s!"__fmem_{bid}" cur'
      let shortWrite : Bool := decide (toWrite.length < data.length)
      let newErr : Int := if shortWrite then 1 else err
      let os2 := storeFileMeta os1 bid fd fl ((writePos + toWrite.length : Nat) : Int) eof newErr (-1)
      let m' := if shortWrite then setErrno m os2 errnoENOSPC else m
      (toWrite.length, m', os2)
  else if fd ≥ 3 then
    if o.fail then
      let os' := storeFileMeta os bid fd fl pos eof 1 (-1)
      (0, setErrno m os' (oracleErrno o errnoEIO), os')
    else
      let os' := storeFileMeta os bid fd fl (pos + (data.length : Int)) eof err (-1)
      (data.length, m, os')
  else
    let os' := storeFileMeta os bid fd fl pos eof 1 (-1)
    (0, setErrno m os' errnoEBADF, os')

/-- Read current `errno` integer from `os.errnoBlk`. -/
private def readErrno (m : Mem) (os : OSState) : Int :=
  match m.blocks os.errnoBlk with
  | some blk => (readLeI32 m os.errnoBlk 0 (Mem.fullSubObj blk)).getD 0
  | none => 0

/-- Standard Linux `strerror` messages for `perror`. -/
private def errnoMessage (e : Int) : String :=
  if e == 0 then "Success"
  else if e == errnoEPERM then "Operation not permitted"
  else if e == errnoENOENT then "No such file or directory"
  else if e == errnoESRCH then "No such process"
  else if e == errnoEINTR then "Interrupted system call"
  else if e == errnoEIO then "Input/output error"
  else if e == errnoEBADF then "Bad file descriptor"
  else if e == errnoEAGAIN then "Resource temporarily unavailable"
  else if e == errnoENOMEM then "Cannot allocate memory"
  else if e == errnoEACCES then "Permission denied"
  else if e == errnoEFAULT then "Bad address"
  else if e == errnoEBUSY then "Device or resource busy"
  else if e == errnoEEXIST then "File exists"
  else if e == errnoENOTDIR then "Not a directory"
  else if e == errnoEISDIR then "Is a directory"
  else if e == errnoEINVAL then "Invalid argument"
  else if e == errnoEMFILE then "Too many open files"
  else if e == errnoENOTTY then "Inappropriate ioctl for device"
  else if e == errnoENOSPC then "No space left on device"
  else if e == errnoESPIPE then "Illegal seek"
  else if e == errnoEPIPE then "Broken pipe"
  else if e == errnoERANGE then "Numerical result out of range"
  else if e == errnoENOSYS then "Function not implemented"
  else if e == errnoEAFNOSUPPORT then "Address family not supported by protocol"
  else if e == errnoECONNRESET then "Connection reset by peer"
  else if e == errnoENOBUFS then "No buffer space available"
  else if e == errnoEISCONN then "Transport endpoint is already connected"
  else if e == errnoENOTCONN then "Transport endpoint is not connected"
  else if e == errnoETIMEDOUT then "Connection timed out"
  else if e == errnoECONNREFUSED then "Connection refused"
  else if e == errnoEINPROGRESS then "Operation now in progress"
  else s!"Unknown error {e}"

/-- `fopen` / `fopen64`: validate path and mode strings, allocate a fresh OS fd and `FILE*`. -/
def fopen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bp op sp, .ptr bm om sm] =>
    match cstrBytes m bp op sp false, cstrBytes m bm om sm false with
    | some _, some modeBs =>
      match modeFlags modeBs with
      | none => .ok .null (setErrno m os errnoEINVAL) os
      | some fl =>
        if o.fail then
          .ok .null (setErrno m os (oracleErrno o errnoENOENT)) os
        else
          let fd := openResult o os
          if fd.toInt < 0 then
            .ok .null (setErrno m os (oracleErrno o errnoEMFILE)) os
          else
            let os1 := { os with openFds := fd :: os.openFds }
            match allocFileStream o fd.toInt fl 0 m os1 with
            | some (ptr, m', os2) => .ok ptr m' os2
            | none => .ok .null (setErrno m os errnoENOMEM) os
    | _, _ => .ub
  | _ => .ub

/-- `fdopen`: associate a `FILE*` stream with an existing open file descriptor. -/
def fdopen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bm om sm] =>
    match cstrBytes m bm om sm false with
    | some modeBs =>
      match modeFlags modeBs with
      | none => .ok .null (setErrno m os errnoEINVAL) os
      | some fl =>
        if !os.openFds.contains (Int32.ofInt fd.toInt) then
          .ok .null (setErrno m os errnoEBADF) os
        else if o.fail then
          .ok .null (setErrno m os (oracleErrno o errnoENOMEM)) os
        else
          match allocFileStream o fd.toInt fl 0 m os with
          | some (ptr, m', os') => .ok ptr m' os'
          | none => .ok .null (setErrno m os errnoENOMEM) os
    | none => .ub
  | _ => .ub

/-- `freopen` / `freopen64`: redirect an existing live `FILE*` stream to a new path or mode. -/
def freopen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [pathVal, .ptr bm om sm, streamVal] =>
    match cstrBytes m bm om sm false, lookupLiveStream m os streamVal with
    | some modeBs, some (bs, oldFd, _, oldPos, _, _, _) =>
      match modeFlags modeBs with
      | none => .ok .null (setErrno m os errnoEINVAL) os
      | some fl =>
        match pathVal with
        | .null =>
          if o.fail then .ok .null (setErrno m os (oracleErrno o errnoEINVAL)) os
          else
            let os' := storeFileMeta os bs oldFd fl oldPos 0 0 (-1)
            .ok streamVal m os'
        | .ptr bp op sp =>
          match cstrBytes m bp op sp false with
          | none => .ub
          | some _ =>
            let os1 :=
              if oldFd == (-2 : Int) then
                dropExtVals (dropExtBytes os s!"__fmem_{bs}") s!"__fmembuf_{bs}"
              else if oldFd ≥ 3 then
                { os with openFds := os.openFds.erase (Int32.ofInt oldFd) }
              else os
            if o.fail then
              .ok .null (setErrno m os1 (oracleErrno o errnoENOENT)) os1
            else
              let newFd := openResult o os1
              if newFd.toInt < 0 then
                .ok .null (setErrno m os1 (oracleErrno o errnoEMFILE)) os1
              else
                let os2 := { os1 with openFds := newFd :: os1.openFds }
                let os3 := storeFileMeta os2 bs newFd.toInt fl 0 0 0 (-1)
                .ok streamVal m os3
        | _ => .ub
    | _, _ => .ub
  | _ => .ub

/-- `fmemopen`: open an in-memory `FILE*` stream (`fd = -2`) backed by `os.extBytes`. -/
def fmemopen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [bufVal, .int .u64 size, .ptr bm om sm] =>
    match cstrBytes m bm om sm false with
    | none => .ub
    | some modeBs =>
      match modeFlags modeBs with
      | none => .ok .null (setErrno m os errnoEINVAL) os
      | some fl =>
        let init? : Option (List UInt8 × Int) :=
          match bufVal with
          | .null => some ([], 0)
          | .ptr bb ob sb => fmemInitBytes m bb ob sb size.toNat fl
          | _ => none
        match init? with
        | none => .ub
        | some (initBs, initPos) =>
          if o.fail then
            .ok .null (setErrno m os (oracleErrno o errnoENOMEM)) os
          else
            match allocFileStream o (-2) fl initPos m os with
            | some (.ptr bid off sub, m', os1) =>
              let os2 := setExtBytes os1 s!"__fmem_{bid}" initBs
              let os3 := setExtVals os2 s!"__fmembuf_{bid}" [bufVal, .int .u64 size]
              .ok (.ptr bid off sub) m' os3
            | _ => .ok .null (setErrno m os errnoENOMEM) os
  | _ => .ub

/-- `fclose`: flush and release a `FILE*` stream, freeing `.customHeap "FILE"` or marking `.global` closed. -/
def fclose (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bs, fd, fl, _, _, _, _) =>
      let flushed? : Option (Mem × OSState) :=
        if fd == (-2 : Int) then
          (flushFmem m os bs fl).map fun m1 =>
            (m1, dropExtVals (dropExtBytes os s!"__fmem_{bs}") s!"__fmembuf_{bs}")
        else if fd == (1 : Int) then
          some (m, flushStdioStdout os)
        else if fd ≥ 3 then
          some (m, { os with openFds := os.openFds.erase (Int32.ofInt fd) })
        else
          some (m, os)
      match flushed? with
      | none => .ub
      | some (m1, os1) =>
        match m1.blocks bs with
        | some blk =>
          if blk.domain == .customHeap "FILE" then
            match m1.freeInDomain bs (.customHeap "FILE") with
            | none => .ub
            | some m2 =>
              let os2 := dropExtVals os1 s!"__file_{bs}"
              if o.fail then
                .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m2 os2 (oracleErrno o errnoEIO)) os2
              else .ok (.int .i32 0) m2 os2
          else if blk.domain == .global then
            let os2 := storeFileMeta os1 bs (-1) 0 0 0 0 (-1)
            if o.fail then
              .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m1 os2 (oracleErrno o errnoEIO)) os2
            else .ok (.int .i32 0) m1 os2
          else .ub
        | none => .ub
  | _ => .ub

/-- `fread`: read up to `nmemb` items of size `sz` from a live `FILE*` stream into `dst`. -/
def fread (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [dst, .int .u64 sz, .int .u64 nmemb, streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bs, fd, fl, pos, eof, err, ung) =>
      let tot := sz.toNat * nmemb.toNat
      if tot == 0 then
        if liveOrNull m dst then .ok (.int .u64 0) m os else .ub
      else
        match dst with
        | .ptr bd od sd =>
          if !writableAt m dst tot then .ub
          else
            let (got, _, m1, os1) := readStreamBytes o m os bs fd fl pos eof err ung tot none
            let m2? : Option Mem :=
              if got.isEmpty then some m1
              else m1.writeBytes bd od sd (got.map MemByte.byte)
            match m2? with
            | some m2 => .ok (.int .u64 (BitVec.ofNat 64 (got.length / sz.toNat))) m2 os1
            | none => .ub
        | _ => .ub
  | _ => .ub

/-- `fwrite`: write `nmemb` concrete items of size `sz` from `src` to a live `FILE*` stream. -/
def fwrite (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [src, .int .u64 sz, .int .u64 nmemb, streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bs, fd, fl, pos, eof, err, _) =>
      let tot := sz.toNat * nmemb.toNat
      if tot == 0 then
        if liveOrNull m src then .ok (.int .u64 0) m os else .ub
      else
        match src with
        | .ptr bsrc osrc ssrc =>
          match (m.readBytes bsrc osrc ssrc tot).bind (memBytesConcrete m) with
          | none => .ub
          | some data =>
            let (written, m1, os1) := writeStreamBytes o m os bs fd fl pos eof err data
            .ok (.int .u64 (BitVec.ofNat 64 (written / sz.toNat))) m1 os1
        | _ => .ub
  | _ => .ub

/-- `fputs`: write a NUL-terminated string (without its NUL) to a live `FILE*` stream. -/
def fputs (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss, streamVal] =>
    match cstrBytes m bs os_ ss false, lookupLiveStream m os streamVal with
    | some data, some (bid, fd, fl, pos, eof, err, _) =>
      if data.isEmpty then .ok (.int .i32 0) m os
      else
        let (written, m1, os1) := writeStreamBytes o m os bid fd fl pos eof err data
        if written == data.length then .ok (.int .i32 0) m1 os1
        else .ok (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1
    | _, _ => .ub
  | _ => .ub

/-- `fputc`: write `(unsigned char)c` to a live `FILE*` stream. -/
def fputc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c, streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, eof, err, _) =>
      let uc := UInt8.ofNat (c.toNat % 256)
      let (written, m1, os1) := writeStreamBytes o m os bid fd fl pos eof err [uc]
      if written == 1 then .ok (.int .i32 (BitVec.ofNat 32 uc.toNat)) m1 os1
      else .ok (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1
  | _ => .ub

/-- `putc`: stream character output (identical to `fputc`). -/
def putc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  fputc o args m os

/-- `putchar`: write `(unsigned char)c` to `stdout`. -/
def putchar (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c] =>
    if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEIO)) os
    else
      let uc := UInt8.ofNat (c.toNat % 256)
      .ok (.int .i32 (BitVec.ofNat 32 uc.toNat)) m (appendStdioStdout os [uc])
  | _ => .ub

/-- `puts`: write a NUL-terminated string followed by `'\n'` to `stdout`. -/
def puts (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    match cstrBytes m bs os_ ss false with
    | none => .ub
    | some data =>
      if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEIO)) os
      else
        .ok (.int .i32 0) m (appendStdioStdout os (data ++ [10]))
  | _ => .ub

/-- `fgets`: read at most `n - 1` bytes stopping after `'\n'`, NUL-terminate into `dst`. -/
def fgets (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bd od sd, .int .i32 n, streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, eof, err, ung) =>
      if n.toInt ≤ 0 then .ub
      else
        let cap := n.toInt.toNat
        if !writableAt m (.ptr bd od sd) cap then .ub
        else if cap == 1 then
          match m.writeBytes bd od sd [.byte 0] with
          | some m' => .ok (.ptr bd od sd) m' os
          | none => .ub
        else
          let (got, hadErr, m1, os1) :=
            readStreamBytes o m os bid fd fl pos eof err ung (cap - 1) (some 10)
          if hadErr || got.isEmpty then .ok .null m1 os1
          else
            match m1.writeBytes bd od sd ((got ++ [0]).map MemByte.byte) with
            | some m2 => .ok (.ptr bd od sd) m2 os1
            | none => .ub
  | _ => .ub

/-- `fgetc`: read one unsigned byte from a live `FILE*` stream or return `EOF` (`-1`). -/
def fgetc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, eof, err, ung) =>
      let (got, hadErr, m1, os1) := readStreamBytes o m os bid fd fl pos eof err ung 1 none
      match got with
      | [b] =>
        if hadErr then .ok (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1
        else .ok (.int .i32 (BitVec.ofNat 32 b.toNat)) m1 os1
      | _ => .ok (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1
  | _ => .ub

/-- `getc`: stream character input (identical to `fgetc`). -/
def getc (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  fgetc o args m os

/-- `ungetc`: push back one byte onto a live `FILE*` stream and clear its EOF indicator. -/
def ungetc (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 c, streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, _, err, _) =>
      if c.toInt == (-1 : Int) then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) m os
      else
        let uc := c.toNat % 256
        let os' := storeFileMeta os bid fd fl pos 0 err (uc : Int)
        .ok (.int .i32 (BitVec.ofNat 32 uc)) m os'
  | _ => .ub

/-- `fseek`: reposition a live `FILE*` stream (`SEEK_SET=0`, `SEEK_CUR=1`, `SEEK_END=2`),
clearing EOF and `ungetc`. -/
def fseek (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal, .int .i64 offset, .int .i32 whence] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, _, err, ung) =>
      let w := whence.toInt
      if w != (0 : Int) && w != (1 : Int) && w != (2 : Int) then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEINVAL) os
      else
        let curPos : Int := if ung ≥ 0 ∧ pos > 0 then pos - 1 else pos
        if fd == (-2 : Int) then
          let cur := (getExtBytes os s!"__fmem_{bid}").getD []
          let basePos : Int :=
            if w == (0 : Int) then 0
            else if w == (1 : Int) then curPos
            else (cur.length : Int)
          let newPos := basePos + offset.toInt
          if newPos < 0 then
            .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEINVAL) os
          else
            let os' := storeFileMeta os bid fd fl newPos 0 err (-1)
            .ok (.int .i32 0) m os'
        else if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoESPIPE)) os
        else
          let newPos? : Option Int :=
            if w == (0 : Int) then
              if offset.toInt < 0 then none
              else some (if o.num > 0 then o.num else offset.toInt)
            else if w == (1 : Int) then
              let cand := curPos + offset.toInt
              if o.num > 0 then some o.num
              else if cand < 0 then none
              else some cand
            else
              some (max (0 : Int) o.num)
          match newPos? with
          | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEINVAL) os
          | some newPos =>
            let os' := storeFileMeta os bid fd fl newPos 0 err (-1)
            .ok (.int .i32 0) m os'
  | _ => .ub

/-- `fseeko`: POSIX 64-bit stream seek (identical to `fseek` on LP64). -/
def fseeko (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  fseek o args m os

/-- `fseeko64`: LFS64 stream seek (identical to `fseek` on LP64). -/
def fseeko64 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  fseek o args m os

/-- `ftell`: return the current byte offset of a live `FILE*` stream. -/
def ftell (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (_, fd, _, pos, _, _, ung) =>
      let curPos : Int := if ung ≥ 0 ∧ pos > 0 then pos - 1 else pos
      if fd == (-2 : Int) then
        .ok (.int .i64 (BitVec.ofInt 64 curPos)) m os
      else if o.fail then
        .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os (oracleErrno o errnoESPIPE)) os
      else
        let res : Int := if o.num > 0 then o.num else curPos
        .ok (.int .i64 (BitVec.ofInt 64 res)) m os
  | _ => .ub

/-- `ftello`: POSIX 64-bit stream position query (identical to `ftell` on LP64). -/
def ftello (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  ftell o args m os

/-- `rewind`: reset stream position to `0` and clear EOF, error, and `ungetc` state. -/
def rewind (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, _, _, _, _) =>
      .ok .void m (storeFileMeta os bid fd fl 0 0 0 (-1))
  | _ => .ub

/-- `fflush`: flush a live `FILE*` stream (or all streams when `NULL`). -/
def fflush (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.null] =>
    let os1 := flushStdioStdout os
    if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os1 (oracleErrno o errnoEIO)) os1
    else .ok (.int .i32 0) m os1
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, _, _, _, _) =>
      let os1 := if fd == (1 : Int) then flushStdioStdout os else os
      let m1? : Option Mem :=
        if fd == (-2 : Int) then flushFmem m os1 bid fl else some m
      match m1? with
      | none => .ub
      | some m1 =>
        if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m1 os1 (oracleErrno o errnoEIO)) os1
        else .ok (.int .i32 0) m1 os1
  | _ => .ub

/-- `feof`: return the EOF indicator of a live `FILE*` stream. -/
def feof (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (_, _, _, _, eof, _, _) => .ok (.int .i32 (BitVec.ofInt 32 eof)) m os
  | _ => .ub

/-- `ferror`: return the error indicator of a live `FILE*` stream. -/
def ferror (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (_, _, _, _, _, err, _) => .ok (.int .i32 (BitVec.ofInt 32 err)) m os
  | _ => .ub

/-- `clearerr`: clear EOF and error indicators on a live `FILE*` stream. -/
def clearerr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, _, _, ung) =>
      .ok .void m (storeFileMeta os bid fd fl pos 0 0 ung)
  | _ => .ub

/-- `fileno`: return the underlying OS file descriptor of a `FILE*` stream, or `-1` with `EBADF`. -/
def fileno (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (_, fd, _, _, _, _, _) =>
      if fd < 0 then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEBADF) os
      else
        .ok (.int .i32 (BitVec.ofInt 32 fd)) m os
  | _ => .ub

/-- `setvbuf`: validate live stream, buffering mode (`_IOFBF`/`_IOLBF`/`_IONBF`), and optional buffer. -/
def setvbuf (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal, bufVal, .int .i32 mode, .int .u64 size] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (_, fd, _, _, _, _, _) =>
      let mVal := mode.toInt
      if mVal != (0 : Int) && mVal != (1 : Int) && mVal != (2 : Int) then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEINVAL) os
      else
        let bufOk :=
          match bufVal with
          | .null => true
          | .ptr _ _ _ => if size.toNat == 0 then liveOrNull m bufVal else writableAt m bufVal size.toNat
          | _ => false
        if !bufOk then .ub
        else if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoENOMEM)) os
        else
          let os1 :=
            if fd == (1 : Int) then
              if mVal == (2 : Int) then setExtVals (flushStdioStdout os) "__stdout_unbuf" [.bool true]
              else setExtVals os "__stdout_unbuf" [.bool false]
            else os
          .ok (.int .i32 0) m os1
  | _ => .ub

/-- `setbuf`: validate live stream and optional caller-supplied buffer. -/
def setbuf (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [streamVal, bufVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (_, fd, _, _, _, _, _) =>
      let bufOk :=
        match bufVal with
        | .null => true
        | .ptr _ _ _ => writableAt m bufVal 1
        | _ => false
      if !bufOk then .ub
      else
        let os1 :=
          if fd == (1 : Int) then
            if bufVal == .null then setExtVals (flushStdioStdout os) "__stdout_unbuf" [.bool true]
            else setExtVals os "__stdout_unbuf" [.bool false]
          else os
        .ok .void m os1
  | _ => .ub

/-- `getdelim`: read a delimited record from a live `FILE*`, growing `*lineptr` in `.libcHeap`. -/
def getdelim (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [linepVal, nVal, .int .i32 delim, streamVal] =>
    match lookupLiveStream m os streamVal with
    | none => .ub
    | some (bid, fd, fl, pos, eof, err, ung) =>
      match linepVal, nVal with
      | .null, _ | _, .null =>
        .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os errnoEINVAL) os
      | .ptr bLinep oLinep sLinep, .ptr bN oN sN =>
        if !(writableAt m linepVal 8 && writableAt m nVal 8) then .ub
        else
          match readPtrAt m bLinep oLinep sLinep, readLeU64 m bN oN sN with
          | some curPtr, some curCap =>
            let ptrShapeOk :=
              match curPtr with
              | .null => true
              | .ptr _ _ _ => true
              | _ => false
            if !ptrShapeOk then .ub
            else
              let delimByte := UInt8.ofNat (delim.toNat % 256)
              let ungExtra : Nat := if ung ≥ 0 then 1 else 0
              let want : Nat :=
                if fd == (-2 : Int) then
                  let cur := (getExtBytes os s!"__fmem_{bid}").getD []
                  (cur.length - pos.toNat) + ungExtra + 1
                else
                  o.bytes.length + ungExtra + 1
              let (got, hadErr, m1, os1) :=
                readStreamBytes o m os bid fd fl pos eof err ung want (some delimByte)
              if hadErr || got.isEmpty then
                .ok (.int .i64 (BitVec.ofInt 64 (-1))) m1 os1
              else
                let need := got.length + 1
                let reuseOk : Bool :=
                  match curPtr with
                  | .ptr _ _ _ => decide (curCap ≥ need) && writableAt m1 curPtr need
                  | _ => false
                if reuseOk then
                  match curPtr with
                  | .ptr pb po ps =>
                    match m1.writeBytes pb po ps ((got ++ [0]).map MemByte.byte) with
                    | some m2 => .ok (.int .i64 (BitVec.ofNat 64 got.length)) m2 os1
                    | none => .ub
                  | _ => .ub
                else
                  let oldBid? : Option (Option BlockId) :=
                    match curPtr with
                    | .null => some none
                    | .ptr pb po _ =>
                      if po == 0 then
                        match m1.blocks pb with
                        | some blk => if blk.domain == .libcHeap then some (some pb) else none
                        | none => none
                      else none
                    | _ => none
                  match oldBid? with
                  | none => .ub
                  | some oldOpt =>
                    if o.fail then
                      .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m1 os1 errnoENOMEM) os1
                    else
                      let newCap := max (120 : Nat) need
                      let initBs :=
                        (got ++ [0]).map MemByte.byte ++ List.replicate (newCap - need) (.byte 0)
                      match allocRawBlock o 0 16 (by decide) .rw .libcHeap initBs m1 with
                      | none =>
                        .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m1 os1 errnoENOMEM) os1
                      | some (newPtr, m2) =>
                        let m3? : Option Mem :=
                          match oldOpt with
                          | none => some m2
                          | some pb => m2.freeInDomain pb .libcHeap
                        match m3? with
                        | none => .ub
                        | some m3 =>
                          match writePtrAt m3 bLinep oLinep sLinep newPtr with
                          | none => .ub
                          | some m4 =>
                            match m4.writeBytes bN oN sN (leU64 newCap) with
                            | none => .ub
                            | some m5 =>
                              .ok (.int .i64 (BitVec.ofNat 64 got.length)) m5 os1
          | _, _ => .ub
      | _, _ => .ub
  | _ => .ub

/-- `getline`: read a `'\n'`-terminated line from a live `FILE*` stream. -/
def getline (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [linepVal, nVal, streamVal] =>
    getdelim o [linepVal, nVal, .int .i32 (BitVec.ofNat 32 10), streamVal] m os
  | _ => .ub

/-- `perror`: write optional prefix, `": "`, current `errno` description, and `"\n"` to `stderr`. -/
def perror (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  let msg := errnoMessage (readErrno m os)
  match args with
  | [.null] =>
    .ok .void m (appendStderr os (stringToBytes (msg ++ "\n")))
  | [.ptr bp op sp] =>
    match cstrBytes m bp op sp false with
    | none => .ub
    | some pfx =>
      let line :=
        if pfx.isEmpty then stringToBytes (msg ++ "\n")
        else pfx ++ stringToBytes (": " ++ msg ++ "\n")
      .ok .void m (appendStderr os line)
  | _ => .ub

/-- `tmpfile`: allocate a temporary read/write `FILE*` stream (OS fd or in-memory when `o.num < 0`). -/
def tmpfile (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [] =>
    if o.fail then
      .ok .null (setErrno m os (oracleErrno o errnoEIO)) os
    else if o.num < 0 then
      match allocFileStream o (-2) 11 0 m os with
      | some (.ptr bid off sub, m', os1) =>
        let os2 := setExtBytes os1 s!"__fmem_{bid}" []
        let os3 := setExtVals os2 s!"__fmembuf_{bid}" [.null, .int .u64 (BitVec.ofNat 64 (1 <<< 30))]
        .ok (.ptr bid off sub) m' os3
      | _ => .ok .null (setErrno m os errnoENOMEM) os
    else
      let fd := openResult o os
      if fd.toInt < 0 then
        .ok .null (setErrno m os (oracleErrno o errnoEMFILE)) os
      else
        let os1 := { os with openFds := fd :: os.openFds }
        match allocFileStream o fd.toInt 11 0 m os1 with
        | some (ptr, m', os2) => .ok ptr m' os2
        | none => .ok .null (setErrno m os errnoENOMEM) os
  | _ => .ub

end Libc
