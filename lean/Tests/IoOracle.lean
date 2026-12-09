import Core.Unit
import Semantics.Step
import Libc
import Tests.Run

/-!
# Real-OS Syscall Oracle Bridge (`Tests.IoOracle`)

Pure-Lean line-delimited ASCII RPC client bridging `Semantics.step` + `Libc.call` to an external
OS syscall host over `stdin`/`stdout`, without importing `Lean` or `Lean.Data.Json`.

- Pure-Lean libc calls (`malloc`, `free`, `memcpy`, `strcmp`, `snprintf`, `sscanf`, `qsort`,
  `regcomp`, `inet_pton`, `gmtime`, `strftime`, `pthread_*`, `fmemopen`, etc.) incur zero RPC
  roundtrips.
- OS-interacting syscalls emit a single `REQ <op> ...` line and parse the host's
  `RES <fail> <num> <i:...> <h:...> <b:...>` reply into a `Semantics.Oracle` passed directly to
  `Semantics.step`.
- Standard output (`fd = 1`), standard error (`fd = 2`), and `fprintf` output on `fd ≥ 3` are
  streamed post-step via `OUT <fd> h:<hex>` lines.
- `prepareProgram` initializes static `.rodata`, globals, and stdio streams once so
  `runWorkerLoop` can serve many `START` runs from a single snapshot.
-/

namespace Tests.IoOracle

open Core Semantics

/-! ## 1. Wire-Protocol Hex & Token Codecs -/

private def hexDigitByte (n : Nat) : UInt8 :=
  let d := n &&& 0xF
  UInt8.ofNat (if d < 10 then 48 + d else 87 + d)

private def hexNibble (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: rest => rest.foldl (init := x) fun acc s => acc ++ sep ++ s

private def stripLineEnd (s : String) : String :=
  let rec dropTrail : List UInt8 → List UInt8
    | 10 :: rest | 13 :: rest => dropTrail rest
    | xs => xs
  let bs := (dropTrail s.toUTF8.data.toList.reverse).reverse
  String.fromUTF8! (ByteArray.mk bs.toArray)

private def bytesToStringSafe (bs : List UInt8) : String :=
  match String.fromUTF8? (ByteArray.mk bs.toArray) with
  | some s => s
  | none => String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-- Encode raw bytes as lowercase hexadecimal (2 ASCII hex digits per byte). -/
def encodeHex (bs : List UInt8) : String :=
  let out := bs.foldl (init := ByteArray.empty) fun acc b =>
    (acc.push (hexDigitByte (b.toNat >>> 4))).push (hexDigitByte (b.toNat &&& 0xF))
  String.fromUTF8! out

/-- Encode a `ByteArray` into wire-protocol `h:<hex>` without intermediate `List` conversion. -/
private def fmtByteArray (ba : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2 + ba.size * 2)
  out := out.push 104 -- 'h'
  out := out.push 58  -- ':'
  for i in [:ba.size] do
    let b := ba.get! i
    out := out.push (hexDigitByte (b.toNat >>> 4))
    out := out.push (hexDigitByte (b.toNat &&& 0xF))
  return String.fromUTF8! out

/-- Decode a hexadecimal string (stripping an optional `"h:"` prefix) into bytes.
Returns `[]` on odd-length or non-hex input. -/
def decodeHex (s : String) : List UInt8 :=
  let raw := s.toUTF8.data.toList
  let bs :=
    match raw with
    | 104 :: 58 :: rest => rest -- strip "h:"
    | _ => raw
  let rec go (acc : List UInt8) : List UInt8 → List UInt8
    | [] => acc.reverse
    | hi :: lo :: rest =>
      match hexNibble hi, hexNibble lo with
      | some h, some l => go (UInt8.ofNat ((h <<< 4) ||| l) :: acc) rest
      | _, _ => []
    | [_] => []
  go [] bs

/-- Format a byte buffer token as `"h:<hex>"`. -/
def fmtBytes (bs : List UInt8) : String :=
  "h:" ++ encodeHex bs

/-- Format an optional byte buffer token as `"nil"` or `"h:<hex>"`. -/
def fmtOptBytes : Option (List UInt8) → String
  | none => "nil"
  | some bs => fmtBytes bs

/-- Format an integer list token as `"i:0"` or `"i:<cnt>:<a0>,<a1>,..."`. -/
def fmtInts (xs : List Int) : String :=
  if xs.isEmpty then "i:0"
  else s!"i:{xs.length}:" ++ joinWith "," (xs.map toString)

/-- Format a list of byte buffers as `"b:0"` or `"b:<cnt>:<hex0>:<hex1>:..."`. -/
def fmtBytesList (xss : List (List UInt8)) : String :=
  if xss.isEmpty then "b:0"
  else s!"b:{xss.length}:" ++ joinWith ":" (xss.map encodeHex)

private def parseIntsToken (s : String) : List Int :=
  match s.splitOn ":" with
  | ["i", cntStr, body] =>
    let cnt := cntStr.toNat?.getD 0
    if cnt == 0 || body.isEmpty then []
    else ((body.splitOn ",").take cnt).map fun tok => tok.toInt?.getD 0
  | _ => []

private def parseBytesToken (s : String) : List UInt8 :=
  if s == "nil" || s.isEmpty then []
  else decodeHex s

private def parseBytesListToken (s : String) : List (List UInt8) :=
  match s.splitOn ":" with
  | "b" :: cntStr :: items =>
    let cnt := cntStr.toNat?.getD 0
    if cnt == 0 then []
    else (items.take cnt).map decodeHex
  | _ => []

/-- Parse a host reply line `RES <fail:0|1> <num:int> <i:cnt:...> <h:bytes> <b:cnt:...>` into
a `Semantics.Oracle` using `base` for fresh block address allocation. -/
def parseResLine (line : String) (base : Nat → UInt64) : Oracle :=
  match (stripLineEnd line).splitOn " " with
  | "RES" :: failStr :: numStr :: numsStr :: bytesStr :: bytesListStr :: _ =>
    { base := base
      fail := failStr == "1"
      num := numStr.toInt?.getD 0
      nums := parseIntsToken numsStr
      bytes := parseBytesToken bytesStr
      bytesList := parseBytesListToken bytesListStr }
  | _ => { base := base, fail := true }

/-! ## 2. Pre-Initialized Program Snapshot (`PreparedProgram`) -/

/-- Pre-initialized program snapshot shared across multiple `START` invocations in worker mode. -/
structure PreparedProgram where
  prog : Core.Program
  entryFn : Core.FnDef
  globals : Semantics.GlobalAddrEnv
  baseMem : Semantics.Mem
  baseOs : Semantics.OSState

private def applyGlobalInitsDiag (prog : Program) (globals : GlobalAddrEnv) (m : Mem) :
    List GlobalDef → Except String Mem
  | [] => .ok m
  | g :: rest =>
    match g.init?, globals[g.sym]? with
    | some gi, some (bid, _) =>
      match Eval.evalGlobalInit prog globals m g.ty gi with
      | some bs =>
        match Tests.Run.setBlockInitBytes m bid bs with
        | some m' => applyGlobalInitsDiag prog globals m' rest
        | none => .error s!"global block missing for `{repr g.sym}`"
      | none => .error s!"global initializer UB on `{repr g.sym}` (ty={repr g.ty}, init={repr gi})"
    | some _, none => .error s!"global not allocated `{repr g.sym}` (ty={repr g.ty}, sz={sizeofTy prog.tags g.ty}, al={alignofTy prog.tags g.ty})"
    | none, _ => applyGlobalInitsDiag prog globals m rest

/-- Perform one-time static initialization of `.rodata` string literals, globals, global
initializers, `errno`, and standard I/O streams for `prog`. -/
def prepareProgram (prog : Core.Program) (fnSym : Core.SymRef := ⟨none, "main"⟩)
    (maxStackDepth : Nat := 256) : Except String PreparedProgram :=
  match prog.findFn? fnSym with
  | none => .error s!"entry function `{fnSym.name}` not found"
  | some fn =>
    let m0 := Mem.empty maxStackDepth
    let ⟨eba, ehpos, ehba, ehdisj⟩ := m0.pickBase 0x1000 4 4 (by decide)
    let (ebid, m1) := m0.alloc 4 4 .rw .global eba (fun _ => .byte 0)
      (by decide) (by decide) ehpos ehba ehdisj
    let m2 := Tests.Run.initStrPool m1 (Core.collectProgStrs prog)
    let allG := Core.allInitGlobals prog
    let (globals0, m3a) := Tests.Run.initGlobals prog.tags m2 {} allG
    match applyGlobalInitsDiag prog globals0 m3a allG with
    | .error msg => .error msg
    | .ok m3i =>
      let m3 := Tests.Run.sealGlobalConsts prog.tags globals0 m3i allG
      let os0 : OSState := { errnoBlk := ebid }
      let (globals, m4, os1) := Tests.Run.initStdioStreams globals0 m3 os0
      .ok { prog := prog, entryFn := fn, globals := globals, baseMem := m4, baseOs := os1 }

/-! ## 3. Memory Inspection Helpers & OS Syscall Request Builder -/

private def ptrAddOff (off : Int64) (delta : Nat) : Int64 :=
  Int64.ofInt (off.toInt + delta)

private def fdIsOpen (os : OSState) (fd : BitVec 32) : Bool :=
  os.openFds.contains (Int32.ofInt fd.toInt)

private def readOptCstr (m : Mem) : Val → Option (Option (List UInt8))
  | .null => some none
  | .ptr b off sub => (Libc.cstrBytes m b off sub false).map some
  | _ => none

private def readConcreteBytes (m : Mem) (v : Val) (len : Nat) : Option (List UInt8) :=
  if len == 0 then
    if Libc.liveOrNull m v then some [] else none
  else
    match v with
    | .ptr b off sub => (m.readBytes b off sub len).bind (Libc.memBytesConcrete m)
    | _ => none

private def memByteOrZero (m : Mem) : MemByte → UInt8
  | .byte x => x
  | .bits x mask => x &&& mask
  | .ptrFrag bid off _ idx =>
    match m.blocks bid with
    | some blk =>
      let addr : Nat := ((blk.baseAddr : Int) + off.toInt).toNat
      UInt8.ofNat ((addr >>> (8 * idx.val)) &&& 0xFF)
    | none => 0
  | .fnFrag _ _ _ => 0
  | .undef => 0

private def readStructBytes (m : Mem) (v : Val) (len : Nat) : Option (List UInt8) :=
  if len == 0 then
    if Libc.liveOrNull m v then some [] else none
  else
    match v with
    | .ptr b off sub => (m.readBytes b off sub len).map fun mbs => mbs.map (memByteOrZero m)
    | _ => none

private def readOptStructBytes (m : Mem) (v : Val) (len : Nat) : Option (Option (List UInt8)) :=
  match v with
  | .null => some none
  | .ptr _ _ _ => (readStructBytes m v len).map some
  | _ => none

private def readLeI16 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Int :=
  (Libc.readLeNat m b off sub 2).map fun u => (BitVec.ofNat 16 u).toInt

private def lookupStreamMeta (m : Mem) (os : OSState) :
    Val → Option (Int × Int × Int × Int × Int × Int)
  | .ptr bs off _ =>
    if off == 0 && (m.blocks bs).isSome then
      match Libc.lookupFileMeta os bs with
      | some (fd, fl, pos, eof, err, ung) =>
        if fd == (-1 : Int) then none else some (fd, fl, pos, eof, err, ung)
      | none => none
    else none
  | _ => none

private def collectSendIovecs (m : Mem) (bi : BlockId) (oi : Int64) (si : SubObj) :
    Nat → Nat → List (List UInt8) → Option (List UInt8)
  | 0, _, acc => some (acc.reverse.flatMap id)
  | n + 1, idx, acc =>
    match Libc.readPtrAt m bi (ptrAddOff oi (idx * 16)) si,
          Libc.readLeU64 m bi (ptrAddOff oi (idx * 16 + 8)) si with
    | some iovBase, some iovLen =>
      match readConcreteBytes m iovBase iovLen with
      | some chunk => collectSendIovecs m bi oi si n (idx + 1) (chunk :: acc)
      | none => none
    | _, _ => none

private def extractSendMsghdr (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) :
    Option (List UInt8 × Option (List UInt8) × Option (List UInt8)) := do
  let msgName ← Libc.readPtrAt m b off sub
  let nameLen ← Libc.readLeU32 m b (ptrAddOff off 8) sub
  let msgIov ← Libc.readPtrAt m b (ptrAddOff off 16) sub
  let iovLen ← Libc.readLeU64 m b (ptrAddOff off 24) sub
  let msgCtrl ← Libc.readPtrAt m b (ptrAddOff off 32) sub
  let ctrlLen ← Libc.readLeU64 m b (ptrAddOff off 40) sub
  if iovLen > 1024 then none
  else
    let nameBs? ←
      if nameLen == 0 || msgName == .null then some none
      else (readStructBytes m msgName nameLen).map some
    let ctrlBs? ←
      if ctrlLen == 0 || msgCtrl == .null then some none
      else (readStructBytes m msgCtrl ctrlLen).map some
    let data ←
      if iovLen == 0 then some ([] : List UInt8)
      else
        match msgIov with
        | .ptr bi oi si => collectSendIovecs m bi oi si iovLen 0 []
        | _ => none
    return (data, nameBs?, ctrlBs?)

private def collectSendMmsghdrs (m : Mem) (bv : BlockId) (ov : Int64) (sv : SubObj) :
    Nat → Nat → List (List UInt8) → List (List UInt8) →
    Option (List (List UInt8) × List (List UInt8))
  | 0, _, dAcc, nAcc => some (dAcc.reverse, nAcc.reverse)
  | r + 1, idx, dAcc, nAcc =>
    match extractSendMsghdr m bv (ptrAddOff ov (idx * 64)) sv with
    | some (data, nameBs?, _) =>
      collectSendMmsghdrs m bv ov sv r (idx + 1) (data :: dAcc) (nameBs?.getD [] :: nAcc)
    | none => none

private def sumIovecLens (m : Mem) (bi : BlockId) (oi : Int64) (si : SubObj) :
    Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | n + 1, idx, acc =>
    match Libc.readLeU64 m bi (ptrAddOff oi (idx * 16 + 8)) si with
    | some iovLen => sumIovecLens m bi oi si n (idx + 1) (min 65536 (acc + iovLen))
    | none => none

private def readPollPairs (m : Mem) (os : OSState) (fdsVal : Val) (nfds : Nat) : Option (List Int) :=
  let cnt := min nfds 1024
  if cnt == 0 then
    if Libc.liveOrNull m fdsVal then some [] else none
  else
    match fdsVal with
    | .ptr bf of_ sf =>
      let rec go (idx : Nat) : Nat → List Int → Option (List Int)
        | 0, acc => some acc.reverse
        | r + 1, acc =>
          match Libc.readLeI32 m bf (ptrAddOff of_ (idx * 8)) sf with
          | none => none
          | some fdVal =>
            if fdVal < 0 then
              let ev := (readLeI16 m bf (ptrAddOff of_ (idx * 8 + 4)) sf).getD 0
              go (idx + 1) r (ev :: fdVal :: acc)
            else if !os.openFds.contains (Int32.ofInt fdVal) then none
            else
              match readLeI16 m bf (ptrAddOff of_ (idx * 8 + 4)) sf with
              | some ev => go (idx + 1) r (ev :: fdVal :: acc)
              | none => none
      go 0 cnt []
    | _ => none

private def buildSelectReq? (isPselect : Bool) (nfds : BitVec 32)
    (rfds wfds efds tmoVal : Val) (m : Mem) : Option String :=
  if decide (nfds.toInt < (0 : Int)) || decide (nfds.toInt > (1024 : Int)) then none
  else
    let tmo? : Option (Int × Int × Int) :=
      match tmoVal with
      | .null => some (0, 0, 0)
      | .ptr bt ot st =>
        match Libc.readLeI64 m bt ot st, Libc.readLeI64 m bt (ptrAddOff ot 8) st with
        | some sec, some sub =>
          let usec := if isPselect then sub / 1000 else sub
          some (1, sec, usec)
        | _, _ => none
      | _ => none
    match readOptStructBytes m rfds 128, readOptStructBytes m wfds 128,
          readOptStructBytes m efds 128, tmo? with
    | some r?, some w?, some e?, some (hasTmo, sec, usec) =>
      some s!"REQ select {nfds.toInt} {fmtOptBytes r?} {fmtOptBytes w?} {fmtOptBytes e?} {hasTmo} {sec} {usec}"
    | _, _, _, _ => none

private def buildRecvmsgReq? (fd : BitVec 32) (bm : BlockId) (om : Int64) (sm : SubObj)
    (flags : BitVec 32) (m : Mem) (os : OSState) : Option String :=
  if !fdIsOpen os fd then none
  else do
    let msgName ← Libc.readPtrAt m bm om sm
    let nameLen ← Libc.readLeU32 m bm (ptrAddOff om 8) sm
    let msgIov ← Libc.readPtrAt m bm (ptrAddOff om 16) sm
    let iovLen ← Libc.readLeU64 m bm (ptrAddOff om 24) sm
    if iovLen > 1024 then none
    else
      let cap ←
        if iovLen == 0 then some (0 : Nat)
        else
          match msgIov with
          | .ptr bi oi si => sumIovecLens m bi oi si iovLen 0 0
          | _ => none
      let wantName : Nat := if msgName != .null && decide (nameLen > 0) then 1 else 0
      return s!"REQ recvmsg {fd.toInt} {min cap 65536} {wantName} {flags.toInt}"

/-- Build a `REQ <op> ...` line for OS-interacting external calls, or return `none` for
pure-Lean libc calls (which incur zero RPC roundtrips). -/
def buildReq? (fn : String) (args : List Val) (m : Mem) (os : OSState) : Option String :=
  match fn with
  -- File descriptors & stdio streams
  | "open" | "open64" =>
    match args with
    | .ptr bp op sp :: .int .i32 flags :: rest =>
      if Libc.openNeedsMode flags && !Libc.hasModeArg rest then none
      else
        (Libc.cstrBytes m bp op sp false).map fun pathBs =>
          let mode := (rest.head?.bind Libc.argAsInt?).getD 0
          s!"REQ open {fmtBytes pathBs} {flags.toInt} {mode}"
    | _ => none
  | "fopen" | "fopen64" =>
    match args with
    | [.ptr bp op sp, .ptr bm om sm] =>
      match Libc.cstrBytes m bp op sp false, Libc.cstrBytes m bm om sm false with
      | some pathBs, some modeBs => some s!"REQ fopen {fmtBytes pathBs} {fmtBytes modeBs}"
      | _, _ => none
    | _ => none
  | "freopen" | "freopen64" =>
    match args with
    | [.ptr bp op sp, .ptr bm om sm, .ptr bs _ _] =>
      match Libc.cstrBytes m bp op sp false, Libc.cstrBytes m bm om sm false with
      | some pathBs, some modeBs =>
        let oldFd : Int :=
          match Libc.lookupFileMeta os bs with
          | some (fd, _, _, _, _, _) => fd
          | none => -1
        some s!"REQ freopen {fmtBytes pathBs} {fmtBytes modeBs} {oldFd}"
      | _, _ => none
    | _ => none
  | "close" =>
    match args with
    | [.int .i32 fd] =>
      if decide (fd.toInt ≥ (3 : Int)) && fdIsOpen os fd then some s!"REQ close {fd.toInt}"
      else none
    | _ => none
  | "fclose" =>
    match args with
    | [streamVal] =>
      match lookupStreamMeta m os streamVal with
      | some (fd, _, _, _, _, _) =>
        if decide (fd ≥ (3 : Int)) then some s!"REQ close {fd}" else none
      | none => none
    | _ => none
  | "read" =>
    match args with
    | [.int .i32 fd, bufVal, .int .u64 cnt] =>
      if decide (fd.toInt ≥ (0 : Int)) && decide (cnt.toNat > 0) &&
         fdIsOpen os fd && Libc.writableAt m bufVal cnt.toNat then
        some s!"REQ read {fd.toInt} {min cnt.toNat 65536}"
      else none
    | _ => none
  | "fread" =>
    match args with
    | [dst, .int .u64 sz, .int .u64 nmemb, streamVal] =>
      let tot := sz.toNat * nmemb.toNat
      if tot == 0 || !Libc.writableAt m dst tot then none
      else
        match lookupStreamMeta m os streamVal with
        | some (fd, _, _, _, _, ung) =>
          let rem := if decide (ung ≥ (0 : Int)) then tot - 1 else tot
          if decide (fd ≥ (0 : Int)) && decide (rem > 0) then
            some s!"REQ read {fd} {min rem 65536}"
          else none
        | none => none
    | _ => none
  | "fgets" =>
    match args with
    | [dst, .int .i32 n, streamVal] =>
      if decide (n.toInt ≤ (1 : Int)) then none
      else
        let cap := n.toInt.toNat
        if !Libc.writableAt m dst cap then none
        else
          match lookupStreamMeta m os streamVal with
          | some (fd, _, _, _, _, ung) =>
            let maxN := cap - 1
            let rem := if decide (ung ≥ (0 : Int)) then maxN - 1 else maxN
            if decide (fd ≥ (0 : Int)) && decide (rem > 0) && !(ung == (10 : Int)) then
              some s!"REQ read_delim {fd} {rem} 10"
            else none
          | none => none
    | _ => none
  | "fgetc" | "getc" =>
    match args with
    | [streamVal] =>
      match lookupStreamMeta m os streamVal with
      | some (fd, _, _, _, _, ung) =>
        if decide (fd ≥ (0 : Int)) && decide (ung < (0 : Int)) then some s!"REQ read {fd} 1"
        else none
      | none => none
    | _ => none
  | "getdelim" =>
    match args with
    | [linepVal, nVal, .int .i32 delim, streamVal] =>
      if linepVal == .null || nVal == .null then none
      else
        match lookupStreamMeta m os streamVal with
        | some (fd, _, _, _, _, ung) =>
          let d := delim.toNat % 256
          let hitUng := decide (ung ≥ (0 : Int)) && (ung.toNat % 256 == d)
          if decide (fd ≥ (0 : Int)) && !hitUng then some s!"REQ read_delim {fd} 0 {d}"
          else none
        | none => none
    | _ => none
  | "getline" =>
    match args with
    | [linepVal, nVal, streamVal] =>
      if linepVal == .null || nVal == .null then none
      else
        match lookupStreamMeta m os streamVal with
        | some (fd, _, _, _, _, ung) =>
          let hitUng := decide (ung ≥ (0 : Int)) && (ung.toNat % 256 == 10)
          if decide (fd ≥ (0 : Int)) && !hitUng then some s!"REQ read_delim {fd} 0 10"
          else none
        | none => none
    | _ => none
  | "write" =>
    match args with
    | [.int .i32 fd, bufVal, .int .u64 cnt] =>
      if decide (fd.toInt ≥ (3 : Int)) && decide (cnt.toNat > 0) && fdIsOpen os fd then
        (readConcreteBytes m bufVal cnt.toNat).map fun data =>
          s!"REQ write {fd.toInt} {fmtBytes data}"
      else none
    | _ => none
  | "fwrite" | "fputs" | "fputc" | "putc" =>
    -- Buffered per-fd (`fd >= 3`) in `runPreparedLoop` (glibc-style 8KB chunking via `OUT`),
    -- avoiding millions of 1-byte synchronous IPC round-trips on `--trace-ascii` / file writes.
    none
  | "pread" =>
    match args with
    | [.int .i32 fd, bufVal, .int .u64 cnt, .int .i64 off] =>
      if decide (fd.toInt ≥ (0 : Int)) && decide (cnt.toNat > 0) && decide (off.toInt ≥ (0 : Int)) &&
         fdIsOpen os fd && Libc.writableAt m bufVal cnt.toNat then
        some s!"REQ pread {fd.toInt} {min cnt.toNat 65536} {off.toInt}"
      else none
    | _ => none
  | "pwrite" =>
    match args with
    | [.int .i32 fd, bufVal, .int .u64 cnt, .int .i64 off] =>
      if decide (fd.toInt ≥ (0 : Int)) && decide (cnt.toNat > 0) && decide (off.toInt ≥ (0 : Int)) &&
         fdIsOpen os fd then
        (readConcreteBytes m bufVal cnt.toNat).map fun data =>
          s!"REQ pwrite {fd.toInt} {fmtBytes data} {off.toInt}"
      else none
    | _ => none
  | "lseek" | "lseek64" =>
    match args with
    | [.int .i32 fd, .int .i64 off, .int .i32 whence] =>
      if fdIsOpen os fd then some s!"REQ lseek {fd.toInt} {off.toInt} {whence.toInt}"
      else none
    | _ => none
  | "fseek" | "fseeko" | "fseeko64" =>
    match args with
    | [streamVal, .int .i64 off, .int .i32 whence] =>
      match lookupStreamMeta m os streamVal with
      | some (fd, _, _, _, _, _) =>
        let w := whence.toInt
        if decide (fd ≥ (0 : Int)) && (w == (0 : Int) || w == (1 : Int) || w == (2 : Int)) then
          some s!"REQ lseek {fd} {off.toInt} {w}"
        else none
      | none => none
    | _ => none
  | "ftell" | "ftello" =>
    match args with
    | [streamVal] =>
      match lookupStreamMeta m os streamVal with
      | some (fd, _, _, _, _, _) =>
        if decide (fd ≥ (0 : Int)) then some s!"REQ lseek {fd} 0 1" else none
      | none => none
    | _ => none
  | "rewind" =>
    match args with
    | [streamVal] =>
      match lookupStreamMeta m os streamVal with
      | some (fd, _, _, _, _, _) =>
        if decide (fd ≥ (0 : Int)) then some s!"REQ lseek {fd} 0 0" else none
      | none => none
    | _ => none
  | "ftruncate" | "ftruncate64" =>
    match args with
    | [.int .i32 fd, .int .i64 len] =>
      if fdIsOpen os fd && decide (len.toInt ≥ (0 : Int)) then
        some s!"REQ ftruncate {fd.toInt} {len.toInt}"
      else none
    | _ => none
  | "fsync" =>
    match args with
    | [.int .i32 fd] =>
      if fdIsOpen os fd then some s!"REQ fsync {fd.toInt}" else none
    | _ => none
  | "flock" =>
    match args with
    | [.int .i32 fd, .int .i32 op] =>
      if fdIsOpen os fd then some s!"REQ flock {fd.toInt} {op.toInt}" else none
    | _ => none
  | "dup" =>
    match args with
    | [.int .i32 oldfd] =>
      if fdIsOpen os oldfd then some s!"REQ dup {oldfd.toInt}" else none
    | _ => none
  | "dup2" =>
    match args with
    | [.int .i32 oldfd, .int .i32 newfd] =>
      if fdIsOpen os oldfd && decide (newfd.toInt ≥ (0 : Int)) then
        some s!"REQ dup2 {oldfd.toInt} {newfd.toInt}"
      else none
    | _ => none
  | "pipe" =>
    match args with
    | [_] => some "REQ pipe2 0"
    | _ => none
  | "pipe2" =>
    match args with
    | [_, .int .i32 flags] => some s!"REQ pipe2 {flags.toInt}"
    | _ => none
  | "fcntl" | "fcntl64" =>
    match args with
    | .int .i32 fd :: .int .i32 cmd :: rest =>
      let arg := (rest.head?.bind Libc.argAsInt?).getD 0
      some s!"REQ fcntl {fd.toInt} {cmd.toInt} {arg}"
    | _ => none
  | "ioctl" =>
    match args with
    | .int .i32 fd :: reqVal :: rest =>
      if !fdIsOpen os fd then none
      else
        (Libc.argAsInt? reqVal).map fun req =>
          let in4? : Option (List UInt8) :=
            match rest with
            | p@(.ptr _ _ _) :: _ => readStructBytes m p 4
            | _ => none
          s!"REQ ioctl {fd.toInt} {req} {fmtOptBytes in4?}"
    | _ => none
  | "fsetxattr" =>
    match args with
    | [.int .i32 fd, .ptr bn on sn, valPtr, .int .u64 size, .int .i32 flags] =>
      if !fdIsOpen os fd then none
      else
        match Libc.cstrBytes m bn on sn false, readStructBytes m valPtr size.toNat with
        | some nameBs, some valBs =>
          some s!"REQ fsetxattr {fd.toInt} {fmtBytes nameBs} {fmtBytes valBs} {flags.toInt}"
        | _, _ => none
    | _ => none
  | "tmpfile" =>
    match args with
    | [] => some "REQ tmpfile"
    | _ => none
  -- Filesystem, directories, tty & Linux events
  | "stat" | "stat64" =>
    match args with
    | [.ptr bp op sp, _] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ stat {fmtBytes pathBs}"
    | _ => none
  | "lstat" =>
    match args with
    | [.ptr bp op sp, _] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ lstat {fmtBytes pathBs}"
    | _ => none
  | "fstat" | "fstat64" =>
    match args with
    | [.int .i32 fd, _] =>
      if fdIsOpen os fd then some s!"REQ fstat {fd.toInt}" else none
    | _ => none
  | "access" =>
    match args with
    | [.ptr bp op sp, .int .i32 mode] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs =>
        s!"REQ access {fmtBytes pathBs} {mode.toInt}"
    | _ => none
  | "faccessat" =>
    match args with
    | [.int .i32 dirfd, .ptr bp op sp, .int .i32 mode, .int .i32 flags] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs =>
        s!"REQ faccessat {dirfd.toInt} {fmtBytes pathBs} {mode.toInt} {flags.toInt}"
    | _ => none
  | "chmod" =>
    match args with
    | [.ptr bp op sp, modeVal] =>
      match Libc.cstrBytes m bp op sp false, Libc.argAsInt? modeVal with
      | some pathBs, some mode => some s!"REQ chmod {fmtBytes pathBs} {mode}"
      | _, _ => none
    | _ => none
  | "fchmod" =>
    match args with
    | [.int .i32 fd, modeVal] =>
      if !fdIsOpen os fd then none
      else (Libc.argAsInt? modeVal).map fun mode => s!"REQ fchmod {fd.toInt} {mode}"
    | _ => none
  | "unlink" =>
    match args with
    | [.ptr bp op sp] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ unlink {fmtBytes pathBs}"
    | _ => none
  | "rmdir" =>
    match args with
    | [.ptr bp op sp] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ rmdir {fmtBytes pathBs}"
    | _ => none
  | "chdir" =>
    match args with
    | [.ptr bp op sp] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ chdir {fmtBytes pathBs}"
    | _ => none
  | "mkdir" =>
    match args with
    | [.ptr bp op sp, modeVal] =>
      match Libc.cstrBytes m bp op sp false, Libc.argAsInt? modeVal with
      | some pathBs, some mode => some s!"REQ mkdir {fmtBytes pathBs} {mode}"
      | _, _ => none
    | _ => none
  | "link" =>
    match args with
    | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
      match Libc.cstrBytes m b1 o1 s1 false, Libc.cstrBytes m b2 o2 s2 false with
      | some p1, some p2 => some s!"REQ link {fmtBytes p1} {fmtBytes p2}"
      | _, _ => none
    | _ => none
  | "rename" =>
    match args with
    | [.ptr b1 o1 s1, .ptr b2 o2 s2] =>
      match Libc.cstrBytes m b1 o1 s1 false, Libc.cstrBytes m b2 o2 s2 false with
      | some p1, some p2 => some s!"REQ rename {fmtBytes p1} {fmtBytes p2}"
      | _, _ => none
    | _ => none
  | "getcwd" =>
    match args with
    | [_, _] => some "REQ getcwd"
    | _ => none
  | "realpath" =>
    match args with
    | [.ptr bp op sp, _] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ realpath {fmtBytes pathBs}"
    | _ => none
  | "readlink" =>
    match args with
    | [.ptr bp op sp, _, .int .u64 cap] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs =>
        s!"REQ readlink {fmtBytes pathBs} {min cap.toNat 4096}"
    | _ => none
  | "utime" =>
    match args with
    | [.ptr bp op sp, tVal] =>
      match Libc.cstrBytes m bp op sp false, readOptStructBytes m tVal 16 with
      | some pathBs, some tBs? => some s!"REQ utime {fmtBytes pathBs} {fmtOptBytes tBs?}"
      | _, _ => none
    | _ => none
  | "utimes" =>
    match args with
    | [.ptr bp op sp, tVal] =>
      match Libc.cstrBytes m bp op sp false, readOptStructBytes m tVal 32 with
      | some pathBs, some tBs? => some s!"REQ utimes {fmtBytes pathBs} {fmtOptBytes tBs?}"
      | _, _ => none
    | _ => none
  | "futimens" =>
    match args with
    | [.int .i32 fd, tVal] =>
      if !fdIsOpen os fd then none
      else
        (readOptStructBytes m tVal 32).map fun tBs? =>
          s!"REQ futimens {fd.toInt} {fmtOptBytes tBs?}"
    | _ => none
  | "umask" =>
    match args with
    | [.int .u32 mask] => some s!"REQ umask {mask.toNat}"
    | _ => none
  | "mkstemp" =>
    match args with
    | [.ptr bt ot st] =>
      match Libc.cstrBytes m bt ot st false with
      | some tmplBs =>
        let len := tmplBs.length
        if decide (len ≥ 6) && tmplBs.drop (len - 6) == [88, 88, 88, 88, 88, 88] &&
           Libc.writableAt m (.ptr bt ot st) (len + 1) then
          some s!"REQ mkstemp {fmtBytes tmplBs}"
        else none
      | none => none
    | _ => none
  | "opendir" =>
    match args with
    | [.ptr bp op sp] =>
      (Libc.cstrBytes m bp op sp false).map fun pathBs => s!"REQ opendir {fmtBytes pathBs}"
    | _ => none
  | "isatty" =>
    match args with
    | [.int .i32 fd] =>
      if fdIsOpen os fd then some s!"REQ isatty {fd.toInt}" else none
    | _ => none
  | "tcgetattr" =>
    match args with
    | [.int .i32 fd, _] =>
      if fdIsOpen os fd then some s!"REQ tcgetattr {fd.toInt}" else none
    | _ => none
  | "tcsetattr" =>
    match args with
    | [.int .i32 fd, .int .i32 act, .ptr bt ot st] =>
      if !fdIsOpen os fd then none
      else
        (readStructBytes m (.ptr bt ot st) 60).map fun tb =>
          s!"REQ tcsetattr {fd.toInt} {act.toInt} {fmtBytes tb}"
    | _ => none
  | "eventfd" =>
    match args with
    | [initVal, .int .i32 flags] =>
      (Libc.argAsInt? initVal).map fun init => s!"REQ eventfd {init} {flags.toInt}"
    | _ => none
  | "inotify_init1" =>
    match args with
    | [.int .i32 flags] => some s!"REQ inotify_init1 {flags.toInt}"
    | _ => none
  | "inotify_add_watch" =>
    match args with
    | [.int .i32 fd, .ptr bp op sp, maskVal] =>
      if !fdIsOpen os fd then none
      else
        match Libc.cstrBytes m bp op sp false, Libc.argAsInt? maskVal with
        | some pathBs, some mask =>
          some s!"REQ inotify_add_watch {fd.toInt} {fmtBytes pathBs} {mask}"
        | _, _ => none
    | _ => none
  | "glob" =>
    match args with
    | [.ptr bp op sp, .int .i32 flags, _, _] =>
      (Libc.cstrBytes m bp op sp false).map fun patBs =>
        s!"REQ glob {fmtBytes patBs} {flags.toInt}"
    | _ => none
  -- Sockets, multiplexing & DNS
  | "socket" =>
    match args with
    | [.int .i32 dom, .int .i32 ty, .int .i32 proto] =>
      some s!"REQ socket {dom.toInt} {ty.toInt} {proto.toInt}"
    | _ => none
  | "socketpair" =>
    match args with
    | [.int .i32 dom, .int .i32 ty, .int .i32 proto, _] =>
      some s!"REQ socketpair {dom.toInt} {ty.toInt} {proto.toInt}"
    | _ => none
  | "bind" =>
    match args with
    | [.int .i32 fd, addrArg, .int .u32 len] =>
      if !fdIsOpen os fd then none
      else
        match Libc.unwrapSockaddrArg addrArg with
        | some (.ptr ba oa sa) =>
          (readStructBytes m (.ptr ba oa sa) len.toNat).map fun addrBs =>
            s!"REQ bind {fd.toInt} {fmtBytes addrBs}"
        | _ => none
    | _ => none
  | "connect" =>
    match args with
    | [.int .i32 fd, addrArg, .int .u32 len] =>
      if !fdIsOpen os fd then none
      else
        match Libc.unwrapSockaddrArg addrArg with
        | some (.ptr ba oa sa) =>
          (readStructBytes m (.ptr ba oa sa) len.toNat).map fun addrBs =>
            s!"REQ connect {fd.toInt} {fmtBytes addrBs}"
        | _ => none
    | _ => none
  | "listen" =>
    match args with
    | [.int .i32 fd, .int .i32 backlog] =>
      if fdIsOpen os fd then some s!"REQ listen {fd.toInt} {backlog.toInt}" else none
    | _ => none
  | "shutdown" =>
    match args with
    | [.int .i32 fd, .int .i32 how] =>
      if fdIsOpen os fd then some s!"REQ shutdown {fd.toInt} {how.toInt}" else none
    | _ => none
  | "accept" =>
    match args with
    | [.int .i32 fd, _, _] =>
      if fdIsOpen os fd then some s!"REQ accept4 {fd.toInt} 0" else none
    | _ => none
  | "accept4" =>
    match args with
    | [.int .i32 fd, _, _, .int .i32 flags] =>
      if fdIsOpen os fd then some s!"REQ accept4 {fd.toInt} {flags.toInt}" else none
    | _ => none
  | "send" =>
    match args with
    | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 flags] =>
      if !fdIsOpen os fd then none
      else
        (readConcreteBytes m bufVal len.toNat).map fun data =>
          s!"REQ sendto {fd.toInt} {fmtBytes data} {flags.toInt} nil"
    | _ => none
  | "sendto" =>
    match args with
    | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 flags, dstVal, .int .u32 alen] =>
      if !fdIsOpen os fd then none
      else
        let dst? : Option (Option (List UInt8)) :=
          match Libc.unwrapSockaddrArg dstVal with
          | some .null => some none
          | some p@(.ptr _ _ _) =>
            if alen.toNat == 0 then some none
            else (readStructBytes m p alen.toNat).map some
          | _ => none
        match readConcreteBytes m bufVal len.toNat, dst? with
        | some data, some addrBs? =>
          some s!"REQ sendto {fd.toInt} {fmtBytes data} {flags.toInt} {fmtOptBytes addrBs?}"
        | _, _ => none
    | _ => none
  | "recv" =>
    match args with
    | [.int .i32 fd, _, .int .u64 len, .int .i32 flags] =>
      if fdIsOpen os fd then
        some s!"REQ recvfrom {fd.toInt} {min len.toNat 65536} {flags.toInt} 0"
      else none
    | _ => none
  | "recvfrom" =>
    match args with
    | [.int .i32 fd, _, .int .u64 len, .int .i32 flags, srcVal, _] =>
      if fdIsOpen os fd then
        let wantAddr : Nat :=
          match Libc.unwrapSockaddrArg srcVal with
          | some .null => 0
          | _ => 1
        some s!"REQ recvfrom {fd.toInt} {min len.toNat 65536} {flags.toInt} {wantAddr}"
      else none
    | _ => none
  | "sendmsg" =>
    match args with
    | [.int .i32 fd, .ptr bm om sm, .int .i32 flags] =>
      if !fdIsOpen os fd then none
      else
        (extractSendMsghdr m bm om sm).map fun (data, nameBs?, ctrlBs?) =>
          s!"REQ sendmsg {fd.toInt} {fmtBytes data} {fmtOptBytes nameBs?} {fmtOptBytes ctrlBs?} {flags.toInt}"
    | _ => none
  | "sendmmsg" =>
    match args with
    | [.int .i32 fd, .ptr bv ov sv, .int .u32 vlen, .int .i32 flags] =>
      let cnt := min vlen.toNat 64
      if !fdIsOpen os fd || cnt == 0 then none
      else
        (collectSendMmsghdrs m bv ov sv cnt 0 [] []).map fun (dataList, nameList) =>
          s!"REQ sendmmsg {fd.toInt} {fmtBytesList dataList} {fmtBytesList nameList} {flags.toInt}"
    | _ => none
  | "recvmsg" =>
    match args with
    | [.int .i32 fd, .ptr bm om sm, .int .i32 flags] =>
      buildRecvmsgReq? fd bm om sm flags m os
    | _ => none
  | "recvmmsg" =>
    match args with
    | [.int .i32 fd, .ptr _ _ _, .int .u32 vlen, .int .i32 flags, _] =>
      if fdIsOpen os fd && decide (vlen.toNat > 0) then
        some s!"REQ recvmmsg {fd.toInt} {min vlen.toNat 64} 4096 {flags.toInt}"
      else none
    | _ => none
  | "getsockopt" =>
    match args with
    | [.int .i32 fd, .int .i32 lvl, .int .i32 opt, _, .ptr bl ol sl] =>
      if !fdIsOpen os fd then none
      else
        (Libc.readLeU32 m bl ol sl).map fun optlen =>
          s!"REQ getsockopt {fd.toInt} {lvl.toInt} {opt.toInt} {min optlen 1024}"
    | _ => none
  | "setsockopt" =>
    match args with
    | [.int .i32 fd, .int .i32 lvl, .int .i32 opt, valPtr, .int .u32 optlen] =>
      if !fdIsOpen os fd then none
      else
        (readStructBytes m valPtr optlen.toNat).map fun optval =>
          s!"REQ setsockopt {fd.toInt} {lvl.toInt} {opt.toInt} {fmtBytes optval}"
    | _ => none
  | "getsockname" =>
    match args with
    | [.int .i32 fd, _, .ptr bl ol sl] =>
      if !fdIsOpen os fd then none
      else
        (Libc.readLeU32 m bl ol sl).map fun len =>
          s!"REQ getsockname {fd.toInt} {min len 256}"
    | _ => none
  | "getpeername" =>
    match args with
    | [.int .i32 fd, _, .ptr bl ol sl] =>
      if !fdIsOpen os fd then none
      else
        (Libc.readLeU32 m bl ol sl).map fun len =>
          s!"REQ getpeername {fd.toInt} {min len 256}"
    | _ => none
  | "poll" =>
    match args with
    | [fdsVal, .int .u64 nfds, .int .i32 tmo] =>
      (readPollPairs m os fdsVal nfds.toNat).map fun pairs =>
        s!"REQ poll {fmtInts pairs} {tmo.toInt}"
    | _ => none
  | "ppoll" =>
    match args with
    | [fdsVal, .int .u64 nfds, tmoVal, _] =>
      let tmoMs? : Option Int :=
        match tmoVal with
        | .null => some (-1)
        | .ptr bt ot st =>
          match Libc.readLeI64 m bt ot st, Libc.readLeI64 m bt (ptrAddOff ot 8) st with
          | some sec, some nsec => some (sec * 1000 + nsec / 1000000)
          | _, _ => none
        | _ => none
      match readPollPairs m os fdsVal nfds.toNat, tmoMs? with
      | some pairs, some tmoMs => some s!"REQ poll {fmtInts pairs} {tmoMs}"
      | _, _ => none
    | _ => none
  | "select" =>
    match args with
    | [.int .i32 nfds, rfds, wfds, efds, tmoVal] =>
      buildSelectReq? false nfds rfds wfds efds tmoVal m
    | _ => none
  | "pselect" =>
    match args with
    | [.int .i32 nfds, rfds, wfds, efds, tmoVal, _] =>
      buildSelectReq? true nfds rfds wfds efds tmoVal m
    | _ => none
  | "epoll_create" =>
    match args with
    | [.int .i32 sz] =>
      if decide (sz.toInt > (0 : Int)) then some "REQ epoll_create1 0" else none
    | _ => none
  | "epoll_create1" =>
    match args with
    | [.int .i32 flags] => some s!"REQ epoll_create1 {flags.toInt}"
    | _ => none
  | "epoll_ctl" =>
    match args with
    | [.int .i32 epfd, .int .i32 op, .int .i32 fd, evVal] =>
      if !(fdIsOpen os epfd && fdIsOpen os fd) then none
      else
        (readOptStructBytes m evVal 12).map fun e? =>
          s!"REQ epoll_ctl {epfd.toInt} {op.toInt} {fd.toInt} {fmtOptBytes e?}"
    | _ => none
  | "epoll_wait" | "epoll_pwait" =>
    match args with
    | .int .i32 epfd :: _ :: .int .i32 maxev :: .int .i32 tmo :: _ =>
      if fdIsOpen os epfd && decide (maxev.toInt > (0 : Int)) then
        some s!"REQ epoll_wait {epfd.toInt} {min maxev.toInt.toNat 256} {tmo.toInt}"
      else none
    | _ => none
  | "getaddrinfo" =>
    match args with
    | [nodeVal, servVal, hintsVal, _] =>
      if nodeVal == .null && servVal == .null then none
      else
        match readOptCstr m nodeVal, readOptCstr m servVal, readOptStructBytes m hintsVal 48 with
        | some n?, some s?, some h? =>
          some s!"REQ getaddrinfo {fmtOptBytes n?} {fmtOptBytes s?} {fmtOptBytes h?}"
        | _, _, _ => none
    | _ => none
  | "getnameinfo" =>
    match args with
    | [.ptr ba oa sa, .int .u32 salen, _, _, _, _, .int .i32 flags] =>
      (readStructBytes m (.ptr ba oa sa) salen.toNat).map fun saBs =>
        s!"REQ getnameinfo {fmtBytes saBs} {flags.toInt}"
    | _ => none
  | "getifaddrs" =>
    match args with
    | [_] => some "REQ getifaddrs"
    | _ => none
  | "if_nametoindex" =>
    match args with
    | [.ptr bn on sn] =>
      (Libc.cstrBytes m bn on sn false).map fun nameBs =>
        s!"REQ if_nametoindex {fmtBytes nameBs}"
    | _ => none
  | "if_indextoname" =>
    match args with
    | [.int .u32 idx, _] => some s!"REQ if_indextoname {idx.toNat}"
    | _ => none
  | "gethostname" =>
    match args with
    | [_, _] => some "REQ gethostname"
    | _ => none
  | "gethostbyname" | "gethostbyname_r" =>
    match args with
    | .ptr bn on sn :: _ =>
      (Libc.cstrBytes m bn on sn false).map fun nameBs =>
        s!"REQ gethostbyname {fmtBytes nameBs}"
    | _ => none
  | "gethostbyaddr" | "gethostbyaddr_r" =>
    match args with
    | .ptr ba oa sa :: .int .u32 len :: .int .i32 af :: _ =>
      (readConcreteBytes m (.ptr ba oa sa) len.toNat).map fun addrBs =>
        s!"REQ gethostbyaddr {fmtBytes addrBs} {af.toInt}"
    | _ => none
  | "getservbyname" | "getservbyname_r" =>
    match args with
    | .ptr bn on sn :: protoVal :: _ =>
      match Libc.cstrBytes m bn on sn false, readOptCstr m protoVal with
      | some nameBs, some proto? =>
        some s!"REQ getservbyname {fmtBytes nameBs} {fmtOptBytes proto?}"
      | _, _ => none
    | _ => none
  | "getservbyport" | "getservbyport_r" =>
    match args with
    | .int .i32 port :: protoVal :: _ =>
      (readOptCstr m protoVal).map fun proto? =>
        s!"REQ getservbyport {port.toInt} {fmtOptBytes proto?}"
    | _ => none
  | "res_nsearch" | "res_nquery" =>
    match args with
    | [_, .ptr bd od sd, .int .i32 cls, .int .i32 ty, _, .int .i32 anslen] =>
      if decide (anslen.toInt < (0 : Int)) then none
      else
        (Libc.cstrBytes m bd od sd false).map fun dnameBs =>
          s!"REQ res_query {fmtBytes dnameBs} {cls.toInt} {ty.toInt} {min anslen.toInt.toNat 4096}"
    | _ => none
  -- Time, environment, process/user/sys info & randomness
  | "time" =>
    match args with
    | [_] => some "REQ time"
    | _ => none
  | "gettimeofday" =>
    match args with
    | [_, _] => some "REQ gettimeofday"
    | _ => none
  | "clock_gettime" =>
    match args with
    | [.int .i32 clk, _] => some s!"REQ clock_gettime {clk.toInt}"
    | _ => none
  | "nanosleep" =>
    match args with
    | [.ptr br or_ sr, _] =>
      match Libc.readLeI64 m br or_ sr, Libc.readLeI64 m br (ptrAddOff or_ 8) sr with
      | some sec, some nsec =>
        if decide (sec ≥ (0 : Int)) && decide (nsec ≥ (0 : Int)) &&
           decide (nsec < (1000000000 : Int)) then
          some s!"REQ nanosleep {sec} {nsec}"
        else none
      | _, _ => none
    | _ => none
  | "usleep" =>
    match args with
    | [uVal] =>
      match Libc.argAsInt? uVal with
      | some u =>
        if decide (u ≥ (0 : Int)) then
          let us := u.toNat
          some s!"REQ nanosleep {us / 1000000} {(us % 1000000) * 1000}"
        else none
      | none => none
    | _ => none
  | "sleep" =>
    match args with
    | [sVal] =>
      match Libc.argAsInt? sVal with
      | some s =>
        if decide (s ≥ (0 : Int)) then some s!"REQ nanosleep {s.toNat} 0" else none
      | none => none
    | _ => none
  | "getenv" | "secure_getenv" =>
    match args with
    | [.ptr bn on sn] =>
      match Libc.cstrBytes m bn on sn false with
      | some nameBs =>
        let envKey := s!"__env_{Libc.bytesToString nameBs}"
        if (Libc.getExtBytes os envKey).isSome then none
        else some s!"REQ getenv {fmtBytes nameBs}"
      | none => none
    | _ => none
  | "setenv" =>
    match args with
    | [.ptr bn on sn, .ptr bv ov sv, .int .i32 ovw] =>
      match Libc.cstrBytes m bn on sn false, Libc.cstrBytes m bv ov sv false with
      | some nameBs, some valBs =>
        some s!"REQ setenv {fmtBytes nameBs} {fmtBytes valBs} {ovw.toInt}"
      | _, _ => none
    | _ => none
  | "unsetenv" =>
    match args with
    | [.ptr bn on sn] =>
      (Libc.cstrBytes m bn on sn false).map fun nameBs => s!"REQ unsetenv {fmtBytes nameBs}"
    | _ => none
  | "getpid" =>
    match args with | [] => some "REQ getpid" | _ => none
  | "getppid" =>
    match args with | [] => some "REQ getppid" | _ => none
  | "getuid" =>
    match args with | [] => some "REQ getuid" | _ => none
  | "geteuid" =>
    match args with | [] => some "REQ geteuid" | _ => none
  | "getgid" =>
    match args with | [] => some "REQ getgid" | _ => none
  | "getegid" =>
    match args with | [] => some "REQ getegid" | _ => none
  | "getpwuid" | "getpwuid_r" =>
    match args with
    | uidVal :: _ =>
      match Libc.argAsInt? uidVal with
      | some uid =>
        if decide (uid ≥ (0 : Int)) then some s!"REQ getpwuid {uid.toNat}" else none
      | none => none
    | _ => none
  | "getpwnam" | "getpwnam_r" =>
    match args with
    | .ptr bn on sn :: _ =>
      (Libc.cstrBytes m bn on sn false).map fun nameBs => s!"REQ getpwnam {fmtBytes nameBs}"
    | _ => none
  | "sysconf" =>
    match args with
    | [.int .i32 name] => some s!"REQ sysconf {name.toInt}"
    | _ => none
  | "uname" =>
    match args with
    | [_] => some "REQ uname"
    | _ => none
  | "getrlimit" =>
    match args with
    | [resVal, _] => (Libc.argAsInt? resVal).map fun res => s!"REQ getrlimit {res}"
    | _ => none
  | "getrandom" =>
    match args with
    | [_, lenVal, flVal] =>
      match Libc.argAsInt? lenVal, Libc.argAsInt? flVal with
      | some lenI, some flI =>
        if decide (lenI ≥ (0 : Int)) && decide (flI ≥ (0 : Int)) then
          some s!"REQ getrandom {min lenI.toNat 4096} {flI.toNat}"
        else none
      | _, _ => none
    | _ => none
  | "getentropy" =>
    match args with
    | [_, .int .u64 len] =>
      if decide (len.toNat ≤ 256) then some s!"REQ getrandom {min len.toNat 4096} 0" else none
    | _ => none
  | "arc4random" =>
    match args with
    | [] => some "REQ getrandom 4 0"
    | _ => none
  | "arc4random_buf" =>
    match args with
    | [_, .int .u64 len] => some s!"REQ getrandom {min len.toNat 4096} 0"
    | _ => none
  | "syscall" =>
    match args with
    | nrVal :: rest =>
      match Libc.argAsInt? nrVal with
      | some 186 => some "REQ gettid"
      | some 318 =>
        match rest with
        | [_, lenVal, flVal] =>
          match Libc.argAsInt? lenVal, Libc.argAsInt? flVal with
          | some lenI, some flI =>
            if decide (lenI ≥ (0 : Int)) && decide (flI ≥ (0 : Int)) then
              some s!"REQ getrandom {min lenI.toNat 4096} {flI.toNat}"
            else none
          | _, _ => none
        | _ => none
      | _ => none
    | [] => none
  | _ => none

/-! ## 4. Execution Loop & Persistent Worker (`runPreparedIO`, `runWorkerLoop`) -/

/-- Outcome of a single OS-bridged execution in `runPreparedIO`. -/
structure IoRunResult where
  status : String
  exitCode : Int := 0
  leakedHeap : Nat := 0
  msg : String := ""
  deriving DecidableEq, Repr

/-- If `s` is about to invoke an external (non-defined) function in `prog`, evaluate and coerce
its arguments identically to `Semantics.step`, returning `(fnName, coercedArgs, m, os)`. -/
def resolveExternalCall (prog : Program) : RunState → Option (String × List Val × Mem × OSState)
  | .running (.call _ callee argExprs) (fr :: _) globals m os =>
    match Eval.evalExpr prog fr.locals fr.addrLocals globals m callee with
    | some (.fnPtr sym sig) =>
      if (prog.findFn? sym).isNone then
        match sig.unqual with
        | .fnPtr _ ptys va =>
          match Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs with
          | some argVals =>
            match Eval.coerceArgs ptys va argVals with
            | some coerced => some (sym.name, coerced, m, os)
            | none => none
          | none => none
        | _ => none
      else none
    | _ => none
  | _ => none

private def mayEmitOutput (fn : String) : Bool :=
  match fn with
  | "write" | "fwrite" | "fputs" | "fputc" | "putc" | "putchar" | "puts"
  | "printf" | "vprintf" | "fprintf" | "vfprintf" | "perror" | "__assert_fail"
  | "fflush" | "fclose" | "setvbuf" | "setbuf" | "exit" => true
  | _ => false

private def fprintfTargetFd? (fn : String) (args : List Val) (os : OSState) : Option Int :=
  if fn == "fprintf" || fn == "vfprintf" then
    match args with
    | .ptr bs _ _ :: _ =>
      match Libc.lookupFileMeta os bs with
      | some (fd, _, _, _, _, _) => if decide (fd ≥ (3 : Int)) then some fd else none
      | none => none
    | _ => none
  else none

private def formatCallStack : RunState → String
  | .running _ frames _ _ _ =>
    let names := (frames.take 8).map (·.fnSym.name)
    if names.isEmpty then "" else " [" ++ joinWith " <- " names ++ "]"
  | _ => ""

private def needsFdFlush (fn : String) : Bool :=
  match fn with
  | "clock_gettime" | "gettimeofday" | "time" | "nanosleep" | "usleep" | "sleep"
  | "getpid" | "getppid" | "getuid" | "geteuid" | "getgid" | "getegid"
  | "getenv" | "secure_getenv" | "setenv" | "unsetenv"
  | "getrandom" | "getentropy" | "arc4random" | "arc4random_buf"
  | "sysconf" | "uname" | "getrlimit" | "getpwuid" | "getpwuid_r" | "getpwnam" | "getpwnam_r"
  | "socket" | "socketpair" | "setsockopt" | "getsockopt" | "getsockname" | "getpeername"
  | "bind" | "listen" | "accept" | "accept4" | "connect" | "shutdown"
  | "send" | "sendto" | "sendmsg" | "sendmmsg" | "recv" | "recvfrom" | "recvmsg" | "recvmmsg"
  | "getaddrinfo" | "getnameinfo" | "getifaddrs" | "if_nametoindex" | "if_indextoname"
  | "gethostname" | "gethostbyname" | "gethostbyname_r" | "gethostbyaddr" | "gethostbyaddr_r"
  | "getservbyname" | "getservbyname_r" | "getservbyport" | "getservbyport_r"
  | "res_nsearch" | "res_nquery" | "poll" | "ppoll" | "select" | "pselect"
  | "epoll_create1" | "epoll_ctl" | "epoll_wait"
  | "fwrite" | "fputs" | "fputc" | "putc" | "fprintf" | "vfprintf" => false
  | _ => true

private def bufferedFileWrite? (fn : String) (args : List Val) (m : Mem) (os : OSState) :
    Option (Int × List UInt8) :=
  match fn with
  | "fwrite" =>
    match args with
    | [src, .int .u64 sz, .int .u64 nmemb, streamVal] =>
      let tot := sz.toNat * nmemb.toNat
      if tot == 0 then none
      else
        match lookupStreamMeta m os streamVal with
        | some (fd, _, _, _, _, _) =>
          if decide (fd ≥ (3 : Int)) && fdIsOpen os (BitVec.ofInt 32 fd) then
            (readConcreteBytes m src tot).map fun data => (fd, data)
          else none
        | none => none
    | _ => none
  | "fputs" =>
    match args with
    | [.ptr bp op sp, streamVal] =>
      match lookupStreamMeta m os streamVal, Libc.cstrBytes m bp op sp false with
      | some (fd, _, _, _, _, _), some data =>
        if decide (fd ≥ (3 : Int)) && !data.isEmpty && fdIsOpen os (BitVec.ofInt 32 fd) then
          some (fd, data)
        else none
      | _, _ => none
    | _ => none
  | "fputc" | "putc" =>
    match args with
    | [.int .i32 c, streamVal] =>
      match lookupStreamMeta m os streamVal with
      | some (fd, _, _, _, _, _) =>
        if decide (fd ≥ (3 : Int)) && fdIsOpen os (BitVec.ofInt 32 fd) then
          some (fd, [UInt8.ofNat (c.toNat % 256)])
        else none
      | none => none
    | _ => none
  | _ => none

private def appendFdBuf (fdBufs : Std.TreeMap Int ByteArray) (fd : Int) (data : List UInt8)
    (out : IO.FS.Stream) : IO (Std.TreeMap Int ByteArray) := do
  if data.isEmpty then return fdBufs
  let cur := fdBufs[fd]?.getD ByteArray.empty
  let next := data.foldl ByteArray.push cur
  if next.size ≥ 8192 then
    out.putStr s!"OUT {fd} {fmtByteArray next}\n"
    out.flush
    return fdBufs.erase fd
  else
    return fdBufs.insert fd next

private def flushAllFdBufs (fdBufs : Std.TreeMap Int ByteArray)
    (out : IO.FS.Stream) : IO (Std.TreeMap Int ByteArray) := do
  if fdBufs.isEmpty then return fdBufs
  let mut any := false
  for (fd, ba) in fdBufs.toList do
    if ba.size > 0 then
      out.putStr s!"OUT {fd} {fmtByteArray ba}\n"
      any := true
  if any then out.flush
  return {}

/-- Emit `OUT <fd> h:<hex>` lines for any bytes appended to `stdoutBuf`, `stderrBuf`,
and drain `fprintf` descriptor buffers (`fd ≥ 3`) into `fdBufs` (flushing in 8KB chunks). -/
def flushAndDrainOutputs (nextOs : OSState) (fprintfFd? : Option Int)
    (fdBufs : Std.TreeMap Int ByteArray) (out : IO.FS.Stream) :
    IO (OSState × Std.TreeMap Int ByteArray) := do
  let mut os' := nextOs
  let mut bufs := fdBufs
  if !os'.stdoutBuf.isEmpty then
    out.putStr s!"OUT 1 {fmtBytes os'.stdoutBuf}\n"
    out.flush
    os' := { os' with stdoutBuf := [] }
  if !os'.stderrBuf.isEmpty then
    out.putStr s!"OUT 2 {fmtBytes os'.stderrBuf}\n"
    out.flush
    os' := { os' with stderrBuf := [] }
  match fprintfFd? with
  | some fd =>
    if decide (fd ≥ (3 : Int)) then
      let key := s!"__fd_out_{fd}"
      match Libc.getExtBytes os' key with
      | some buf =>
        if !buf.isEmpty then
          bufs ← appendFdBuf bufs fd buf out
        os' := Libc.dropExtBytes os' key
      | none => pure ()
  | none => pure ()
  return (os', bufs)

private structure PreStepInfo where
  nextBlk : Nat
  req? : Option String := none
  bufWrite? : Option (Int × List UInt8) := none
  flushFds : Bool := false
  emitOut : Bool := false
  fpFd? : Option Int := none
  fnName : String := ""
  stmtKind : String := ""
  stmtSym : String := ""

private def stmtKindSym : Stmt → String × String
  | .skip => ("function end", "") | .seq .. => ("seq", "") | .scope .. => ("scope entry", "")
  | .setLocal name _ => ("setLocal", name) | .load dst .. => ("load", dst)
  | .store .. => ("store", "") | .loadBitfield dst .. => ("loadBitfield", dst)
  | .storeBitfield .. => ("storeBitfield", "") | .sealLocal name => ("sealLocal", name) | .call _ (.addrOfFn sym ..) _ => ("call", sym.name)
  | .call .. => ("indirect call", "") | .ifElse .. => ("if", "") | .switchStmt .. => ("switch", "")
  | .switchCase .. => ("case", "") | .whileLoop .. => ("while", "") | .breakStmt => ("break", "")
  | .continueStmt => ("continue", "") | .gotoStmt l => ("goto", l) | .labelStmt .. => ("label", "")
  | .returnStmt _ => ("return", "")

/-- Borrow `cur` to collect only scalar/string metadata before `Semantics.step` consumes `cur`
linearly (`RC = 1`), preserving FBIP in-place `Array`/`TreeMap` mutation inside `Mem` & `Frame`. -/
private def inspectPreStep (prog : Program) (cur : RunState) : PreStepInfo :=
  match cur with
  | .running stmt frames globals m os =>
    let fnName := match frames with | fr :: _ => fr.fnSym.name | [] => ""
    match stmt with
    | .call _ callee argExprs =>
      match frames with
      | fr :: _ =>
        match Eval.evalExpr prog fr.locals fr.addrLocals globals m callee with
        | some (.fnPtr sym sig) =>
          if (prog.findFn? sym).isNone then
            match sig.unqual with
            | .fnPtr _ ptys va =>
              match Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs with
              | some argVals =>
                match Eval.coerceArgs ptys va argVals with
                | some coerced =>
                  let req? := buildReq? sym.name coerced m os
                  let bw? := bufferedFileWrite? sym.name coerced m os
                  let flushFds :=
                    needsFdFlush sym.name &&
                      (req?.isSome ||
                       sym.name == "fflush" || sym.name == "fclose" ||
                       sym.name == "exit" || sym.name == "_exit" ||
                       sym.name == "_Exit" || sym.name == "quick_exit" ||
                       sym.name == "abort")
                  { nextBlk := m.nextBlock
                    req?
                    bufWrite? := bw?
                    flushFds
                    emitOut := mayEmitOutput sym.name
                    fpFd? := fprintfTargetFd? sym.name coerced os
                    fnName
                    stmtKind := "call"
                    stmtSym := sym.name }
                | none => { nextBlk := m.nextBlock, fnName, stmtKind := "call", stmtSym := sym.name }
              | none => { nextBlk := m.nextBlock, fnName, stmtKind := "call", stmtSym := sym.name }
            | _ => { nextBlk := m.nextBlock, fnName, stmtKind := "call", stmtSym := sym.name }
          else { nextBlk := m.nextBlock, fnName, stmtKind := "call", stmtSym := sym.name }
        | _ => { nextBlk := m.nextBlock, fnName, stmtKind := "indirect call" }
      | [] => { nextBlk := m.nextBlock, fnName, stmtKind := "call" }
    | _ =>
      let (sk, ss) := stmtKindSym stmt
      { nextBlk := m.nextBlock, fnName, stmtKind := sk, stmtSym := ss }
  | _ => { nextBlk := 0 }

private def emptyOracle : Oracle := {}

/-- Borrowed classifier for the pure fast loop:
`0` = pure internal step (`emptyOracle`, including direct & indirect calls to internal functions),
`2` = external call or unresolved indirect call (yield to IO loop), `3` = terminal state. -/
private def classifyFastStep (prog : Program) : RunState → UInt8
  | .running (.call _ (.addrOfFn sym ..) _) _ _ _ _ =>
    match prog.findFn? sym with
    | some _ => 0
    | none => 2
  | .running (.call _ callee _) (fr :: _) globals m _ =>
    match Eval.evalExpr prog fr.locals fr.addrLocals globals m callee with
    | some (.fnPtr sym _) => if (prog.findFn? sym).isSome then 0 else 2
    | _ => 2
  | .running (.call ..) _ _ _ _ => 2
  | .running .. => 0
  | _ => 3

/-- Tight pure loop iterating `Semantics.step` directly with linear `RunState` ownership (`RC = 1`)
until an external/indirect `.call`, terminal state, or fuel exhaustion — zero `IO`, zero `PreStepInfo`,
and zero `Oracle`/closure allocations on the ~98% non-external steps.
`pickBase` automatically allocates non-zero disjoint addresses from `m.freshBase` under `emptyOracle`. -/
private def runFastUntilExt (prog : Program) : Nat → RunState → Nat × RunState
  | 0, cur => (0, cur)
  | rem + 1, cur =>
    match classifyFastStep prog cur with
    | 0 => runFastUntilExt prog rem (Semantics.step prog Libc.call emptyOracle cur)
    | _ => (rem + 1, cur)

private partial def runPreparedLoop (pp : PreparedProgram) (fuel : Nat)
    (inp out : IO.FS.Stream) (cur : RunState) (remFuel : Nat)
    (fdBufs : Std.TreeMap Int ByteArray) : IO IoRunResult := do
  let (rem, cur) := runFastUntilExt pp.prog remFuel cur
  if rem == 0 then
    match cur with
    | .returned (.int .i32 bv) m os =>
      let fdBufs ← flushAllFdBufs fdBufs out
      let _ ← flushAndDrainOutputs (Libc.flushStdioStdout os) none fdBufs out
      return { status := "ok", exitCode := bv.toInt, leakedHeap := Tests.Run.countLiveHeap m }
    | .returned _ m os =>
      let fdBufs ← flushAllFdBufs fdBufs out
      let _ ← flushAndDrainOutputs (Libc.flushStdioStdout os) none fdBufs out
      return { status := "ok", exitCode := 0, leakedHeap := Tests.Run.countLiveHeap m }
    | .exited code m os =>
      let fdBufs ← flushAllFdBufs fdBufs out
      let _ ← flushAndDrainOutputs os none fdBufs out
      return { status := "ok", exitCode := code, leakedHeap := Tests.Run.countLiveHeap m }
    | .ub =>
      let _ ← flushAllFdBufs fdBufs out
      return { status := "ub", exitCode := 0, leakedHeap := 0, msg := "reached ub" }
    | .running .. =>
      let _ ← flushAllFdBufs fdBufs out
      return { status := "oof", exitCode := 0, leakedHeap := 0,
               msg := s!"out of fuel after {fuel} steps at {Tests.Run.describe pp.prog cur}{formatCallStack cur}" }
  else
    match cur with
    | .returned (.int .i32 bv) m os =>
      let fdBufs ← flushAllFdBufs fdBufs out
      let _ ← flushAndDrainOutputs (Libc.flushStdioStdout os) none fdBufs out
      return { status := "ok", exitCode := bv.toInt, leakedHeap := Tests.Run.countLiveHeap m }
    | .returned _ m os =>
      let fdBufs ← flushAllFdBufs fdBufs out
      let _ ← flushAndDrainOutputs (Libc.flushStdioStdout os) none fdBufs out
      return { status := "ok", exitCode := 0, leakedHeap := Tests.Run.countLiveHeap m }
    | .exited code m os =>
      let fdBufs ← flushAllFdBufs fdBufs out
      let _ ← flushAndDrainOutputs os none fdBufs out
      return { status := "ok", exitCode := code, leakedHeap := Tests.Run.countLiveHeap m }
    | .ub =>
      let _ ← flushAllFdBufs fdBufs out
      return { status := "ub", exitCode := 0, leakedHeap := 0, msg := "reached ub" }
    | .running .. =>
      let info := inspectPreStep pp.prog cur
      let mut bufs := fdBufs
      if info.flushFds then
        bufs ← flushAllFdBufs bufs out
      match info.bufWrite? with
      | some (fd, data) =>
        bufs ← appendFdBuf bufs fd data out
      | none => pure ()
      let baseFn : Nat → UInt64 := fun _ => 0
      let oracle ← match info.req? with
        | some req => do
          out.putStr (req.push '\n')
          out.flush
          let reply ← inp.getLine
          pure (parseResLine reply baseFn)
        | none => pure { base := baseFn }
      let next := Semantics.step pp.prog Libc.call oracle cur
      let (next, bufs2) ← if info.emitOut then
        match next with
        | .running st frs g m nextOs => do
          let (drainedOs, bufs') ← flushAndDrainOutputs nextOs info.fpFd? bufs out
          pure (.running st frs g m drainedOs, bufs')
        | .returned v m nextOs => do
          let (drainedOs, bufs') ← flushAndDrainOutputs nextOs info.fpFd? bufs out
          pure (.returned v m drainedOs, bufs')
        | .exited c m nextOs => do
          let (drainedOs, bufs') ← flushAndDrainOutputs nextOs info.fpFd? bufs out
          pure (.exited c m drainedOs, bufs')
        | .ub => pure (.ub, bufs)
      else pure (next, bufs)
      match next with
      | .ub =>
        let _ ← flushAllFdBufs bufs2 out
        let loc := if info.stmtSym.isEmpty then info.stmtKind else s!"{info.stmtKind} `{info.stmtSym}`"
        return { status := "ub", exitCode := 0, leakedHeap := 0,
                 msg := s!"undefined behaviour at {loc} [{info.fnName}]" }
      | _ =>
        runPreparedLoop pp fuel inp out next (rem - 1) bufs2

/-- Execute a `PreparedProgram` on `Semantics.step` + `Libc.call` for up to `fuel` steps using
`argv`, servicing OS syscalls over `(inp, out)` in a tail-recursive loop with linear `RunState`
ownership (`RC = 1`) for in-place `Mem` array updates and 8KB buffered `FILE*` writes. -/
def runPreparedIO (pp : PreparedProgram) (fuel : Nat) (argv : List String)
    (inp out : IO.FS.Stream) : IO IoRunResult := do
  let (args, m0) :=
    if pp.entryFn.params.isEmpty then ([], pp.baseMem)
    else
      let effArgv := if argv.isEmpty then ["prog"] else argv
      let (av, m') := Tests.Run.buildArgv effArgv pp.baseMem
      (av.take pp.entryFn.params.length, m')
  match Semantics.entryState pp.prog pp.entryFn pp.globals m0 pp.baseOs args with
  | none =>
    return { status := "ub", exitCode := 0, leakedHeap := 0, msg := "entryState failed" }
  | some s0 =>
    runPreparedLoop pp fuel inp out s0 fuel {}

/-- Persistent worker loop announcing `READY` and executing `START <fuel> <argc> <h:arg0> ...`
commands from `stdin` until `QUIT` or EOF, emitting `DONE <status> <exit> <leaks> <h:msg>`. -/
def runWorkerLoop (pp : PreparedProgram) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  stdout.putStr "READY\n"
  stdout.flush
  let mut running := true
  while running do
    let line ← stdin.getLine
    if line.isEmpty then
      running := false
    else
      let trimmed := stripLineEnd line
      if trimmed.isEmpty then
        continue
      match trimmed.splitOn " " with
      | "QUIT" :: _ =>
        running := false
      | "START" :: fuelStr :: argcStr :: argToks =>
        let fuel := fuelStr.toNat?.getD 50000000
        let argc := argcStr.toNat?.getD 0
        let argv := (argToks.take argc).map fun tok => bytesToStringSafe (decodeHex tok)
        let res ← runPreparedIO pp fuel argv stdin stdout
        stdout.putStr s!"DONE {res.status} {res.exitCode} {res.leakedHeap} {fmtBytes (Libc.stringToBytes res.msg)}\n"
        stdout.flush
      | _ =>
        let msg := s!"unknown worker command: {trimmed}"
        stdout.putStr s!"DONE ub 0 0 {fmtBytes (Libc.stringToBytes msg)}\n"
        stdout.flush
  return 0

end Tests.IoOracle
