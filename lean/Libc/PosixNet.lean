import Libc.PosixFd

/-!
# POSIX Networking, Sockets, Multiplexing, IP Conversion & DNS Model (`Libc.PosixNet`)

Executable model of Linux x86-64 LP64 networking externals:
- Pure-Lean byte-order swaps (`htons`, `ntohs`, `htonl`, `ntohl`) and IP presentation/binary
  converters (`inet_pton`, `inet_ntop`, `inet_aton`, `inet_addr`, `inet_ntoa`);
- Core BSD/POSIX socket syscalls (`socket`, `socketpair`, `bind`, `connect`, `listen`,
  `shutdown`, `accept`, `accept4`, `send`, `sendto`, `recv`, `recvfrom`, `sendmsg`, `sendmmsg`,
  `recvmsg`, `recvmmsg`, `getsockopt`, `setsockopt`, `getsockname`, `getpeername`);
- I/O multiplexing (`poll`, `ppoll`, `select`, `pselect`, `epoll_create`, `epoll_create1`,
  `epoll_ctl`, `epoll_wait`, `epoll_pwait`);
- DNS, interface enumeration, host/service databases, and RFC 1035 wire parsing (`getaddrinfo`,
  `freeaddrinfo`, `getnameinfo`, `getifaddrs`, `freeifaddrs`, `if_nametoindex`,
  `if_indextoname`, `gethostname`, `gethostbyname`, `gethostbyaddr`, `gethostbyname_r`,
  `gethostbyaddr_r`, `getservbyname`, `getservbyport`, `getservbyname_r`, `getservbyport_r`,
  `__res_ninit`, `__res_nclose`, `res_nsearch`, `res_nquery`, `ns_initparse`, `ns_parserr`,
  `ns_name_uncompress`).
-/

namespace Libc

open Core Semantics

/-! ## Linux x86-64 LP64 Network Constants & Struct Sizes -/

private def afInet : Int := 2
private def afInet6 : Int := 10
private def inaddrNone : BitVec 32 := BitVec.ofNat 32 0xFFFFFFFF
private def eaiNoname : Int := -2
private def eaiMemory : Int := -10
private def ifNamesize : Nat := 16
private def fdSetBytes : Nat := 128
private def sigsetBytes : Nat := 128
private def timespecBytes : Nat := 16
private def sizeofPollfd : Nat := 8
private def sizeofEpollEvent : Nat := 12
private def sizeofAddrinfo : Nat := 48
private def sizeofIovec : Nat := 16
private def sizeofMsghdr : Nat := 56
private def sizeofMmsghdr : Nat := 64
private def sizeofIfaddrs : Nat := 56
private def sizeofHostent : Nat := 32
private def sizeofServent : Nat := 32
private def sizeofResState : Nat := 568
private def sizeofNsMsg : Nat := 80
private def sizeofNsRr : Nat := 1048
private def errnoENXIO : Int := 6
private def errnoENODEV : Int := 19
private def errnoENAMETOOLONG : Int := 36
private def errnoEMSGSIZE : Int := 90

/-! ## Internal Helpers -/

private def ptrAddOff (off : Int64) (delta : Nat) : Int64 :=
  Int64.ofInt (off.toInt + delta)

private def fdIsOpen (os : OSState) (fd : BitVec 32) : Bool :=
  decide (Int32.ofInt fd.toInt ∈ os.openFds)

private def leI16 (v : Int) : List MemByte :=
  leU16 (BitVec.ofInt 16 v).toNat

private def readLeU16 (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat :=
  readLeNat m b off sub 2

private def encodeValPtr : Val → List MemByte
  | .ptr b o s => Mem.encodePtr b o s
  | .fnPtr sym sig => Mem.encodeFnPtr sym sig
  | _ => Mem.encodeNull

private def pickFreshFd (cand? : Option Int) (used : List Int32) : Int32 :=
  let rec scan (next : Nat) : Nat → Int32
    | 0 => Int32.ofInt (next : Int)
    | fuel + 1 =>
      let fd := Int32.ofInt (next : Int)
      if decide (fd ∈ used) then scan (next + 1) fuel else fd
  match cand? with
  | some n =>
    let fd := Int32.ofInt n
    if 0 ≤ fd.toInt && decide (fd ∉ used) then fd
    else scan 3 (used.length + 4)
  | none => scan 3 (used.length + 4)

private def splitByte (sep : UInt8) (bs : List UInt8) : List (List UInt8) :=
  let rec go (cur : List UInt8) (acc : List (List UInt8)) : List UInt8 → List (List UInt8)
    | [] => (cur.reverse :: acc).reverse
    | b :: rest =>
      if b == sep then go [] (cur.reverse :: acc) rest
      else go (b :: cur) acc rest
  go [] [] bs

private def joinByteLists (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: rest => x ++ [sep] ++ joinByteLists sep rest

private def parseHexDigit (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def hexDigitByte (n : Nat) : UInt8 :=
  let d := n &&& 0xF
  UInt8.ofNat (if d < 10 then 48 + d else 87 + d)

private def fmtDecNatBytes (n : Nat) : List UInt8 :=
  if n == 0 then [48]
  else
    let rec go : Nat → Nat → List UInt8 → List UInt8
      | 0, _, acc => acc
      | _ + 1, 0, acc => acc
      | fuel + 1, x, acc => go fuel (x / 10) (UInt8.ofNat (48 + x % 10) :: acc)
    go 20 n []

private def fmtHex16Bytes (n : Nat) : List UInt8 :=
  let v := n &&& 0xFFFF
  if v == 0 then [48]
  else
    let rec go : Nat → Nat → List UInt8 → List UInt8
      | 0, _, acc => acc
      | _ + 1, 0, acc => acc
      | fuel + 1, x, acc => go fuel (x >>> 4) (hexDigitByte x :: acc)
    go 4 v []

private def fmtIpv4Bytes (b0 b1 b2 b3 : UInt8) : List UInt8 :=
  fmtDecNatBytes b0.toNat ++ [46] ++ fmtDecNatBytes b1.toNat ++ [46] ++
  fmtDecNatBytes b2.toNat ++ [46] ++ fmtDecNatBytes b3.toNat

private def parseDecOctet (bs : List UInt8) : Option UInt8 :=
  if bs.isEmpty || bs.length > 3 then none
  else if bs.length > 1 && bs.head? == some 48 then none
  else
    let rec go (acc : Nat) : List UInt8 → Option Nat
      | [] => some acc
      | b :: rest =>
        let n := b.toNat
        if 48 ≤ n && n ≤ 57 then go (acc * 10 + (n - 48)) rest
        else none
    match go 0 bs with
    | some v => if v ≤ 255 then some (UInt8.ofNat v) else none
    | none => none

private def parseIpv4Strict (bs : List UInt8) : Option (List UInt8) :=
  match splitByte 46 bs with
  | [p0, p1, p2, p3] =>
    match parseDecOctet p0, parseDecOctet p1, parseDecOctet p2, parseDecOctet p3 with
    | some b0, some b1, some b2, some b3 => some [b0, b1, b2, b3]
    | _, _, _, _ => none
  | _ => none

private def parseHexGroup (bs : List UInt8) : Option Nat :=
  if bs.isEmpty || bs.length > 4 then none
  else
    let rec go (acc : Nat) : List UInt8 → Option Nat
      | [] => some acc
      | b :: rest =>
        match parseHexDigit b with
        | some d => go ((acc <<< 4) ||| d) rest
        | none => none
    go 0 bs

private def parseIpv6Parts (allowTrailingV4 : Bool) : List (List UInt8) → Option (List Nat)
  | [] => some []
  | [last] =>
    if allowTrailingV4 && last.contains 46 then
      match parseIpv4Strict last with
      | some [b0, b1, b2, b3] =>
        some [(b0.toNat <<< 8) ||| b1.toNat, (b2.toNat <<< 8) ||| b3.toNat]
      | _ => none
    else
      (parseHexGroup last).map fun g => [g]
  | p :: rest =>
    match parseHexGroup p, parseIpv6Parts allowTrailingV4 rest with
    | some g, some gs => some (g :: gs)
    | _, _ => none

private def findDoubleColon (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let rec go (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
    | 58 :: 58 :: rest => some (acc.reverse, rest)
    | b :: rest => go (b :: acc) rest
    | [] => none
  go [] bs

private def parseIpv6 (bs : List UInt8) : Option (List UInt8) :=
  if bs.isEmpty then none
  else
    let groups? : Option (List Nat) :=
      match findDoubleColon bs with
      | none =>
        match parseIpv6Parts true (splitByte 58 bs) with
        | some gs => if gs.length == 8 then some gs else none
        | none => none
      | some (left, right) =>
        if (findDoubleColon right).isSome then none
        else if right.head? == some 58 then none
        else
          let leftGs? : Option (List Nat) :=
            if left.isEmpty then some []
            else parseIpv6Parts false (splitByte 58 left)
          let rightGs? : Option (List Nat) :=
            if right.isEmpty then some []
            else parseIpv6Parts true (splitByte 58 right)
          match leftGs?, rightGs? with
          | some lgs, some rgs =>
            if lgs.length + rgs.length < 8 then
              some (lgs ++ List.replicate (8 - lgs.length - rgs.length) 0 ++ rgs)
            else none
          | _, _ => none
    groups?.map fun gs =>
      gs.flatMap fun g => [UInt8.ofNat ((g >>> 8) &&& 0xFF), UInt8.ofNat (g &&& 0xFF)]

private def longestZeroRun (gs : List Nat) : Nat × Nat :=
  let rec go (idx curStart curLen bestStart bestLen : Nat) : List Nat → Nat × Nat
    | [] => if curLen > bestLen then (curStart, curLen) else (bestStart, bestLen)
    | g :: rest =>
      if g == 0 then
        if curLen == 0 then go (idx + 1) idx 1 bestStart bestLen rest
        else go (idx + 1) curStart (curLen + 1) bestStart bestLen rest
      else
        let (bs, bl) := if curLen > bestLen then (curStart, curLen) else (bestStart, bestLen)
        go (idx + 1) 0 0 bs bl rest
  go 0 0 0 0 0 gs

private def fmtIpv6Bytes (bs : List UInt8) : List UInt8 :=
  let gs : List Nat := (List.range 8).map fun i =>
    ((bs.getD (2 * i) 0).toNat <<< 8) ||| (bs.getD (2 * i + 1) 0).toNat
  let (bestStart, bestLen) := longestZeroRun gs
  if bestLen < 2 then
    joinByteLists 58 (gs.map fmtHex16Bytes)
  else if bestStart == 0 && bestLen == 8 then
    [58, 58]
  else if bestStart == 0 && bestLen == 6 then
    [58, 58] ++ fmtIpv4Bytes (bs.getD 12 0) (bs.getD 13 0) (bs.getD 14 0) (bs.getD 15 0)
  else if bestStart == 0 && bestLen == 5 && gs.getD 5 0 == 0xFFFF then
    stringToBytes "::ffff:" ++
      fmtIpv4Bytes (bs.getD 12 0) (bs.getD 13 0) (bs.getD 14 0) (bs.getD 15 0)
  else
    let left := joinByteLists 58 ((gs.take bestStart).map fmtHex16Bytes)
    let right := joinByteLists 58 ((gs.drop (bestStart + bestLen)).map fmtHex16Bytes)
    left ++ [58, 58] ++ right

private def parseAtonPart (bs : List UInt8) : Option Nat :=
  let rec go (base acc : Nat) : List UInt8 → Option Nat
    | [] => some acc
    | b :: rest =>
      let d? : Option Nat :=
        if base == 16 then parseHexDigit b
        else
          let n := b.toNat
          if 48 ≤ n && n < 48 + base then some (n - 48) else none
      match d? with
      | some d =>
        let next := acc * base + d
        if next > 0xFFFFFFFF then none else go base next rest
      | none => none
  match bs with
  | [] => none
  | 48 :: 120 :: rest | 48 :: 88 :: rest =>
    if rest.isEmpty then none else go 16 0 rest
  | 48 :: rest =>
    if rest.isEmpty then some 0 else go 8 0 rest
  | _ => go 10 0 bs

private def parseIpv4Aton (bs : List UInt8) : Option (List UInt8) :=
  let val? : Option Nat :=
    match splitByte 46 bs with
    | [p0] => parseAtonPart p0
    | [p0, p1] =>
      match parseAtonPart p0, parseAtonPart p1 with
      | some a, some b => if a ≤ 0xFF && b ≤ 0xFFFFFF then some ((a <<< 24) ||| b) else none
      | _, _ => none
    | [p0, p1, p2] =>
      match parseAtonPart p0, parseAtonPart p1, parseAtonPart p2 with
      | some a, some b, some c =>
        if a ≤ 0xFF && b ≤ 0xFF && c ≤ 0xFFFF then some ((a <<< 24) ||| (b <<< 16) ||| c) else none
      | _, _, _ => none
    | [p0, p1, p2, p3] =>
      match parseAtonPart p0, parseAtonPart p1, parseAtonPart p2, parseAtonPart p3 with
      | some a, some b, some c, some d =>
        if a ≤ 0xFF && b ≤ 0xFF && c ≤ 0xFF && d ≤ 0xFF then
          some ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d)
        else none
      | _, _, _, _ => none
    | _ => none
  val?.map fun v =>
    [UInt8.ofNat ((v >>> 24) &&& 0xFF), UInt8.ofNat ((v >>> 16) &&& 0xFF),
     UInt8.ofNat ((v >>> 8) &&& 0xFF), UInt8.ofNat (v &&& 0xFF)]

private def swap16 (n : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (((n &&& 0xFF) <<< 8) ||| ((n >>> 8) &&& 0xFF))

private def swap32 (n : Nat) : BitVec 32 :=
  let b0 := (n >>> 0) &&& 0xFF
  let b1 := (n >>> 8) &&& 0xFF
  let b2 := (n >>> 16) &&& 0xFF
  let b3 := (n >>> 24) &&& 0xFF
  BitVec.ofNat 32 ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)

/-! ## 1. Pure-Lean Byte-Order & IP Conversion Functions -/

/-- Host-to-network 16-bit byte swap (`uint16_t htons(uint16_t)`). -/
def htons (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u16 x] => .ok (.int .u16 (swap16 x.toNat)) m os
  | _ => .ub

/-- Network-to-host 16-bit byte swap (`uint16_t ntohs(uint16_t)`). -/
def ntohs (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u16 x] => .ok (.int .u16 (swap16 x.toNat)) m os
  | _ => .ub

/-- Host-to-network 32-bit byte swap (`uint32_t htonl(uint32_t)`). -/
def htonl (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 x] => .ok (.int .u32 (swap32 x.toNat)) m os
  | _ => .ub

/-- Network-to-host 32-bit byte swap (`uint32_t ntohl(uint32_t)`). -/
def ntohl (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 x] => .ok (.int .u32 (swap32 x.toNat)) m os
  | _ => .ub

/-- Pure POSIX `inet_pton(af, src, dst)` supporting strict IPv4 and full RFC 4291 IPv6. -/
def inetPton (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 af, srcVal, dstVal] =>
    if af.toInt == afInet then
      match srcVal, dstVal with
      | .ptr bs os_ ss, .ptr bd od sd =>
        match cstrBytes m bs os_ ss false with
        | some srcBs =>
          if !writableAt m dstVal 4 then .ub
          else
            match parseIpv4Strict srcBs with
            | none => .ok (.int .i32 0) m os
            | some out =>
              match m.writeBytes bd od sd (out.map MemByte.byte) with
              | some m' => .ok (.int .i32 1) m' os
              | none => .ub
        | none => .ub
      | _, _ => .ub
    else if af.toInt == afInet6 then
      match srcVal, dstVal with
      | .ptr bs os_ ss, .ptr bd od sd =>
        match cstrBytes m bs os_ ss false with
        | some srcBs =>
          if !writableAt m dstVal 16 then .ub
          else
            match parseIpv6 srcBs with
            | none => .ok (.int .i32 0) m os
            | some out =>
              match m.writeBytes bd od sd (out.map MemByte.byte) with
              | some m' => .ok (.int .i32 1) m' os
              | none => .ub
        | none => .ub
      | _, _ => .ub
    else if liveOrNull m srcVal && liveOrNull m dstVal then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEAFNOSUPPORT) os
    else .ub
  | _ => .ub

/-- Pure POSIX `inet_ntop(af, src, dst, size)` supporting IPv4 and canonical RFC 5952 IPv6. -/
def inetNtop (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 af, srcVal, dstVal, .int .u32 size] =>
    let writeFormatted (outBs : List UInt8) : ExtOutcome :=
      if size.toNat == 0 then
        if liveOrNull m dstVal then .ok .null (setErrno m os errnoENOSPC) os else .ub
      else if !writableAt m dstVal size.toNat then .ub
      else if size.toNat < outBs.length + 1 then
        .ok .null (setErrno m os errnoENOSPC) os
      else
        match dstVal with
        | .ptr bd od sd =>
          match m.writeBytes bd od sd ((outBs ++ [0]).map MemByte.byte) with
          | some m' => .ok dstVal m' os
          | none => .ub
        | _ => .ub
    if af.toInt == afInet then
      match srcVal with
      | .ptr bs os_ ss =>
        match (m.readBytes bs os_ ss 4).bind allConcreteBytes with
        | some [b0, b1, b2, b3] => writeFormatted (fmtIpv4Bytes b0 b1 b2 b3)
        | _ => .ub
      | _ => .ub
    else if af.toInt == afInet6 then
      match srcVal with
      | .ptr bs os_ ss =>
        match (m.readBytes bs os_ ss 16).bind allConcreteBytes with
        | some bs16 =>
          if bs16.length == 16 then writeFormatted (fmtIpv6Bytes bs16) else .ub
        | none => .ub
      | _ => .ub
    else if liveOrNull m srcVal && liveOrNull m dstVal then
      .ok .null (setErrno m os errnoEAFNOSUPPORT) os
    else .ub
  | _ => .ub

/-- Pure `inet_aton(cp, inp)` supporting 1/2/3/4-part decimal/octal/hex IPv4 addresses. -/
def inetAton (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss, inpVal] =>
    match cstrBytes m bs os_ ss false with
    | none => .ub
    | some srcBs =>
      let dstOk : Bool :=
        match inpVal with
        | .null => true
        | .ptr _ _ _ => writableAt m inpVal 4
        | _ => false
      if !dstOk then .ub
      else
        match parseIpv4Aton srcBs with
        | none => .ok (.int .i32 0) m os
        | some out =>
          match inpVal with
          | .null => .ok (.int .i32 1) m os
          | .ptr bd od sd =>
            match m.writeBytes bd od sd (out.map MemByte.byte) with
            | some m' => .ok (.int .i32 1) m' os
            | none => .ub
          | _ => .ub
  | _ => .ub

/-- Pure `inet_addr(cp)` returning network-order IPv4 `u32` or `INADDR_NONE` (`0xFFFFFFFF`). -/
def inetAddr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    match cstrBytes m bs os_ ss false with
    | none => .ub
    | some srcBs =>
      match parseIpv4Aton srcBs with
      | none => .ok (.int .u32 inaddrNone) m os
      | some out => .ok (.int .u32 (BitVec.ofNat 32 (decodeLeNat out))) m os
  | _ => .ub

/-- Pure `inet_ntoa(struct in_addr)` formatting into a cached static 16-byte buffer in `Mem`. -/
def inetNtoa (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  let bytes4? : Option (List UInt8) :=
    match args with
    | [.agg bs] =>
      if bs.length == 4 then allConcreteBytes bs else none
    | [.int .u32 v] =>
      let n := v.toNat
      some [UInt8.ofNat (n &&& 0xFF), UInt8.ofNat ((n >>> 8) &&& 0xFF),
            UInt8.ofNat ((n >>> 16) &&& 0xFF), UInt8.ofNat ((n >>> 24) &&& 0xFF)]
    | _ => none
  match bytes4? with
  | some [b0, b1, b2, b3] =>
    let outBs := (fmtIpv4Bytes b0 b1 b2 b3 ++ [0]).map MemByte.byte
    match getExtVals os "__inet_ntoa_buf" with
    | [.ptr bid off sub] =>
      match m.writeBytes bid off sub outBs with
      | some m' => .ok (.ptr bid off sub) m' os
      | none => .ub
    | _ =>
      let init := outBs ++ List.replicate (16 - outBs.length) (.byte 0)
      match allocRawBlock o 0 1 (by decide) .rw .global init m with
      | some (ptrVal, m') =>
        .ok ptrVal m' (setExtVals os "__inet_ntoa_buf" [ptrVal])
      | none => .ub
  | _ => .ub

/-! ## 2. Core Socket Syscalls -/

/-- `socket(domain, type, protocol)` with fresh open-fd tracking via `openResult`. -/
def socket (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 _, .int .i32 _] =>
    if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
    else
      let fd := openResult o os
      if fd == -1 then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
      else
        .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m { os with openFds := fd :: os.openFds }
  | _ => .ub

/-- `socketpair(domain, type, protocol, sv[2])` allocating two fresh open fds into `sv`. -/
def socketpair (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 _, .int .i32 _, .ptr bf of_ sf] =>
    if !writableAt m (.ptr bf of_ sf) 8 then .ub
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
    else
      let fd0 := pickFreshFd o.nums[0]? os.openFds
      let fd1 := pickFreshFd o.nums[1]? (fd0 :: os.openFds)
      match m.writeBytes bf of_ sf (leI32 fd0.toInt ++ leI32 fd1.toInt) with
      | some m' => .ok (.int .i32 0) m' { os with openFds := fd1 :: fd0 :: os.openFds }
      | none => .ub
  | _ => .ub

/-- Unwrap a direct pointer (`Val.ptr`/`Val.null`) or glibc's 8-byte transparent union
`__SOCKADDR_ARG` / `__CONST_SOCKADDR_ARG` (`Val.agg`). -/
def unwrapSockaddrArg : Val → Option Val
  | v@(.ptr _ _ _) => some v
  | .null => some .null
  | .agg bs => Mem.decodePtr bs
  | _ => none

/-- `bind(sockfd, addr, addrlen)` validating open fd and readable sockaddr bytes. -/
def sockBind (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrArg, .int .u32 addrlen] =>
    match unwrapSockaddrArg addrArg with
    | some (.ptr ba oa sa) =>
      if fdIsOpen os fd && readableAt m (.ptr ba oa sa) addrlen.toNat then
        if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINVAL)) os
        else
          .ok (.int .i32 0) m os
      else .ub
    | _ => .ub
  | _ => .ub

/-- `connect(sockfd, addr, addrlen)` validating open fd and readable sockaddr bytes (supports `EINPROGRESS`). -/
def connect (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrArg, .int .u32 addrlen] =>
    match unwrapSockaddrArg addrArg with
    | some (.ptr ba oa sa) =>
      if fdIsOpen os fd && readableAt m (.ptr ba oa sa) addrlen.toNat then
        if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoECONNREFUSED)) os
        else
          .ok (.int .i32 0) m os
      else .ub
    | _ => .ub
  | _ => .ub

/-- `listen(sockfd, backlog)` validating open fd. -/
def listen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _] =>
    if fdIsOpen os fd then
      if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINVAL)) os
      else
        .ok (.int .i32 0) m os
    else .ub
  | _ => .ub

/-- `shutdown(sockfd, how)` validating open fd. -/
def shutdown (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _] =>
    if fdIsOpen os fd then
      if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoENOTCONN)) os
      else
        .ok (.int .i32 0) m os
    else .ub
  | _ => .ub

private def acceptCore (o : Oracle) (fd : BitVec 32) (addrVal addrlenVal : Val)
    (m : Mem) (os : OSState) : ExtOutcome :=
  if !fdIsOpen os fd then .ub
  else
    let addrCap? : Option (Option (BlockId × Int64 × SubObj × BlockId × Int64 × SubObj × Nat)) :=
      match unwrapSockaddrArg addrVal, addrlenVal with
      | some .null, .null => some none
      | some .null, .ptr bl ol sl =>
        if writableAt m (.ptr bl ol sl) 4 then some none else none
      | some (.ptr ba oa sa), .ptr bl ol sl =>
        match readLeU32 m bl ol sl with
        | some cap =>
          if writableAt m (.ptr bl ol sl) 4 && writableAt m (.ptr ba oa sa) cap then
            some (some (ba, oa, sa, bl, ol, sl, cap))
          else none
        | none => none
      | _, _ => none
    match addrCap? with
    | none => .ub
    | some outPeer? =>
      if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
      else
        let newFd := openResult o os
        if newFd == -1 then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
        else
          let os' := { os with openFds := newFd :: os.openFds }
          match outPeer? with
          | none => .ok (.int .i32 (BitVec.ofInt 32 newFd.toInt)) m os'
          | some (ba, oa, sa, bl, ol, sl, cap) =>
            let raw := if o.bytes.isEmpty then List.replicate (min cap 16) (0 : UInt8) else o.bytes
            let written := raw.take cap
            match m.writeBytes ba oa sa (written.map MemByte.byte) with
            | some m1 =>
              match m1.writeBytes bl ol sl (leU32 (min raw.length (2 ^ 31 - 1))) with
              | some m2 => .ok (.int .i32 (BitVec.ofInt 32 newFd.toInt)) m2 os'
              | none => .ub
            | none => .ub

/-- `accept(sockfd, addr, addrlen)` allocating a fresh fd and optionally writing peer sockaddr. -/
def accept (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrVal, addrlenVal] => acceptCore o fd addrVal addrlenVal m os
  | _ => .ub

/-- `accept4(sockfd, addr, addrlen, flags)` allocating a fresh fd and optionally writing peer sockaddr. -/
def accept4 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrVal, addrlenVal, .int .i32 _] => acceptCore o fd addrVal addrlenVal m os
  | _ => .ub

private def sendCore (o : Oracle) (fd : BitVec 32) (bufVal : Val) (len : Nat)
    (destOpt : Option (Val × Nat)) (m : Mem) (os : OSState) : ExtOutcome :=
  if !fdIsOpen os fd then .ub
  else
    let bufOk : Bool :=
      if len == 0 then liveOrNull m bufVal
      else
        match bufVal with
        | .ptr bb ob sb => ((m.readBytes bb ob sb len).bind (memBytesConcrete m)).isSome
        | _ => false
    let destOk : Bool :=
      match destOpt with
      | none => true
      | some (dv, alen) =>
        match unwrapSockaddrArg dv with
        | some .null => alen == 0
        | some (.ptr ba oa sa) => readableAt m (.ptr ba oa sa) alen
        | _ => false
    if !(bufOk && destOk) then .ub
    else if o.fail then
      .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
    else
      let maxRet := min len (2 ^ 63 - 1)
      let sent := min maxRet (if o.num > 0 then o.num.toNat else maxRet)
      .ok (.int .i64 (BitVec.ofNat 64 sent)) m os

/-- `send(sockfd, buf, len, flags)` verifying readable/initialized buffer bytes. -/
def send (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 _] =>
    sendCore o fd bufVal len.toNat none m os
  | _ => .ub

/-- `sendto(sockfd, buf, len, flags, dest_addr, addrlen)` verifying buffer and optional destination sockaddr. -/
def sendto (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 _, destVal, .int .u32 alen] =>
    sendCore o fd bufVal len.toNat (some (destVal, alen.toNat)) m os
  | _ => .ub

private def recvCore (o : Oracle) (fd : BitVec 32) (bufVal : Val) (len : Nat)
    (srcOpt : Option (Val × Val)) (m : Mem) (os : OSState) : ExtOutcome :=
  if !fdIsOpen os fd then .ub
  else
    let bufOk : Bool :=
      if len == 0 then liveOrNull m bufVal
      else writableAt m bufVal len
    let srcCap? : Option (Option (BlockId × Int64 × SubObj × BlockId × Int64 × SubObj × Nat)) :=
      match srcOpt with
      | none => some none
      | some (sv, lv) =>
        match unwrapSockaddrArg sv, lv with
        | some .null, .null => some none
        | some .null, .ptr bl ol sl =>
          if writableAt m (.ptr bl ol sl) 4 then some none else none
        | some (.ptr ba oa sa), .ptr bl ol sl =>
          match readLeU32 m bl ol sl with
          | some cap =>
            if writableAt m (.ptr bl ol sl) 4 && writableAt m (.ptr ba oa sa) cap then
              some (some (ba, oa, sa, bl, ol, sl, cap))
            else none
          | none => none
        | _, _ => none
    if !bufOk then .ub
    else
      match srcCap? with
      | none => .ub
      | some outPeer? =>
        if o.fail then
          .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
        else
          let maxLen := min len (2 ^ 63 - 1)
          let payload := o.bytes.take maxLen
          let m1? : Option Mem :=
            if payload.isEmpty then some m
            else
              match bufVal with
              | .ptr bb ob sb => m.writeBytes bb ob sb (payload.map MemByte.byte)
              | _ => none
          match m1? with
          | none => .ub
          | some m1 =>
            match outPeer? with
            | none => .ok (.int .i64 (BitVec.ofNat 64 payload.length)) m1 os
            | some (ba, oa, sa, bl, ol, sl, cap) =>
              let peerBs := o.bytesList[0]?.getD []
              match m1.writeBytes ba oa sa ((peerBs.take cap).map MemByte.byte) with
              | some m2 =>
                match m2.writeBytes bl ol sl (leU32 peerBs.length) with
                | some m3 => .ok (.int .i64 (BitVec.ofNat 64 payload.length)) m3 os
                | none => .ub
              | none => .ub

/-- `recv(sockfd, buf, len, flags)` writing oracle bytes into writable `buf`. -/
def recv (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 _] =>
    recvCore o fd bufVal len.toNat none m os
  | _ => .ub

/-- `recvfrom(sockfd, buf, len, flags, src_addr, addrlen)` writing payload and optional peer sockaddr. -/
def recvfrom (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 _, srcVal, addrlenVal] =>
    recvCore o fd bufVal len.toNat (some (srcVal, addrlenVal)) m os
  | _ => .ub

private def readSendIovecs (m : Mem) (bi : BlockId) (oi : Int64) (si : SubObj) :
    Nat → Nat → Option Nat
  | 0, _ => some 0
  | n + 1, idx =>
    match readPtrAt m bi (ptrAddOff oi (idx * sizeofIovec)) si,
          readLeU64 m bi (ptrAddOff oi (idx * sizeofIovec + 8)) si with
    | some iovBase, some iovLen =>
      let ok : Bool :=
        if iovLen == 0 then liveOrNull m iovBase
        else
          match iovBase with
          | .ptr bv ov sv => ((m.readBytes bv ov sv iovLen).bind (memBytesConcrete m)).isSome
          | _ => false
      if ok then (readSendIovecs m bi oi si n (idx + 1)).map (iovLen + ·)
      else none
    | _, _ => none

private def validateSendMsghdr (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) : Option Nat :=
  if !readableAt m (.ptr b off sub) sizeofMsghdr then none
  else
    match readPtrAt m b off sub,
          readLeU32 m b (ptrAddOff off 8) sub,
          readPtrAt m b (ptrAddOff off 16) sub,
          readLeU64 m b (ptrAddOff off 24) sub,
          readPtrAt m b (ptrAddOff off 32) sub,
          readLeU64 m b (ptrAddOff off 40) sub with
    | some msgName, some nameLen, some msgIov, some iovLen, some msgCtrl, some ctrlLen =>
      let nameOk := if nameLen == 0 then liveOrNull m msgName else readableAt m msgName nameLen
      let ctrlOk := if ctrlLen == 0 then liveOrNull m msgCtrl else readableAt m msgCtrl ctrlLen
      if !(nameOk && ctrlOk && iovLen ≤ 1024) then none
      else if iovLen == 0 then
        if liveOrNull m msgIov then some 0 else none
      else
        match msgIov with
        | .ptr bi oi si =>
          if readableAt m msgIov (iovLen * sizeofIovec) then
            readSendIovecs m bi oi si iovLen 0
          else none
        | _ => none
    | _, _, _, _, _, _ => none

/-- `sendmsg(sockfd, msg, flags)` validating `msghdr` and every `iovec` buffer for readability/init. -/
def sendmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bm om sm, .int .i32 _] =>
    if !fdIsOpen os fd then .ub
    else
      match validateSendMsghdr m bm om sm with
      | none => .ub
      | some total =>
        if o.fail then
          .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
        else
          let maxRet := min total (2 ^ 63 - 1)
          let sent := min maxRet (if o.num > 0 then o.num.toNat else maxRet)
          .ok (.int .i64 (BitVec.ofNat 64 sent)) m os
  | _ => .ub

private def validateSendMmsghdrs (m : Mem) (bv : BlockId) (ov : Int64) (sv : SubObj) :
    Nat → Nat → Option (List Nat)
  | 0, _ => some []
  | n + 1, idx =>
    match validateSendMsghdr m bv (ptrAddOff ov (idx * sizeofMmsghdr)) sv,
          validateSendMmsghdrs m bv ov sv n (idx + 1) with
    | some tot, some rest => some (tot :: rest)
    | _, _ => none

private def writeSendMmsgLens (o : Oracle) (bv : BlockId) (ov : Int64) (sv : SubObj)
    (m : Mem) (idx : Nat) : List Nat → Option Mem
  | [] => some m
  | tot :: rest =>
    let sent :=
      match o.nums[idx]? with
      | some k => if k > 0 then min tot k.toNat else tot
      | none => tot
    match m.writeBytes bv (ptrAddOff ov (idx * sizeofMmsghdr + 56)) sv (leU32 sent) with
    | some m1 => writeSendMmsgLens o bv ov sv m1 (idx + 1) rest
    | none => none

/-- `sendmmsg(sockfd, msgvec, vlen, flags)` validating all `mmsghdr` entries and writing `msg_len`. -/
def sendmmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, msgvecVal, .int .u32 vlen, .int .i32 _] =>
    if !fdIsOpen os fd then .ub
    else if vlen.toNat == 0 then
      if !liveOrNull m msgvecVal then .ub
      else if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
      else .ok (.int .i32 0) m os
    else
      match msgvecVal with
      | .ptr bv ov sv =>
        if !writableAt m msgvecVal (vlen.toNat * sizeofMmsghdr) then .ub
        else
          match validateSendMmsghdrs m bv ov sv vlen.toNat 0 with
          | none => .ub
          | some totals =>
            if o.fail then
              .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
            else
              let count := min vlen.toNat (if o.num > 0 then o.num.toNat else vlen.toNat)
              match writeSendMmsgLens o bv ov sv m 0 (totals.take count) with
              | some m' => .ok (.int .i32 (BitVec.ofNat 32 count)) m' os
              | none => .ub
      | _ => .ub
  | _ => .ub

private def readRecvIovecs (m : Mem) (bi : BlockId) (oi : Int64) (si : SubObj) :
    Nat → Nat → Option (List (Val × Nat))
  | 0, _ => some []
  | n + 1, idx =>
    match readPtrAt m bi (ptrAddOff oi (idx * sizeofIovec)) si,
          readLeU64 m bi (ptrAddOff oi (idx * sizeofIovec + 8)) si with
    | some iovBase, some iovLen =>
      let ok : Bool :=
        if iovLen == 0 then liveOrNull m iovBase
        else writableAt m iovBase iovLen
      if ok then (readRecvIovecs m bi oi si n (idx + 1)).map ((iovBase, iovLen) :: ·)
      else none
    | _, _ => none

private def scatterIovecs (m : Mem) (payload : List UInt8) :
    List (Val × Nat) → Option (Nat × Mem)
  | [] => some (0, m)
  | (baseVal, iovLen) :: rest =>
    if iovLen == 0 || payload.isEmpty then
      scatterIovecs m payload rest
    else
      let chunk := payload.take iovLen
      match baseVal with
      | .ptr bv ov sv =>
        match m.writeBytes bv ov sv (chunk.map MemByte.byte) with
        | some m1 =>
          (scatterIovecs m1 (payload.drop chunk.length) rest).map fun (w, m2) =>
            (chunk.length + w, m2)
        | none => none
      | _ => none

private def recvIntoMsghdr (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (payload : List UInt8) (peer? : Option (List UInt8)) (msgFlags : Int)
    (doWrite : Bool) : Option (Nat × Mem) :=
  if !writableAt m (.ptr b off sub) sizeofMsghdr then none
  else
    match readPtrAt m b off sub,
          readLeU32 m b (ptrAddOff off 8) sub,
          readPtrAt m b (ptrAddOff off 16) sub,
          readLeU64 m b (ptrAddOff off 24) sub,
          readPtrAt m b (ptrAddOff off 32) sub,
          readLeU64 m b (ptrAddOff off 40) sub with
    | some msgName, some nameLen, some msgIov, some iovLen, some msgCtrl, some ctrlLen =>
      let nameOk := if nameLen == 0 then liveOrNull m msgName else writableAt m msgName nameLen
      let ctrlOk := if ctrlLen == 0 then liveOrNull m msgCtrl else writableAt m msgCtrl ctrlLen
      if !(nameOk && ctrlOk && iovLen ≤ 1024) then none
      else
        let iovecs? : Option (List (Val × Nat)) :=
          if iovLen == 0 then
            if liveOrNull m msgIov then some [] else none
          else
            match msgIov with
            | .ptr bi oi si =>
              if readableAt m msgIov (iovLen * sizeofIovec) then
                readRecvIovecs m bi oi si iovLen 0
              else none
            | _ => none
        match iovecs? with
        | none => none
        | some iovecs =>
          if !doWrite then some (0, m)
          else
            match scatterIovecs m payload iovecs with
            | none => none
            | some (written, m1) =>
              let m2? : Option Mem :=
                match msgName, peer? with
                | .ptr bn on sn, some peerBs =>
                  match m1.writeBytes bn on sn ((peerBs.take nameLen).map MemByte.byte) with
                  | some mPeer => mPeer.writeBytes b (ptrAddOff off 8) sub (leU32 peerBs.length)
                  | none => none
                | _, _ => some m1
              match m2? with
              | none => none
              | some m2 =>
                match m2.writeBytes b (ptrAddOff off 48) sub (leI32 msgFlags) with
                | some m3 => some (written, m3)
                | none => none
    | _, _, _, _, _, _ => none

/-- `recvmsg(sockfd, msg, flags)` scattering oracle bytes across `msg_iov` and updating metadata. -/
def recvmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bm om sm, .int .i32 _] =>
    if !fdIsOpen os fd then .ub
    else
      match recvIntoMsghdr m bm om sm o.bytes o.bytesList[0]? (o.nums[0]?.getD 0) (!o.fail) with
      | none => .ub
      | some (written, m') =>
        if o.fail then
          .ok (.int .i64 (BitVec.ofInt 64 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
        else
          .ok (.int .i64 (BitVec.ofNat 64 written)) m' os
  | _ => .ub

private def validateRecvMmsghdrs (m : Mem) (bv : BlockId) (ov : Int64) (sv : SubObj) :
    Nat → Nat → Bool
  | 0, _ => true
  | n + 1, idx =>
    match recvIntoMsghdr m bv (ptrAddOff ov (idx * sizeofMmsghdr)) sv [] none 0 false with
    | some _ => validateRecvMmsghdrs m bv ov sv n (idx + 1)
    | none => false

private def fillRecvMmsghdrs (o : Oracle) (bv : BlockId) (ov : Int64) (sv : SubObj)
    (msgs : List (List UInt8)) (m : Mem) : Nat → Nat → Option Mem
  | 0, _ => some m
  | n + 1, idx =>
    let hdrOff := ptrAddOff ov (idx * sizeofMmsghdr)
    let payload := msgs[idx]?.getD []
    let fl := o.nums[idx]?.getD 0
    match recvIntoMsghdr m bv hdrOff sv payload none fl true with
    | some (written, m1) =>
      match m1.writeBytes bv (ptrAddOff hdrOff 56) sv (leU32 written) with
      | some m2 => fillRecvMmsghdrs o bv ov sv msgs m2 n (idx + 1)
      | none => none
    | none => none

/-- `recvmmsg(sockfd, msgvec, vlen, flags, timeout)` filling `mmsghdr` entries from `o.bytesList`. -/
def recvmmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, msgvecVal, .int .u32 vlen, .int .i32 _, tmoVal] =>
    let tmoOk := match tmoVal with | .null => true | _ => readableAt m tmoVal timespecBytes
    if !(fdIsOpen os fd && tmoOk) then .ub
    else if vlen.toNat == 0 then
      if !liveOrNull m msgvecVal then .ub
      else if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
      else .ok (.int .i32 0) m os
    else
      match msgvecVal with
      | .ptr bv ov sv =>
        if !(writableAt m msgvecVal (vlen.toNat * sizeofMmsghdr) &&
             validateRecvMmsghdrs m bv ov sv vlen.toNat 0) then .ub
        else if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEAGAIN)) os
        else
          let msgs :=
            if o.bytesList.isEmpty then (if o.bytes.isEmpty then [] else [o.bytes])
            else o.bytesList
          let maxMsgs := if o.num > 0 then min msgs.length o.num.toNat else msgs.length
          let count := min vlen.toNat maxMsgs
          match fillRecvMmsghdrs o bv ov sv msgs m count 0 with
          | some m' => .ok (.int .i32 (BitVec.ofNat 32 count)) m' os
          | none => .ub
      | _ => .ub
  | _ => .ub

/-- `getsockopt(sockfd, level, optname, optval, optlen)` writing option value (defaults to 4 zero bytes). -/
def getsockopt (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _, .int .i32 _, optvalVal, .ptr bl ol sl] =>
    if !fdIsOpen os fd then .ub
    else
      match readLeU32 m bl ol sl with
      | none => .ub
      | some cap =>
        let optOk := if cap == 0 then liveOrNull m optvalVal else writableAt m optvalVal cap
        if !(writableAt m (.ptr bl ol sl) 4 && optOk) then .ub
        else if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINVAL)) os
        else
          let raw :=
            if o.bytes.isEmpty then List.replicate (min cap 4) (0 : UInt8)
            else if cap == 4 && o.bytes.length < 4 then o.bytes ++ List.replicate (4 - o.bytes.length) (0 : UInt8)
            else o.bytes
          let out := raw.take cap
          let m1? : Option Mem :=
            if out.isEmpty then some m
            else
              match optvalVal with
              | .ptr bo oo so => m.writeBytes bo oo so (out.map MemByte.byte)
              | _ => none
          match m1? with
          | some m1 =>
            match m1.writeBytes bl ol sl (leU32 out.length) with
            | some m2 => .ok (.int .i32 0) m2 os
            | none => .ub
          | none => .ub
  | _ => .ub

/-- `setsockopt(sockfd, level, optname, optval, optlen)` validating open fd and readable `optval`. -/
def setsockopt (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _, .int .i32 _, optvalVal, .int .u32 optlen] =>
    let optOk :=
      if optlen.toNat == 0 then liveOrNull m optvalVal
      else readableAt m optvalVal optlen.toNat
    if !(fdIsOpen os fd && optOk) then .ub
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINVAL)) os
    else
      .ok (.int .i32 0) m os
  | _ => .ub

private def sockAddrQuery (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrArg, .ptr bl ol sl] =>
    match unwrapSockaddrArg addrArg with
    | some (.ptr ba oa sa) =>
      if !fdIsOpen os fd then .ub
      else
        match readLeU32 m bl ol sl with
        | none => .ub
        | some cap =>
          if !(writableAt m (.ptr bl ol sl) 4 && writableAt m (.ptr ba oa sa) cap) then .ub
          else if o.fail then
            .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoENOTCONN)) os
          else
            let raw := if o.bytes.isEmpty then List.replicate (min cap 16) (0 : UInt8) else o.bytes
            match m.writeBytes ba oa sa ((raw.take cap).map MemByte.byte) with
            | some m1 =>
              match m1.writeBytes bl ol sl (leU32 (min raw.length (2 ^ 31 - 1))) with
              | some m2 => .ok (.int .i32 0) m2 os
              | none => .ub
            | none => .ub
    | _ => .ub
  | _ => .ub

/-- `getsockname(sockfd, addr, addrlen)` writing local socket address and length. -/
def getsockname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  sockAddrQuery o args m os

/-- `getpeername(sockfd, addr, addrlen)` writing peer socket address and length. -/
def getpeername (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  sockAddrQuery o args m os

/-! ## 3. I/O Multiplexing (`poll`, `ppoll`, `select`, `pselect`, `epoll_*`) -/

private def validatePollfds (m : Mem) (os : OSState) (bf : BlockId) (of_ : Int64) (sf : SubObj) :
    Nat → Nat → Option (List Int)
  | 0, _ => some []
  | n + 1, idx =>
    match readLeI32 m bf (ptrAddOff of_ (idx * sizeofPollfd)) sf with
    | none => none
    | some fdVal =>
      let fdOk : Bool :=
        if fdVal < 0 then true
        else
          decide (Int32.ofInt fdVal ∈ os.openFds) &&
            (readLeU16 m bf (ptrAddOff of_ (idx * sizeofPollfd + 4)) sf).isSome
      if fdOk then (validatePollfds m os bf of_ sf n (idx + 1)).map (fdVal :: ·)
      else none

private def writePollRevents (o : Oracle) (bf : BlockId) (of_ : Int64) (sf : SubObj)
    (m : Mem) (idx : Nat) (accReady : Nat) : List Int → Option (Mem × Nat)
  | [] => some (m, accReady)
  | fdVal :: rest =>
    let rev : Int := if fdVal < 0 then 0 else o.nums[idx]?.getD 0
    let rev16 := (BitVec.ofInt 16 rev).toInt
    let ready' := if rev16 != 0 then accReady + 1 else accReady
    match m.writeBytes bf (ptrAddOff of_ (idx * sizeofPollfd + 6)) sf (leI16 rev16) with
    | some m1 => writePollRevents o bf of_ sf m1 (idx + 1) ready' rest
    | none => none

private def pollCore (o : Oracle) (fdsVal : Val) (nfds : Nat) (m : Mem) (os : OSState) : ExtOutcome :=
  if nfds == 0 then
    if !liveOrNull m fdsVal then .ub
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINTR)) os
    else .ok (.int .i32 0) m os
  else
    match fdsVal with
    | .ptr bf of_ sf =>
      if !writableAt m fdsVal (nfds * sizeofPollfd) then .ub
      else
        match validatePollfds m os bf of_ sf nfds 0 with
        | none => .ub
        | some fdList =>
          if o.fail then
            .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINTR)) os
          else
            match writePollRevents o bf of_ sf m 0 0 fdList with
            | some (m', ready) =>
              .ok (.int .i32 (BitVec.ofNat 32 ready)) m' os
            | none => .ub
    | _ => .ub

/-- `poll(fds, nfds, timeout)` validating `pollfd` entries and writing oracle `revents`. -/
def poll (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [fdsVal, .int .u64 nfds, .int .i32 _] => pollCore o fdsVal nfds.toNat m os
  | _ => .ub

/-- `ppoll(fds, nfds, tmo_p, sigmask)` validating optional timeout/sigmask and polling `fds`. -/
def ppoll (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [fdsVal, .int .u64 nfds, tmoVal, sigVal] =>
    let tmoOk := match tmoVal with | .null => true | _ => readableAt m tmoVal timespecBytes
    let sigOk := match sigVal with | .null => true | _ => readableAt m sigVal sigsetBytes
    if tmoOk && sigOk then pollCore o fdsVal nfds.toNat m os else .ub
  | _ => .ub

private def countFdSetBits (nfds : Nat) (bs : List UInt8) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    if i >= nfds then acc
    else
      let b := bs.getD (i / 8) 0
      let bit := (b.toNat >>> (i % 8)) &&& 1
      go (i + 1) (acc + bit)
  go 0 0

private def writeFdSetOpt (m : Mem) (nfds : Nat) (fdsVal : Val) (mask? : Option (List UInt8)) :
    Option (Mem × Nat) :=
  match fdsVal with
  | .ptr b off sub =>
    let bs := mask?.getD []
    let padded := (bs.take fdSetBytes) ++ List.replicate (fdSetBytes - min bs.length fdSetBytes) 0
    (m.writeBytes b off sub (padded.map MemByte.byte)).map fun m' => (m', countFdSetBits nfds padded)
  | _ => some (m, 0)

private def selectCore (o : Oracle) (nfds : Int) (rfds wfds efds tmoVal : Val)
    (m : Mem) (os : OSState) : ExtOutcome :=
  let fdSetOk (v : Val) : Bool :=
    match v with
    | .null => true
    | _ => writableAt m v fdSetBytes
  let tmoOk : Bool :=
    match tmoVal with
    | .null => true
    | _ => readableAt m tmoVal timespecBytes
  if !(fdSetOk rfds && fdSetOk wfds && fdSetOk efds && tmoOk) then .ub
  else if nfds < 0 || nfds > 1024 then
    .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEINVAL) os
  else if o.fail then
    .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINTR)) os
  else
    let nf := nfds.toNat
    match (writeFdSetOpt m nf rfds o.bytesList[0]?).bind fun (m1, c1) =>
          (writeFdSetOpt m1 nf wfds o.bytesList[1]?).bind fun (m2, c2) =>
          (writeFdSetOpt m2 nf efds o.bytesList[2]?).map fun (m3, c3) => (m3, c1 + c2 + c3) with
    | some (m', ready) =>
      .ok (.int .i32 (BitVec.ofNat 32 ready)) m' os
    | none => .ub

/-- `select(nfds, readfds, writefds, exceptfds, timeout)` validating 128-byte `fd_set` masks. -/
def select (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 nfds, rfds, wfds, efds, tmoVal] =>
    selectCore o nfds.toInt rfds wfds efds tmoVal m os
  | _ => .ub

/-- `pselect(nfds, readfds, writefds, exceptfds, timeout, sigmask)` validating `fd_set`s and `sigmask`. -/
def pselect (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 nfds, rfds, wfds, efds, tmoVal, sigVal] =>
    let sigOk := match sigVal with | .null => true | _ => readableAt m sigVal sigsetBytes
    if sigOk then selectCore o nfds.toInt rfds wfds efds tmoVal m os else .ub
  | _ => .ub

/-- `epoll_create(size)` allocating a fresh epoll file descriptor. -/
def epollCreate (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 sz] =>
    if sz.toInt ≤ 0 then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEINVAL) os
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
    else
      let fd := openResult o os
      if fd == -1 then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
      else
        .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m { os with openFds := fd :: os.openFds }
  | _ => .ub

/-- `epoll_create1(flags)` allocating a fresh epoll file descriptor via `openResult`. -/
def epollCreate1 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _] =>
    if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
    else
      let fd := openResult o os
      if fd == -1 then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEMFILE)) os
      else
        .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m { os with openFds := fd :: os.openFds }
  | _ => .ub

/-- `epoll_ctl(epfd, op, fd, event)` validating open `epfd`/`fd` and optional 12-byte `epoll_event`. -/
def epollCtl (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 epfd, .int .i32 _, .int .i32 fd, evVal] =>
    let evOk := match evVal with | .null => true | _ => readableAt m evVal sizeofEpollEvent
    if !(fdIsOpen os epfd && fdIsOpen os fd && evOk) then .ub
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINVAL)) os
    else
      .ok (.int .i32 0) m os
  | _ => .ub

/-- `epoll_wait(epfd, events, maxevents, timeout)` writing up to `maxevents` 12-byte packed events. -/
def epollWait (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 epfd, .ptr be oe se, .int .i32 maxevents, .int .i32 _] =>
    if !(fdIsOpen os epfd && maxevents.toInt > 0) then .ub
    else
      let maxN := maxevents.toInt.toNat
      if !writableAt m (.ptr be oe se) (maxN * sizeofEpollEvent) then .ub
      else if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINTR)) os
      else
        let count := min maxN (o.bytes.length / sizeofEpollEvent)
        match m.writeBytes be oe se ((o.bytes.take (count * sizeofEpollEvent)).map MemByte.byte) with
        | some m' => .ok (.int .i32 (BitVec.ofNat 32 count)) m' os
        | none => .ub
  | _ => .ub

/-- `epoll_pwait(epfd, events, maxevents, timeout, sigmask)` validating `sigmask` and waiting for events. -/
def epollPwait (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [epfdVal, evVal, maxVal, tmoVal, sigVal] =>
    let sigOk := match sigVal with | .null => true | _ => readableAt m sigVal sigsetBytes
    if sigOk then epollWait o [epfdVal, evVal, maxVal, tmoVal] m os else .ub
  | _ => .ub

/-! ## 4. DNS, Interfaces, Host/Service DB & Resolver -/

private def allocAddrinfoChain (o : Oracle) (m : Mem) (allocIdx : Nat) (nextPtr : Val) :
    Nat → Option (Val × Mem)
  | 0 => some (nextPtr, m)
  | rem + 1 =>
    let i := rem
    let flags := o.nums[4 * i]?.getD 0
    let family := o.nums[4 * i + 1]?.getD afInet
    let socktype := o.nums[4 * i + 2]?.getD 1
    let proto := o.nums[4 * i + 3]?.getD 0
    let minSaLen : Nat := if family == afInet6 then 28 else 16
    let saBsRaw := o.bytesList[2 * i]?.getD []
    let saBs : List UInt8 :=
      if saBsRaw.length >= minSaLen then saBsRaw
      else if saBsRaw.isEmpty then
        let fam := (BitVec.ofInt 16 family).toNat
        [UInt8.ofNat (fam &&& 0xff), UInt8.ofNat ((fam >>> 8) &&& 0xff)] ++ List.replicate (minSaLen - 2) 0
      else saBsRaw ++ List.replicate (minSaLen - saBsRaw.length) 0
    let canonBs := o.bytesList[2 * i + 1]?.getD []
    let dom := AllocDomain.customHeap "addrinfo"
    let step1 : Option (Val × Nat × Mem × Nat) :=
      (allocRawBlock o allocIdx 8 (by decide) .rw dom (saBs.map MemByte.byte) m).map
        fun (p, m1) => (p, saBs.length, m1, allocIdx + 1)
    match step1 with
    | none => none
    | some (addrPtr, addrLen, m1, idx1) =>
      let step2 : Option (Val × Mem × Nat) :=
        if canonBs.isEmpty then some (.null, m1, idx1)
        else
          (allocCstrBlock o idx1 .rw dom canonBs m1).map
            fun (p, m2) => (p, m2, idx1 + 1)
      match step2 with
      | none => none
      | some (canonPtr, m2, idx2) =>
        let nodeBytes : List MemByte :=
          leI32 flags ++ leI32 family ++ leI32 socktype ++ leI32 proto ++
          leU32 addrLen ++ List.replicate 4 (.byte 0) ++
          encodeValPtr addrPtr ++ encodeValPtr canonPtr ++ encodeValPtr nextPtr
        match allocRawBlock o idx2 8 (by decide) .rw dom nodeBytes m2 with
        | none => none
        | some (nodePtr, m3) => allocAddrinfoChain o m3 (idx2 + 1) nodePtr rem

/-- `getaddrinfo(node, service, hints, res)` constructing a `.customHeap "addrinfo"` linked list. -/
def getaddrinfo (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [nodeVal, serviceVal, hintsVal, .ptr bRes oRes sRes] =>
    let strOptOk (v : Val) : Bool :=
      match v with
      | .null => true
      | .ptr b off sub => (cstrBytes m b off sub false).isSome
      | _ => false
    let hintsOk : Bool :=
      match hintsVal with
      | .null => true
      | _ => readableAt m hintsVal sizeofAddrinfo
    if !(strOptOk nodeVal && strOptOk serviceVal && hintsOk &&
         writableAt m (.ptr bRes oRes sRes) 8) then .ub
    else if nodeVal == .null && serviceVal == .null then
      .ok (.int .i32 (BitVec.ofInt 32 eaiNoname)) m os
    else if o.fail then
      let err := if (BitVec.ofInt 32 o.num).toInt != 0 then o.num else eaiNoname
      .ok (.int .i32 (BitVec.ofInt 32 err)) m os
    else
      let k := min 64 (min (o.nums.length / 4) (o.bytesList.length / 2))
      if k == 0 then
        .ok (.int .i32 (BitVec.ofInt 32 eaiNoname)) m os
      else
        match allocAddrinfoChain o m 0 .null k with
        | none => .ok (.int .i32 (BitVec.ofInt 32 eaiMemory)) m os
        | some (headPtr, m1) =>
          match writePtrAt m1 bRes oRes sRes headPtr with
          | some m2 => .ok (.int .i32 0) m2 os
          | none => .ub
  | _ => .ub

private def freeOptInDomain (m : Mem) (v : Val) (dom : AllocDomain) : Option Mem :=
  match v with
  | .null => some m
  | .ptr b off _ => if off == 0 then m.freeInDomain b dom else none
  | _ => none

private def freeAddrinfoList : Nat → Val → Mem → Option Mem
  | _, .null, m => some m
  | 0, _, _ => none
  | fuel + 1, .ptr b off sub, m =>
    if off != 0 then none
    else
      let dom := AllocDomain.customHeap "addrinfo"
      match m.blocks b with
      | none => none
      | some blk =>
        if blk.domain != dom || blk.size != sizeofAddrinfo then none
        else
          match readPtrAt m b (ptrAddOff off 24) sub,
                readPtrAt m b (ptrAddOff off 32) sub,
                readPtrAt m b (ptrAddOff off 40) sub with
          | some addrPtr, some canonPtr, some nextPtr =>
            match (freeOptInDomain m addrPtr dom).bind fun m1 =>
                  (freeOptInDomain m1 canonPtr dom).bind fun m2 =>
                  m2.freeInDomain b dom with
            | some m3 => freeAddrinfoList fuel nextPtr m3
            | none => none
          | _, _, _ => none
  | _, _, _ => none

/-- `freeaddrinfo(res)` freeing every `addrinfo`, `ai_addr`, and `ai_canonname` in `.customHeap "addrinfo"`. -/
def freeaddrinfo (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [resVal] =>
    match freeAddrinfoList 256 resVal m with
    | some m' => .ok .void m' os
    | none => .ub
  | _ => .ub

/-- `getnameinfo(sa, salen, host, hostlen, serv, servlen, flags)` writing host and service strings. -/
def getnameinfo (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .u32 salen, hostVal, .int .u32 hostlen,
     servVal, .int .u32 servlen, .int .i32 _] =>
    let outBufOk (v : Val) (len : Nat) : Bool :=
      match v with
      | .null => true
      | _ => if len == 0 then liveOrNull m v else writableAt m v len
    if !(readableAt m (.ptr ba oa sa) salen.toNat &&
         outBufOk hostVal hostlen.toNat &&
         outBufOk servVal servlen.toNat) then .ub
    else if o.fail then
      let err := if (BitVec.ofInt 32 o.num).toInt != 0 then o.num else eaiNoname
      .ok (.int .i32 (BitVec.ofInt 32 err)) m os
    else
      let writeTrunc (mem : Mem) (v : Val) (len : Nat) (src : List UInt8) : Option Mem :=
        match v with
        | .ptr b off sub =>
          if len == 0 then some mem
          else mem.writeBytes b off sub ((src.take (len - 1) ++ [0]).map MemByte.byte)
        | _ => some mem
      match (writeTrunc m hostVal hostlen.toNat (o.bytesList[0]?.getD [])).bind fun m1 =>
            writeTrunc m1 servVal servlen.toNat (o.bytesList[1]?.getD []) with
      | some m' => .ok (.int .i32 0) m' os
      | none => .ub
  | _ => .ub

private def allocIfaddrsChain (o : Oracle) (m : Mem) (allocIdx : Nat) (nextPtr : Val) :
    Nat → Option (Val × Mem)
  | 0 => some (nextPtr, m)
  | rem + 1 =>
    let i := rem
    let flags := o.nums[i]?.getD 0
    let rawName := o.bytesList[3 * i]?.getD []
    let nameBs := if rawName.isEmpty then stringToBytes "lo" else rawName
    let addrBs := o.bytesList[3 * i + 1]?.getD []
    let maskBs := o.bytesList[3 * i + 2]?.getD []
    let dom := AllocDomain.customHeap "ifaddrs"
    match allocCstrBlock o allocIdx .rw dom nameBs m with
    | none => none
    | some (namePtr, m1) =>
      let idx1 := allocIdx + 1
      let stepAddr : Option (Val × Mem × Nat) :=
        if addrBs.isEmpty then some (.null, m1, idx1)
        else
          (allocRawBlock o idx1 8 (by decide) .rw dom (addrBs.map MemByte.byte) m1).map
            fun (p, m2) => (p, m2, idx1 + 1)
      match stepAddr with
      | none => none
      | some (addrPtr, m2, idx2) =>
        let stepMask : Option (Val × Mem × Nat) :=
          if maskBs.isEmpty then some (.null, m2, idx2)
          else
            (allocRawBlock o idx2 8 (by decide) .rw dom (maskBs.map MemByte.byte) m2).map
              fun (p, m3) => (p, m3, idx2 + 1)
        match stepMask with
        | none => none
        | some (maskPtr, m3, idx3) =>
          let nodeBytes : List MemByte :=
            encodeValPtr nextPtr ++
            encodeValPtr namePtr ++
            leU32 (BitVec.ofInt 32 flags).toNat ++
            List.replicate 4 (.byte 0) ++
            encodeValPtr addrPtr ++
            encodeValPtr maskPtr ++
            encodeValPtr .null ++
            encodeValPtr .null
          match allocRawBlock o idx3 8 (by decide) .rw dom nodeBytes m3 with
          | none => none
          | some (nodePtr, m4) => allocIfaddrsChain o m4 (idx3 + 1) nodePtr rem

/-- `getifaddrs(ifap)` constructing a linked list of 56-byte `struct ifaddrs` nodes in `.customHeap "ifaddrs"`. -/
def getifaddrs (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bRes oRes sRes] =>
    if !writableAt m (.ptr bRes oRes sRes) 8 then .ub
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoENOMEM)) os
    else
      let k := min 64 o.nums.length
      match allocIfaddrsChain o m 0 .null k with
      | none =>
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENOMEM) os
      | some (headPtr, m1) =>
        match writePtrAt m1 bRes oRes sRes headPtr with
        | some m2 => .ok (.int .i32 0) m2 os
        | none => .ub
  | _ => .ub

private def freeIfaddrsList : Nat → Val → Mem → Option Mem
  | _, .null, m => some m
  | 0, _, _ => none
  | fuel + 1, .ptr b off sub, m =>
    if off != 0 then none
    else
      let dom := AllocDomain.customHeap "ifaddrs"
      match m.blocks b with
      | none => none
      | some blk =>
        if blk.domain != dom || blk.size != sizeofIfaddrs then none
        else
          match readPtrAt m b off sub,
                readPtrAt m b (ptrAddOff off 8) sub,
                readPtrAt m b (ptrAddOff off 24) sub,
                readPtrAt m b (ptrAddOff off 32) sub,
                readPtrAt m b (ptrAddOff off 40) sub,
                readPtrAt m b (ptrAddOff off 48) sub with
          | some nextPtr, some namePtr, some addrPtr, some maskPtr, some ifuPtr, some dataPtr =>
            match (freeOptInDomain m namePtr dom).bind fun m1 =>
                  (freeOptInDomain m1 addrPtr dom).bind fun m2 =>
                  (freeOptInDomain m2 maskPtr dom).bind fun m3 =>
                  (freeOptInDomain m3 ifuPtr dom).bind fun m4 =>
                  (freeOptInDomain m4 dataPtr dom).bind fun m5 =>
                  m5.freeInDomain b dom with
            | some m6 => freeIfaddrsList fuel nextPtr m6
            | none => none
          | _, _, _, _, _, _ => none
  | _, _, _ => none

/-- `freeifaddrs(ifa)` freeing every `ifaddrs` node and child block in `.customHeap "ifaddrs"`. -/
def freeifaddrs (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [ifaVal] =>
    match freeIfaddrsList 256 ifaVal m with
    | some m' => .ok .void m' os
    | none => .ub
  | _ => .ub

/-- `if_nametoindex(ifname)` returning a positive interface index or `0` with `ENXIO`. -/
def ifNametoindex (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn] =>
    match cstrBytes m bn on sn false with
    | none => .ub
    | some _ =>
      let idx := (BitVec.ofNat 32 o.num.toNat).toNat
      if o.fail || o.num ≤ 0 || idx == 0 then
        .ok (.int .u32 0) (setErrno m os (oracleErrno o errnoENXIO)) os
      else
        .ok (.int .u32 (BitVec.ofNat 32 idx)) m os
  | _ => .ub

/-- `if_indextoname(ifindex, ifname)` writing up to `IF_NAMESIZE` bytes into `ifname`. -/
def ifIndextoname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 _, .ptr bd od sd] =>
    if !writableAt m (.ptr bd od sd) ifNamesize then .ub
    else if o.fail then
      .ok .null (setErrno m os (oracleErrno o errnoENXIO)) os
    else
      let nameBs := (if o.bytes.isEmpty then stringToBytes "lo" else o.bytes).take (ifNamesize - 1)
      match m.writeBytes bd od sd ((nameBs ++ [0]).map MemByte.byte) with
      | some m' => .ok (.ptr bd od sd) m' os
      | none => .ub
  | _ => .ub

/-- `gethostname(name, len)` writing hostname from `o.bytes` (fallback `"localhost"`). -/
def gethostname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [nameVal, .int .u64 len] =>
    if len.toNat == 0 then
      if liveOrNull m nameVal then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENAMETOOLONG) os
      else .ub
    else
      match nameVal with
      | .ptr bd od sd =>
        if !writableAt m nameVal len.toNat then .ub
        else if o.fail then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEINVAL)) os
        else
          let hostBs := if o.bytes.isEmpty then stringToBytes "localhost" else o.bytes
          if hostBs.length + 1 ≤ len.toNat then
            match m.writeBytes bd od sd ((hostBs ++ [0]).map MemByte.byte) with
            | some m' => .ok (.int .i32 0) m' os
            | none => .ub
          else
            match m.writeBytes bd od sd ((hostBs.take (len.toNat - 1) ++ [0]).map MemByte.byte) with
            | some m' =>
              .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m' os errnoENAMETOOLONG) os
            | none => .ub
      | _ => .ub
  | _ => .ub

private def padAddrBytes (addrLen : Nat) (bs : List UInt8) : List UInt8 :=
  (bs.take addrLen) ++ List.replicate (addrLen - min bs.length addrLen) 0

private def defaultLoopback (addrType : Int) (addrLen : Nat) : List UInt8 :=
  if addrType == afInet6 then
    padAddrBytes addrLen (List.replicate 15 0 ++ [1])
  else
    padAddrBytes addrLen [127, 0, 0, 1]

private def extractHostentSpec (o : Oracle) (fallbackName : List UInt8)
    (fallbackType : Int) (fallbackAddr? : Option (List UInt8)) :
    List UInt8 × Int × Nat × List (List UInt8) :=
  let hName :=
    match o.bytesList[0]? with
    | some bs => if bs.isEmpty then fallbackName else bs
    | none => fallbackName
  let hType := o.nums[0]?.getD fallbackType
  let rawLen := o.nums[1]?.getD (if hType == afInet6 then 16 else 4)
  let hLen := if rawLen > 0 && rawLen ≤ 64 then rawLen.toNat else (if hType == afInet6 then 16 else 4)
  let rawAddrs := (o.bytesList.drop 1).take 16
  let addrs :=
    if !rawAddrs.isEmpty then rawAddrs.map (padAddrBytes hLen)
    else
      match fallbackAddr? with
      | some ab => [padAddrBytes hLen ab]
      | none => [defaultLoopback hType hLen]
  (hName, hType, hLen, addrs)

private def allocAddrBlocks (o : Oracle) (idx : Nat) (m : Mem) :
    List (List UInt8) → Option (List Val × Mem × Nat)
  | [] => some ([], m, idx)
  | a :: rest =>
    match allocRawBlock o idx 4 (by decide) .rw .global (a.map MemByte.byte) m with
    | none => none
    | some (p, m1) =>
      (allocAddrBlocks o (idx + 1) m1 rest).map fun (ps, m2, idx2) => (p :: ps, m2, idx2)

private def allocStaticHostent (o : Oracle) (m : Mem) (hName : List UInt8)
    (hType : Int) (hLen : Nat) (addrs : List (List UInt8)) : Option (Val × Mem) :=
  match allocCstrBlock o 0 .rw .global hName m with
  | none => none
  | some (namePtr, m1) =>
    match allocRawBlock o 1 8 (by decide) .rw .global Mem.encodeNull m1 with
    | none => none
    | some (aliasesPtr, m2) =>
      match allocAddrBlocks o 2 m2 addrs with
      | none => none
      | some (addrPtrs, m3, idx3) =>
        let listBytes := addrPtrs.flatMap encodeValPtr ++ Mem.encodeNull
        match allocRawBlock o idx3 8 (by decide) .rw .global listBytes m3 with
        | none => none
        | some (addrListPtr, m4) =>
          let heBytes : List MemByte :=
            encodeValPtr namePtr ++
            encodeValPtr aliasesPtr ++
            leI32 hType ++
            leI32 (hLen : Int) ++
            encodeValPtr addrListPtr
          allocRawBlock o (idx3 + 1) 8 (by decide) .rw .global heBytes m4

/-- `gethostbyname(name)` returning a `struct hostent *` (32 bytes) or `NULL` on failure. -/
def gethostbyname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn] =>
    match cstrBytes m bn on sn false with
    | none => .ub
    | some nameBs =>
      if o.fail then .ok .null m os
      else
        let (hName, hType, hLen, addrs) := extractHostentSpec o nameBs afInet none
        match allocStaticHostent o m hName hType hLen addrs with
        | some (hePtr, m') => .ok hePtr m' os
        | none => .ok .null m os
  | _ => .ub

/-- `gethostbyaddr(addr, len, type)` returning a `struct hostent *` (32 bytes) or `NULL` on failure. -/
def gethostbyaddr (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .u32 len, .int .i32 af] =>
    match (m.readBytes ba oa sa len.toNat).bind allConcreteBytes with
    | none => .ub
    | some addrBs =>
      if o.fail then .ok .null m os
      else
        let (hName, hType, hLen, addrs) :=
          extractHostentSpec o (stringToBytes "localhost") af.toInt (some addrBs)
        match allocStaticHostent o m hName hType hLen addrs with
        | some (hePtr, m') => .ok hePtr m' os
        | none => .ok .null m os
  | _ => .ub

private def writeAddrBufEntries (bb : BlockId) (ob : Int64) (sb : SubObj)
    (addrListOff addrsOff addrLen : Nat) (m : Mem) (idx : Nat) : List (List UInt8) → Option Mem
  | [] => m.writeBytes bb (ptrAddOff ob (addrListOff + idx * 8)) sb Mem.encodeNull
  | a :: rest =>
    let aOff := ptrAddOff ob (addrsOff + idx * addrLen)
    let aPtr := Val.ptr bb aOff sb
    match m.writeBytes bb aOff sb (a.map MemByte.byte) with
    | none => none
    | some m1 =>
      match writePtrAt m1 bb (ptrAddOff ob (addrListOff + idx * 8)) sb aPtr with
      | none => none
      | some m2 => writeAddrBufEntries bb ob sb addrListOff addrsOff addrLen m2 (idx + 1) rest

private def hostentRCore (o : Oracle) (fallbackName : List UInt8) (fallbackType : Int)
    (fallbackAddr? : Option (List UInt8)) (retVal bufVal : Val) (buflen : Nat)
    (resVal herrVal : Val) (m : Mem) (os : OSState) : ExtOutcome :=
  let bufOk := if buflen == 0 then liveOrNull m bufVal else writableAt m bufVal buflen
  let herrOk := match herrVal with | .null => true | _ => writableAt m herrVal 4
  let setHErr (mem : Mem) (code : Int) : Option Mem :=
    match herrVal with
    | .null => some mem
    | .ptr bh oh sh => mem.writeBytes bh oh sh (leI32 code)
    | _ => none
  match retVal, resVal with
  | .ptr br or_ sr, .ptr bres ores sres =>
    if !(writableAt m retVal sizeofHostent && bufOk &&
         writableAt m resVal 8 && herrOk) then .ub
    else if o.fail then
      match (writePtrAt m bres ores sres .null).bind fun m1 =>
            setHErr m1 (o.nums[0]?.getD 1) with
      | some m' =>
        let err := if (BitVec.ofInt 32 o.num).toInt > 0 then o.num else errnoENOENT
        .ok (.int .i32 (BitVec.ofInt 32 err)) m' os
      | none => .ub
    else
      let (hName, hType, hLen, addrs) := extractHostentSpec o fallbackName fallbackType fallbackAddr?
      match bufVal with
      | .ptr bb ob sb =>
        match m.blocks bb with
        | none => .ub
        | some blk =>
          let addr0 := blk.baseAddr + ob.toInt.toNat
          let pad := (8 - (addr0 % 8)) % 8
          let aliasesOff := pad
          let addrListOff := aliasesOff + 8
          let addrsOff := addrListOff + (addrs.length + 1) * 8
          let nameOff := addrsOff + addrs.length * hLen
          let needed := nameOff + hName.length + 1
          if needed > buflen then
            match (writePtrAt m bres ores sres .null).bind fun m1 => setHErr m1 (-1) with
            | some m' => .ok (.int .i32 (BitVec.ofInt 32 errnoERANGE)) m' os
            | none => .ub
          else
            let aliasesPtr := Val.ptr bb (ptrAddOff ob aliasesOff) sb
            let addrListPtr := Val.ptr bb (ptrAddOff ob addrListOff) sb
            let namePtr := Val.ptr bb (ptrAddOff ob nameOff) sb
            let heBytes : List MemByte :=
              encodeValPtr namePtr ++
              encodeValPtr aliasesPtr ++
              leI32 hType ++
              leI32 (hLen : Int) ++
              encodeValPtr addrListPtr
            match (m.writeBytes bb (ptrAddOff ob aliasesOff) sb Mem.encodeNull).bind fun m1 =>
                  (writeAddrBufEntries bb ob sb addrListOff addrsOff hLen m1 0 addrs).bind fun m2 =>
                  (m2.writeBytes bb (ptrAddOff ob nameOff) sb ((hName ++ [0]).map MemByte.byte)).bind fun m3 =>
                  (m3.writeBytes br or_ sr heBytes).bind fun m4 =>
                  (writePtrAt m4 bres ores sres retVal).bind fun m5 =>
                  setHErr m5 0 with
            | some m' => .ok (.int .i32 0) m' os
            | none => .ub
      | _ =>
        match (writePtrAt m bres ores sres .null).bind fun m1 => setHErr m1 (-1) with
        | some m' => .ok (.int .i32 (BitVec.ofInt 32 errnoERANGE)) m' os
        | none => .ub
  | _, _ => .ub

/-- `gethostbyname_r(name, ret, buf, buflen, result, h_errnop)` carving `hostent` data inside `buf`. -/
def gethostbynameR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn, retVal, bufVal, .int .u64 buflen, resVal, herrVal] =>
    match cstrBytes m bn on sn false with
    | none => .ub
    | some nameBs =>
      hostentRCore o nameBs afInet none retVal bufVal buflen.toNat resVal herrVal m os
  | _ => .ub

/-- `gethostbyaddr_r(addr, len, type, ret, buf, buflen, result, h_errnop)` carving `hostent` data inside `buf`. -/
def gethostbyaddrR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .u32 len, .int .i32 af, retVal, bufVal, .int .u64 buflen, resVal, herrVal] =>
    match (m.readBytes ba oa sa len.toNat).bind allConcreteBytes with
    | none => .ub
    | some addrBs =>
      hostentRCore o (stringToBytes "localhost") af.toInt (some addrBs)
        retVal bufVal buflen.toNat resVal herrVal m os
  | _ => .ub

private def extractServentSpec (o : Oracle) (fallbackName fallbackProto : List UInt8)
    (fallbackPort : Int) : List UInt8 × List UInt8 × Int :=
  let sName :=
    match o.bytesList[0]? with
    | some bs => if bs.isEmpty then fallbackName else bs
    | none => fallbackName
  let sProto :=
    match o.bytesList[1]? with
    | some bs => if bs.isEmpty then fallbackProto else bs
    | none => fallbackProto
  let sPort := o.nums[0]?.getD fallbackPort
  (sName, sProto, sPort)

private def allocStaticServent (o : Oracle) (m : Mem) (sName sProto : List UInt8)
    (sPort : Int) : Option (Val × Mem) :=
  match allocCstrBlock o 0 .rw .global sName m with
  | none => none
  | some (namePtr, m1) =>
    match allocCstrBlock o 1 .rw .global sProto m1 with
    | none => none
    | some (protoPtr, m2) =>
      match allocRawBlock o 2 8 (by decide) .rw .global Mem.encodeNull m2 with
      | none => none
      | some (aliasesPtr, m3) =>
        let seBytes : List MemByte :=
          encodeValPtr namePtr ++
          encodeValPtr aliasesPtr ++
          leI32 sPort ++
          List.replicate 4 (.byte 0) ++
          encodeValPtr protoPtr
        allocRawBlock o 3 8 (by decide) .rw .global seBytes m3

private def optProtoBytes (m : Mem) : Val → Option (List UInt8)
  | .null => some (stringToBytes "tcp")
  | .ptr bp op sp => cstrBytes m bp op sp false
  | _ => none

/-- `getservbyname(name, proto)` returning a `struct servent *` (32 bytes) or `NULL` on failure. -/
def getservbyname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn, protoVal] =>
    match cstrBytes m bn on sn false, optProtoBytes m protoVal with
    | some nameBs, some protoBs =>
      if o.fail then .ok .null m os
      else
        let (sName, sProto, sPort) := extractServentSpec o nameBs protoBs o.num
        match allocStaticServent o m sName sProto sPort with
        | some (sePtr, m') => .ok sePtr m' os
        | none => .ok .null m os
    | _, _ => .ub
  | _ => .ub

/-- `getservbyport(port, proto)` returning a `struct servent *` (32 bytes) or `NULL` on failure. -/
def getservbyport (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 port, protoVal] =>
    match optProtoBytes m protoVal with
    | some protoBs =>
      if o.fail then .ok .null m os
      else
        let (sName, sProto, sPort) :=
          extractServentSpec o (stringToBytes "http") protoBs port.toInt
        match allocStaticServent o m sName sProto sPort with
        | some (sePtr, m') => .ok sePtr m' os
        | none => .ok .null m os
    | none => .ub
  | _ => .ub

private def serventRCore (o : Oracle) (fallbackName fallbackProto : List UInt8)
    (fallbackPort : Int) (retVal bufVal : Val) (buflen : Nat) (resVal : Val)
    (m : Mem) (os : OSState) : ExtOutcome :=
  let bufOk := if buflen == 0 then liveOrNull m bufVal else writableAt m bufVal buflen
  match retVal, resVal with
  | .ptr br or_ sr, .ptr bres ores sres =>
    if !(writableAt m retVal sizeofServent && bufOk && writableAt m resVal 8) then .ub
    else if o.fail then
      match writePtrAt m bres ores sres .null with
      | some m' =>
        let err := if (BitVec.ofInt 32 o.num).toInt > 0 then o.num else errnoENOENT
        .ok (.int .i32 (BitVec.ofInt 32 err)) m' os
      | none => .ub
    else
      let (sName, sProto, sPort) := extractServentSpec o fallbackName fallbackProto fallbackPort
      match bufVal with
      | .ptr bb ob sb =>
        match m.blocks bb with
        | none => .ub
        | some blk =>
          let addr0 := blk.baseAddr + ob.toInt.toNat
          let pad := (8 - (addr0 % 8)) % 8
          let aliasesOff := pad
          let nameOff := aliasesOff + 8
          let protoOff := nameOff + sName.length + 1
          let needed := protoOff + sProto.length + 1
          if needed > buflen then
            match writePtrAt m bres ores sres .null with
            | some m' => .ok (.int .i32 (BitVec.ofInt 32 errnoERANGE)) m' os
            | none => .ub
          else
            let aliasesPtr := Val.ptr bb (ptrAddOff ob aliasesOff) sb
            let namePtr := Val.ptr bb (ptrAddOff ob nameOff) sb
            let protoPtr := Val.ptr bb (ptrAddOff ob protoOff) sb
            let seBytes : List MemByte :=
              encodeValPtr namePtr ++
              encodeValPtr aliasesPtr ++
              leI32 sPort ++
              List.replicate 4 (.byte 0) ++
              encodeValPtr protoPtr
            match (m.writeBytes bb (ptrAddOff ob aliasesOff) sb Mem.encodeNull).bind fun m1 =>
                  (m1.writeBytes bb (ptrAddOff ob nameOff) sb ((sName ++ [0]).map MemByte.byte)).bind fun m2 =>
                  (m2.writeBytes bb (ptrAddOff ob protoOff) sb ((sProto ++ [0]).map MemByte.byte)).bind fun m3 =>
                  (m3.writeBytes br or_ sr seBytes).bind fun m4 =>
                  writePtrAt m4 bres ores sres retVal with
            | some m' => .ok (.int .i32 0) m' os
            | none => .ub
      | _ =>
        match writePtrAt m bres ores sres .null with
        | some m' => .ok (.int .i32 (BitVec.ofInt 32 errnoERANGE)) m' os
        | none => .ub
  | _, _ => .ub

/-- `getservbyname_r(name, proto, result_buf, buf, buflen, result)` carving `servent` data inside `buf`. -/
def getservbynameR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn, protoVal, retVal, bufVal, .int .u64 buflen, resVal] =>
    match cstrBytes m bn on sn false, optProtoBytes m protoVal with
    | some nameBs, some protoBs =>
      serventRCore o nameBs protoBs o.num retVal bufVal buflen.toNat resVal m os
    | _, _ => .ub
  | _ => .ub

/-- `getservbyport_r(port, proto, result_buf, buf, buflen, result)` carving `servent` data inside `buf`. -/
def getservbyportR (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 port, protoVal, retVal, bufVal, .int .u64 buflen, resVal] =>
    match optProtoBytes m protoVal with
    | some protoBs =>
      serventRCore o (stringToBytes "http") protoBs port.toInt retVal bufVal buflen.toNat resVal m os
    | none => .ub
  | _ => .ub

/-- `__res_ninit(statp)` validating and zero-initializing a 568-byte `struct __res_state`. -/
def resNinit (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    if !writableAt m (.ptr bs os_ ss) sizeofResState then .ub
    else if o.fail then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoEIO)) os
    else
      match m.writeBytes bs os_ ss (List.replicate sizeofResState (.byte 0)) with
      | some m' => .ok (.int .i32 0) m' os
      | none => .ub
  | _ => .ub

/-- `__res_nclose(statp)` validating a 568-byte `struct __res_state`. -/
def resNclose (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    if writableAt m (.ptr bs os_ ss) sizeofResState then .ok .void m os else .ub
  | _ => .ub

/-- `res_nsearch(statp, dname, class, type, answer, anslen)` copying DNS wire packet from `o.bytes`. -/
def resNsearch (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss, .ptr bd od sd, .int .i32 _, .int .i32 _, ansVal, .int .i32 anslen] =>
    if !(writableAt m (.ptr bs os_ ss) sizeofResState &&
         (cstrBytes m bd od sd false).isSome &&
         anslen.toInt ≥ 0) then .ub
    else
      let maxLen := anslen.toInt.toNat
      let ansOk := if maxLen == 0 then liveOrNull m ansVal else writableAt m ansVal maxLen
      if !ansOk then .ub
      else if o.fail then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os (oracleErrno o errnoENOENT)) os
      else
        let chunk := o.bytes.take maxLen
        let m1? : Option Mem :=
          if chunk.isEmpty then some m
          else
            match ansVal with
            | .ptr ba oa sa => m.writeBytes ba oa sa (chunk.map MemByte.byte)
            | _ => none
        match m1? with
        | some m' =>
          let rawRet := if o.num > (o.bytes.length : Int) then o.num.toNat else o.bytes.length
          let retLen := min rawRet (2 ^ 31 - 1)
          .ok (.int .i32 (BitVec.ofNat 32 retLen)) m' os
        | none => .ub
  | _ => .ub

/-- `res_nquery(statp, dname, class, type, answer, anslen)` (same wire-packet contract as `res_nsearch`). -/
def resNquery (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  resNsearch o args m os

/-! ### Pure RFC 1035 DNS Wire-Format Helpers (`ns_initparse`, `ns_parserr`, `ns_name_uncompress`) -/

private def dnsReadBeU16 (arr : Array UInt8) (pos : Nat) : Option Nat :=
  match arr[pos]?, arr[pos + 1]? with
  | some b0, some b1 => some ((b0.toNat <<< 8) ||| b1.toNat)
  | _, _ => none

private def dnsReadBeU32 (arr : Array UInt8) (pos : Nat) : Option Nat :=
  match arr[pos]?, arr[pos + 1]?, arr[pos + 2]?, arr[pos + 3]? with
  | some b0, some b1, some b2, some b3 =>
    some ((b0.toNat <<< 24) ||| (b1.toNat <<< 16) ||| (b2.toNat <<< 8) ||| b3.toNat)
  | _, _, _, _ => none

private def dnsSkipName (arr : Array UInt8) (pos : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, p =>
      match arr[p]? with
      | none => none
      | some len =>
        let l := len.toNat
        if l == 0 then some (p + 1)
        else if (l &&& 0xC0) == 0xC0 then
          if p + 1 < arr.size then some (p + 2) else none
        else if (l &&& 0xC0) != 0 then none
        else
          let next := p + 1 + l
          if next ≤ arr.size then go fuel next else none
  go (arr.size + 1) pos

private def dnsSkipQuestions (arr : Array UInt8) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | n + 1, pos =>
    match dnsSkipName arr pos with
    | some p1 => if p1 + 4 ≤ arr.size then dnsSkipQuestions arr n (p1 + 4) else none
    | none => none

private def dnsSkipRRs (arr : Array UInt8) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | n + 1, pos =>
    match dnsSkipName arr pos with
    | some p1 =>
      if p1 + 10 ≤ arr.size then
        match dnsReadBeU16 arr (p1 + 8) with
        | some rdlen =>
          if p1 + 10 + rdlen ≤ arr.size then dnsSkipRRs arr n (p1 + 10 + rdlen) else none
        | none => none
      else none
    | none => none

private def dnsUncompressName (arr : Array UInt8) (startPos : Nat) : Option (List UInt8 × Nat) :=
  if startPos ≥ arr.size then none
  else
    let rec go : Nat → Nat → Bool → Nat → List (List UInt8) → Nat → Option (List UInt8 × Nat)
      | 0, _, _, _, _, _ => none
      | fuel + 1, p, jumped, consumed, labels, totalLen =>
        match arr[p]? with
        | none => none
        | some len =>
          let l := len.toNat
          if l == 0 then
            let finalConsumed := if jumped then consumed else p + 1 - startPos
            some (joinByteLists 46 labels.reverse, finalConsumed)
          else if (l &&& 0xC0) == 0xC0 then
            match arr[p + 1]? with
            | some b2 =>
              let target := ((l &&& 0x3F) <<< 8) ||| b2.toNat
              if target < arr.size then
                let newConsumed := if jumped then consumed else p + 2 - startPos
                go fuel target true newConsumed labels totalLen
              else none
            | none => none
          else if (l &&& 0xC0) != 0 then none
          else if p + 1 + l ≤ arr.size && totalLen + l + 1 ≤ 255 then
            let lbl := (List.range l).map fun i => arr.getD (p + 1 + i) 0
            go fuel (p + 1 + l) jumped consumed (lbl :: labels) (totalLen + l + 1)
          else none
    go 256 startPos false 0 [] 0

/-- Pure RFC 1035 `ns_initparse(msg, msglen, handle)` parsing DNS header and section offsets into `ns_msg` (80B). -/
def nsInitparse (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm, .int .i32 msglen, .ptr bh oh sh] =>
    if !writableAt m (.ptr bh oh sh) sizeofNsMsg then .ub
    else if msglen.toInt < 0 then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
    else
      let msgLen := msglen.toInt.toNat
      match (m.readBytes bm om sm msgLen).bind allConcreteBytes with
      | none => .ub
      | some msgBs =>
        if msgLen < 12 then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
        else
          let arr := msgBs.toArray
          match dnsReadBeU16 arr 0, dnsReadBeU16 arr 2, dnsReadBeU16 arr 4,
                dnsReadBeU16 arr 6, dnsReadBeU16 arr 8, dnsReadBeU16 arr 10 with
          | some id_, some fl_, some qd, some an, some ns, some ar =>
            let p0 := 12
            match dnsSkipQuestions arr qd p0 with
            | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
            | some p1 =>
              match dnsSkipRRs arr an p1 with
              | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
              | some p2 =>
                match dnsSkipRRs arr ns p2 with
                | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
                | some p3 =>
                  match dnsSkipRRs arr ar p3 with
                  | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
                  | some _ =>
                    let secPtr (cnt pos : Nat) : Val :=
                      if cnt > 0 then .ptr bm (ptrAddOff om pos) sm else .null
                    let handleBytes : List MemByte :=
                      encodeValPtr (.ptr bm om sm) ++
                      encodeValPtr (.ptr bm (ptrAddOff om msgLen) sm) ++
                      leU16 id_ ++ leU16 fl_ ++
                      leU16 qd ++ leU16 an ++ leU16 ns ++ leU16 ar ++
                      List.replicate 4 (.byte 0) ++
                      encodeValPtr (secPtr qd p0) ++
                      encodeValPtr (secPtr an p1) ++
                      encodeValPtr (secPtr ns p2) ++
                      encodeValPtr (secPtr ar p3) ++
                      leI32 0 ++ leI32 (-1) ++ encodeValPtr .null
                    match m.writeBytes bh oh sh handleBytes with
                    | some m' => .ok (.int .i32 0) m' os
                    | none => .ub
          | _, _, _, _, _, _ =>
            .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
  | _ => .ub

/-- Pure RFC 1035 `ns_parserr(handle, section, rrnum, rr)` parsing a resource record into `ns_rr` (1048B). -/
def nsParserr (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bh oh sh, .int .i32 sect, .int .i32 rrnum, .ptr br or_ sr] =>
    if !(writableAt m (.ptr bh oh sh) sizeofNsMsg &&
         writableAt m (.ptr br or_ sr) sizeofNsRr) then .ub
    else if sect.toInt < 0 || sect.toInt ≥ 4 then
      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENODEV) os
    else
      let secIdx := sect.toInt.toNat
      match readPtrAt m bh oh sh,
            readPtrAt m bh (ptrAddOff oh 8) sh,
            readLeU16 m bh (ptrAddOff oh (20 + 2 * secIdx)) sh,
            readPtrAt m bh (ptrAddOff oh (32 + 8 * secIdx)) sh with
      | some (.ptr bm om sm), some (.ptr be oe _), some cnt, some secVal =>
        if rrnum.toInt < 0 || rrnum.toInt ≥ (cnt : Int) then
          .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENODEV) os
        else
          match secVal with
          | .ptr bs os_ _ =>
            if !(bm == be && bm == bs && om.toInt ≤ os_.toInt && os_.toInt ≤ oe.toInt) then .ub
            else
              let msgLen := (oe.toInt - om.toInt).toNat
              let secPos := (os_.toInt - om.toInt).toNat
              match (m.readBytes bm om sm msgLen).bind allConcreteBytes with
              | none => .ub
              | some msgBs =>
                let arr := msgBs.toArray
                let rrPos? :=
                  if secIdx == 0 then dnsSkipQuestions arr rrnum.toInt.toNat secPos
                  else dnsSkipRRs arr rrnum.toInt.toNat secPos
                match rrPos? with
                | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
                | some rrPos =>
                  match dnsUncompressName arr rrPos with
                  | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
                  | some (nameBs, consumed) =>
                    let p1 := rrPos + consumed
                    let fields? : Option (Nat × Nat × Nat × Nat × Val × Nat) :=
                      if secIdx == 0 then
                        match dnsReadBeU16 arr p1, dnsReadBeU16 arr (p1 + 2) with
                        | some rt, some rc => some (rt, rc, 0, 0, .null, p1 + 4)
                        | _, _ => none
                      else if p1 + 10 ≤ arr.size then
                        match dnsReadBeU16 arr p1, dnsReadBeU16 arr (p1 + 2),
                              dnsReadBeU32 arr (p1 + 4), dnsReadBeU16 arr (p1 + 8) with
                        | some rt, some rc, some ttl, some rdlen =>
                          if p1 + 10 + rdlen ≤ arr.size then
                            some (rt, rc, ttl, rdlen, .ptr bm (ptrAddOff om (p1 + 10)) sm,
                                  p1 + 10 + rdlen)
                          else none
                        | _, _, _, _ => none
                      else none
                    match fields? with
                    | none =>
                      .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
                    | some (rt, rc, ttl, rdlen, rdataPtr, nextPos) =>
                      let nameTrim := nameBs.take 1024
                      let nameField :=
                        (nameTrim ++ List.replicate (1025 - nameTrim.length) 0).map MemByte.byte
                      let rrBytes : List MemByte :=
                        nameField ++
                        List.replicate 1 (.byte 0) ++
                        leU16 rt ++
                        leU16 rc ++
                        List.replicate 2 (.byte 0) ++
                        leU32 ttl ++
                        leU16 rdlen ++
                        List.replicate 2 (.byte 0) ++
                        encodeValPtr rdataPtr
                      let updHandle :=
                        leI32 sect.toInt ++ leI32 rrnum.toInt ++
                        encodeValPtr (.ptr bm (ptrAddOff om nextPos) sm)
                      match (m.writeBytes br or_ sr rrBytes).bind fun m1 =>
                            m1.writeBytes bh (ptrAddOff oh 64) sh updHandle with
                      | some m2 => .ok (.int .i32 0) m2 os
                      | none => .ub
          | _ => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoENODEV) os
      | _, _, _, _ => .ub
  | _ => .ub

/-- Pure RFC 1035 `ns_name_uncompress(msg, eom, src, dst, dstsiz)` decompressing a DNS wire name. -/
def nsNameUncompress (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bm om sm, .ptr be oe _, .ptr bs os_ _, dstVal, .int .u64 dstsiz] =>
    if !(bm == be && bm == bs && om.toInt ≤ os_.toInt && os_.toInt ≤ oe.toInt) then .ub
    else if dstsiz.toNat == 0 then
      if liveOrNull m dstVal then
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
      else .ub
    else
      match dstVal with
      | .ptr bd od sd =>
        if !writableAt m dstVal dstsiz.toNat then .ub
        else
          let msgLen := (oe.toInt - om.toInt).toNat
          let srcOff := (os_.toInt - om.toInt).toNat
          match (m.readBytes bm om sm msgLen).bind allConcreteBytes with
          | none => .ub
          | some msgBs =>
            match dnsUncompressName msgBs.toArray srcOff with
            | none => .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
            | some (nameBs, consumed) =>
              if nameBs.length + 1 > dstsiz.toNat then
                .ok (.int .i32 (BitVec.ofInt 32 (-1))) (setErrno m os errnoEMSGSIZE) os
              else
                match m.writeBytes bd od sd ((nameBs ++ [0]).map MemByte.byte) with
                | some m' => .ok (.int .i32 (BitVec.ofNat 32 consumed)) m' os
                | none => .ub
      | _ => .ub
  | _ => .ub

end Libc
