import Libc.PosixFd

/-!
# POSIX Networking, Sockets, Multiplexing & DNS Syscall Model (`Libc.PosixNet`)

Thin executable model of Linux x86-64 LP64 networking kernel syscalls (`socket`, `socketpair`,
`bind`, `connect`, `listen`, `shutdown`, `accept`/`accept4`, `sendto`, `recvfrom`, `sendmsg`,
`sendmmsg`, `recvmsg`, `recvmmsg`, `getsockopt`, `setsockopt`, `getsockname`, `getpeername`,
`poll`/`ppoll`, `select`/`pselect`, `epoll_create1`/`epoll_ctl`/`epoll_wait`/`epoll_pwait`,
`getaddrinfo`/`freeaddrinfo`, `getnameinfo`, `getifaddrs`/`freeifaddrs`, `if_*`, `gethostname`,
`__res_ninit`/`__res_nclose`/`res_nsearch`/`res_nquery`).
Byte-order swaps, `inet_*`, `ns_*`, `send`, `recv`, `epoll_create`, `gethostby*`, and `getservby*`
run via compiled `Musl`.
-/

namespace Libc

open Core Semantics

private def afInet : Int := 2
private def afInet6 : Int := 10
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
private def sizeofResState : Nat := 568

private def ptrAddOff (off : Int64) (delta : Nat) : Int64 := offAdd off delta

private def pickFreshFd (cand? : Option Int) (used : List Int32) : Int32 :=
  let rec scan (next : Nat) : Nat → Int32
    | 0 => Int32.ofInt next
    | fuel + 1 => let fd := Int32.ofInt next; if used.contains fd then scan (next + 1) fuel else fd
  match cand? with
  | some n => let fd := Int32.ofInt n; if 0 ≤ fd.toInt && !used.contains fd then fd else scan 3 (used.length + 4)
  | none => scan 3 (used.length + 4)

private def allocSockFd (o : Oracle) (m : Mem) (os : OSState) : ExtOutcome :=
  if o.fail then errI32 (oracleErrno o errnoEMFILE) m os
  else
    let fd := openResult o os
    if fd == -1 then errI32 (oracleErrno o errnoEMFILE) m os
    else okI32 fd.toInt m { os with openFds := fd :: os.openFds }

/-- Unwrap a direct pointer (`Val.ptr`/`Val.null`) or glibc's 8-byte transparent union
`__SOCKADDR_ARG` / `__CONST_SOCKADDR_ARG` (`Val.agg`). -/
def unwrapSockaddrArg : Val → Option Val
  | v@(.ptr _ _ _) => some v
  | .null => some .null
  | .agg bs => Mem.decodePtr bs
  | _ => none

private def readOutPeerCap (m : Mem) (addrVal addrlenVal : Val) :
    Option (Option (BlockId × Int64 × SubObj × BlockId × Int64 × SubObj × Nat)) :=
  match unwrapSockaddrArg addrVal, addrlenVal with
  | some .null, .null => some none
  | some .null, .ptr bl ol sl => if writableAt m (.ptr bl ol sl) 4 then some none else none
  | some (.ptr ba oa sa), .ptr bl ol sl =>
    (readLeU32 m bl ol sl).bind fun cap =>
      if writableAt m (.ptr bl ol sl) 4 && writableAt m (.ptr ba oa sa) cap then
        some (some (ba, oa, sa, bl, ol, sl, cap))
      else none
  | _, _ => none

private def optReadable (m : Mem) (v : Val) (n : Nat) : Bool :=
  match v with | .null => true | _ => readableAt m v n

/-! ### 1. Core Socket Syscalls -/

def socket (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .i32 _, .int .i32 _, .int .i32 _] => allocSockFd o m os | _ => .ub

def socketpair (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 _, .int .i32 _, .ptr bf of_ sf] =>
    if !writableAt m (.ptr bf of_ sf) 8 then .ub
    else if o.fail then errI32 (oracleErrno o errnoEMFILE) m os
    else
      let fd0 := pickFreshFd o.nums[0]? os.openFds
      let fd1 := pickFreshFd o.nums[1]? (fd0 :: os.openFds)
      match m.writeBytes bf of_ sf (leI32 fd0.toInt ++ leI32 fd1.toInt) with
      | some m' => okI32 0 m' { os with openFds := fd1 :: fd0 :: os.openFds } | none => .ub
  | _ => .ub

private def sockAddrOp (defErr : Int) (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrArg, .int .u32 addrlen] =>
    match unwrapSockaddrArg addrArg with
    | some p@(.ptr _ _ _) =>
      if !(isOpenFd os fd && readableAt m p addrlen.toNat) then .ub
      else if o.fail then errI32 (oracleErrno o defErr) m os else okI32 0 m os
    | _ => .ub
  | _ => .ub

def sockBind (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := sockAddrOp errnoEINVAL o args m os
def connect (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := sockAddrOp errnoECONNREFUSED o args m os

private def sockFdOp (defErr : Int) (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _] =>
    if !isOpenFd os fd then .ub else if o.fail then errI32 (oracleErrno o defErr) m os else okI32 0 m os
  | _ => .ub

def listen (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := sockFdOp errnoEINVAL o args m os
def shutdown (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := sockFdOp errnoENOTCONN o args m os

private def acceptCore (o : Oracle) (fd : BitVec 32) (addrVal addrlenVal : Val) (m : Mem) (os : OSState) : ExtOutcome :=
  if !isOpenFd os fd then .ub
  else match readOutPeerCap m addrVal addrlenVal with
    | none => .ub
    | some outPeer? =>
      if o.fail then errI32 (oracleErrno o errnoEAGAIN) m os
      else
        let newFd := openResult o os
        if newFd == -1 then errI32 (oracleErrno o errnoEMFILE) m os
        else
          let os' := { os with openFds := newFd :: os.openFds }
          match outPeer? with
          | none => okI32 newFd.toInt m os'
          | some (ba, oa, sa, bl, ol, sl, cap) =>
            let raw := if o.bytes.isEmpty then List.replicate (min cap 16) 0 else o.bytes
            match (m.writeBytes ba oa sa ((raw.take cap).map MemByte.byte)).bind
                (·.writeBytes bl ol sl (leU32 (min raw.length (2 ^ 31 - 1)))) with
            | some m2 => okI32 newFd.toInt m2 os' | none => .ub

def accept (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .i32 fd, av, lv] => acceptCore o fd av lv m os | _ => .ub

def accept4 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .i32 fd, av, lv, .int .i32 _] => acceptCore o fd av lv m os | _ => .ub

def sendto (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 _, destVal, .int .u32 alen] =>
    let bufOk := if len.toNat == 0 then liveOrNull m bufVal
      else match bufVal with | .ptr bb ob sb => ((m.readBytes bb ob sb len.toNat).bind (memBytesConcrete m)).isSome | _ => false
    let destOk := match unwrapSockaddrArg destVal with
      | some .null => alen.toNat == 0 | some p@(.ptr _ _ _) => readableAt m p alen.toNat | _ => false
    if !(isOpenFd os fd && bufOk && destOk) then .ub
    else if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os
    else
      let maxRet := min len.toNat (2 ^ 63 - 1)
      okI64 (min maxRet (if o.num > 0 then o.num.toNat else maxRet)) m os
  | _ => .ub

def recvfrom (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, bufVal, .int .u64 len, .int .i32 _, srcVal, addrlenVal] =>
    let bufOk := if len.toNat == 0 then liveOrNull m bufVal else writableAt m bufVal len.toNat
    if !(isOpenFd os fd && bufOk) then .ub
    else match readOutPeerCap m srcVal addrlenVal with
      | none => .ub
      | some outPeer? =>
        if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os
        else
          let payload := o.bytes.take (min len.toNat (2 ^ 63 - 1))
          let m1? := if payload.isEmpty then some m else match bufVal with
            | .ptr bb ob sb => m.writeBytes bb ob sb (payload.map MemByte.byte) | _ => none
          match m1? with
          | none => .ub
          | some m1 => match outPeer? with
            | none => okI64 payload.length m1 os
            | some (ba, oa, sa, bl, ol, sl, cap) =>
              let peerBs := o.bytesList[0]?.getD []
              match (m1.writeBytes ba oa sa ((peerBs.take cap).map MemByte.byte)).bind
                  (·.writeBytes bl ol sl (leU32 peerBs.length)) with
              | some m3 => okI64 payload.length m3 os | none => .ub
  | _ => .ub

private def readIovecs (isRecv : Bool) (m : Mem) (bi : BlockId) (oi : Int64) (si : SubObj) :
    Nat → Nat → Option (List (Val × Nat))
  | 0, _ => some []
  | n + 1, idx =>
    match readPtrAt m bi (ptrAddOff oi (idx * sizeofIovec)) si,
          readLeU64 m bi (ptrAddOff oi (idx * sizeofIovec + 8)) si with
    | some base, some len =>
      let ok := if len == 0 then liveOrNull m base
        else if isRecv then writableAt m base len
        else match base with | .ptr bv ov sv => ((m.readBytes bv ov sv len).bind (memBytesConcrete m)).isSome | _ => false
      if ok then (readIovecs isRecv m bi oi si n (idx + 1)).map ((base, len) :: ·) else none
    | _, _ => none

private def parseMsghdr (isRecv : Bool) (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj) :
    Option (Val × Nat × List (Val × Nat)) :=
  let hdrOk := if isRecv then writableAt m (.ptr b off sub) sizeofMsghdr else readableAt m (.ptr b off sub) sizeofMsghdr
  if !hdrOk then none
  else match readPtrAt m b off sub, readLeU32 m b (ptrAddOff off 8) sub,
             readPtrAt m b (ptrAddOff off 16) sub, readLeU64 m b (ptrAddOff off 24) sub,
             readPtrAt m b (ptrAddOff off 32) sub, readLeU64 m b (ptrAddOff off 40) sub with
    | some name, some nlen, some iov, some ilen, some ctrl, some clen =>
      let chk (v : Val) (n : Nat) := if n == 0 then liveOrNull m v else if isRecv then writableAt m v n else readableAt m v n
      if !(chk name nlen && chk ctrl clen && ilen ≤ 1024) then none
      else if ilen == 0 then if liveOrNull m iov then some (name, nlen, []) else none
      else match iov with
        | .ptr bi oi si => if readableAt m iov (ilen * sizeofIovec) then
            (readIovecs isRecv m bi oi si ilen 0).map (name, nlen, ·) else none
        | _ => none
    | _, _, _, _, _, _ => none

def sendmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bm om sm, .int .i32 _] =>
    if !isOpenFd os fd then .ub
    else match parseMsghdr false m bm om sm with
      | none => .ub
      | some (_, _, iovs) =>
        if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os
        else
          let maxRet : Nat := min (iovs.foldl (fun acc p => acc + p.2) 0) (2 ^ 63 - 1)
          okI64 (min maxRet (if o.num > 0 then o.num.toNat else maxRet)) m os
  | _ => .ub

def sendmmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, msgvecVal, .int .u32 vlen, .int .i32 _] =>
    if !isOpenFd os fd then .ub
    else if vlen.toNat == 0 then
      if !liveOrNull m msgvecVal then .ub else if o.fail then errI32 (oracleErrno o errnoEAGAIN) m os else okI32 0 m os
    else match msgvecVal with
      | .ptr bv ov sv =>
        if !writableAt m msgvecVal (vlen.toNat * sizeofMmsghdr) then .ub
        else
          let tots? := (List.range vlen.toNat).mapM fun i =>
            (parseMsghdr false m bv (ptrAddOff ov (i * sizeofMmsghdr)) sv).map fun r => r.2.2.foldl (fun acc p => acc + p.2) 0
          match tots? with
          | none => .ub
          | some totals =>
            if o.fail then errI32 (oracleErrno o errnoEAGAIN) m os
            else
              let cnt := min vlen.toNat (if o.num > 0 then o.num.toNat else vlen.toNat)
              let rec writeLens (mem : Mem) (i : Nat) : List Nat → Option Mem
                | [] => some mem
                | tot :: rest =>
                  let sent := match o.nums[i]? with | some k => if k > 0 then min tot k.toNat else tot | none => tot
                  (mem.writeBytes bv (ptrAddOff ov (i * sizeofMmsghdr + 56)) sv (leU32 sent)).bind (writeLens · (i + 1) rest)
              match writeLens m 0 (totals.take cnt) with | some m' => okI32 cnt m' os | none => .ub
      | _ => .ub
  | _ => .ub

private def scatterIovecs (m : Mem) (payload : List UInt8) : List (Val × Nat) → Option (Nat × Mem)
  | [] => some (0, m)
  | (baseVal, iovLen) :: rest =>
    if iovLen == 0 || payload.isEmpty then scatterIovecs m payload rest
    else
      let chunk := payload.take iovLen
      match baseVal with
      | .ptr bv ov sv =>
        (m.writeBytes bv ov sv (chunk.map MemByte.byte)).bind fun m1 =>
          (scatterIovecs m1 (payload.drop chunk.length) rest).map fun (w, m2) => (chunk.length + w, m2)
      | _ => none

private def recvIntoMsghdr (m : Mem) (b : BlockId) (off : Int64) (sub : SubObj)
    (payload : List UInt8) (peer? : Option (List UInt8)) (msgFlags : Int) (doWrite : Bool) : Option (Nat × Mem) :=
  (parseMsghdr true m b off sub).bind fun (msgName, nameLen, iovecs) =>
    if !doWrite then some (0, m)
    else (scatterIovecs m payload iovecs).bind fun (written, m1) =>
      let m2? := match msgName, peer? with
        | .ptr bn on sn, some peerBs =>
          (m1.writeBytes bn on sn ((peerBs.take nameLen).map MemByte.byte)).bind
            (·.writeBytes b (ptrAddOff off 8) sub (leU32 peerBs.length))
        | _, _ => some m1
      m2?.bind fun m2 => (m2.writeBytes b (ptrAddOff off 48) sub (leI32 msgFlags)).map (written, ·)

def recvmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr bm om sm, .int .i32 _] =>
    if !isOpenFd os fd then .ub
    else match recvIntoMsghdr m bm om sm o.bytes o.bytesList[0]? (o.nums[0]?.getD 0) (!o.fail) with
      | none => .ub
      | some (written, m') => if o.fail then errI64 (oracleErrno o errnoEAGAIN) m os else okI64 written m' os
  | _ => .ub

def recvmmsg (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, msgvecVal, .int .u32 vlen, .int .i32 _, tmoVal] =>
    if !(isOpenFd os fd && optReadable m tmoVal timespecBytes) then .ub
    else if vlen.toNat == 0 then
      if !liveOrNull m msgvecVal then .ub else if o.fail then errI32 (oracleErrno o errnoEAGAIN) m os else okI32 0 m os
    else match msgvecVal with
      | .ptr bv ov sv =>
        let allValid := writableAt m msgvecVal (vlen.toNat * sizeofMmsghdr) &&
          (List.range vlen.toNat).all fun i => (parseMsghdr true m bv (ptrAddOff ov (i * sizeofMmsghdr)) sv).isSome
        if !allValid then .ub
        else if o.fail then errI32 (oracleErrno o errnoEAGAIN) m os
        else
          let msgs := if o.bytesList.isEmpty then (if o.bytes.isEmpty then [] else [o.bytes]) else o.bytesList
          let cnt := min vlen.toNat (if o.num > 0 then min msgs.length o.num.toNat else msgs.length)
          let rec fill (mem : Mem) : Nat → Nat → Option Mem
            | 0, _ => some mem
            | n + 1, i =>
              let hdrOff := ptrAddOff ov (i * sizeofMmsghdr)
              (recvIntoMsghdr mem bv hdrOff sv (msgs[i]?.getD []) none (o.nums[i]?.getD 0) true).bind fun (w, m1) =>
                (m1.writeBytes bv (ptrAddOff hdrOff 56) sv (leU32 w)).bind (fill · n (i + 1))
          match fill m cnt 0 with | some m' => okI32 cnt m' os | none => .ub
      | _ => .ub
  | _ => .ub

def getsockopt (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _, .int .i32 _, optvalVal, .ptr bl ol sl] =>
    if !isOpenFd os fd then .ub
    else match readLeU32 m bl ol sl with
      | none => .ub
      | some cap =>
        if !(writableAt m (.ptr bl ol sl) 4 && (if cap == 0 then liveOrNull m optvalVal else writableAt m optvalVal cap)) then .ub
        else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os
        else
          let raw := if o.bytes.isEmpty then List.replicate (min cap 4) 0
            else if cap == 4 && o.bytes.length < 4 then o.bytes ++ List.replicate (4 - o.bytes.length) 0 else o.bytes
          let out := raw.take cap
          let m1? := if out.isEmpty then some m else match optvalVal with
            | .ptr bo oo so => m.writeBytes bo oo so (out.map MemByte.byte) | _ => none
          match m1?.bind (·.writeBytes bl ol sl (leU32 out.length)) with | some m2 => okI32 0 m2 os | none => .ub
  | _ => .ub

def setsockopt (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .int .i32 _, .int .i32 _, optvalVal, .int .u32 optlen] =>
    let optOk := if optlen.toNat == 0 then liveOrNull m optvalVal else readableAt m optvalVal optlen.toNat
    if !(isOpenFd os fd && optOk) then .ub
    else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os else okI32 0 m os
  | _ => .ub

private def sockAddrQuery (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, addrArg, .ptr bl ol sl] =>
    match unwrapSockaddrArg addrArg with
    | some (.ptr ba oa sa) =>
      if !isOpenFd os fd then .ub
      else match readLeU32 m bl ol sl with
        | none => .ub
        | some cap =>
          if !(writableAt m (.ptr bl ol sl) 4 && writableAt m (.ptr ba oa sa) cap) then .ub
          else if o.fail then errI32 (oracleErrno o errnoENOTCONN) m os
          else
            let raw := if o.bytes.isEmpty then List.replicate (min cap 16) 0 else o.bytes
            match (m.writeBytes ba oa sa ((raw.take cap).map MemByte.byte)).bind
                (·.writeBytes bl ol sl (leU32 (min raw.length (2 ^ 31 - 1)))) with
            | some m2 => okI32 0 m2 os | none => .ub
    | _ => .ub
  | _ => .ub

def getsockname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := sockAddrQuery o args m os
def getpeername (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome := sockAddrQuery o args m os

/-! ### 2. I/O Multiplexing (`poll`/`ppoll`, `select`/`pselect`, `epoll_*`) -/

private def pollCore (o : Oracle) (fdsVal : Val) (nfds : Nat) (m : Mem) (os : OSState) : ExtOutcome :=
  if nfds == 0 then
    if !liveOrNull m fdsVal then .ub else if o.fail then errI32 (oracleErrno o errnoEINTR) m os else okI32 0 m os
  else match fdsVal with
    | .ptr bf of_ sf =>
      if !writableAt m fdsVal (nfds * sizeofPollfd) then .ub
      else
        let fds? := (List.range nfds).mapM fun i =>
          (readLeI32 m bf (ptrAddOff of_ (i * sizeofPollfd)) sf).bind fun fdVal =>
            if fdVal < 0 || (os.openFds.contains (Int32.ofInt fdVal) && (readLeU16 m bf (ptrAddOff of_ (i * sizeofPollfd + 4)) sf).isSome)
            then some fdVal else none
        match fds? with
        | none => .ub
        | some fdList =>
          if o.fail then errI32 (oracleErrno o errnoEINTR) m os
          else
            let rec writeRev (mem : Mem) (i ready : Nat) : List Int → Option (Mem × Nat)
              | [] => some (mem, ready)
              | fdVal :: rest =>
                let rev16 := (BitVec.ofInt 16 (if fdVal < 0 then 0 else o.nums[i]?.getD 0)).toInt
                (mem.writeBytes bf (ptrAddOff of_ (i * sizeofPollfd + 6)) sf (leI16 rev16)).bind
                  (writeRev · (i + 1) (if rev16 != 0 then ready + 1 else ready) rest)
            match writeRev m 0 0 fdList with | some (m', ready) => okI32 ready m' os | none => .ub
    | _ => .ub

def poll (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [fdsVal, .int .u64 nfds, .int .i32 _] => pollCore o fdsVal nfds.toNat m os | _ => .ub

def ppoll (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [fdsVal, .int .u64 nfds, tmoVal, sigVal] =>
    if optReadable m tmoVal timespecBytes && optReadable m sigVal sigsetBytes then pollCore o fdsVal nfds.toNat m os else .ub
  | _ => .ub

private def selectCore (o : Oracle) (nfds : Int) (rfds wfds efds tmoVal : Val) (m : Mem) (os : OSState) : ExtOutcome :=
  let fdOk (v : Val) := match v with | .null => true | _ => writableAt m v fdSetBytes
  if !(fdOk rfds && fdOk wfds && fdOk efds && optReadable m tmoVal timespecBytes) then .ub
  else if nfds < 0 || nfds > 1024 then errI32 errnoEINVAL m os
  else if o.fail then errI32 (oracleErrno o errnoEINTR) m os
  else
    let nf := nfds.toNat
    let wr (mem : Mem) (v : Val) (mask? : Option (List UInt8)) : Option (Mem × Nat) := match v with
      | .ptr b off sub =>
        let bs := mask?.getD []
        let pad := (bs.take fdSetBytes) ++ List.replicate (fdSetBytes - min bs.length fdSetBytes) 0
        let bits := (List.range nf).foldl (fun acc i => acc + (((pad.getD (i / 8) 0).toNat >>> (i % 8)) &&& 1)) 0
        (mem.writeBytes b off sub (pad.map MemByte.byte)).map (·, bits)
      | _ => some (mem, 0)
    match (wr m rfds o.bytesList[0]?).bind fun (m1, c1) =>
          (wr m1 wfds o.bytesList[1]?).bind fun (m2, c2) =>
          (wr m2 efds o.bytesList[2]?).map fun (m3, c3) => (m3, c1 + c2 + c3) with
    | some (m', ready) => okI32 ready m' os | none => .ub

def select (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .i32 nfds, r, w, e, t] => selectCore o nfds.toInt r w e t m os | _ => .ub

def pselect (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 nfds, r, w, e, t, s] => if optReadable m s sigsetBytes then selectCore o nfds.toInt r w e t m os else .ub
  | _ => .ub

def epollCreate1 (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with | [.int .i32 _] => allocSockFd o m os | _ => .ub

def epollCtl (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 epfd, .int .i32 _, .int .i32 fd, evVal] =>
    if !(isOpenFd os epfd && isOpenFd os fd && optReadable m evVal sizeofEpollEvent) then .ub
    else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os else okI32 0 m os
  | _ => .ub

def epollWait (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 epfd, .ptr be oe se, .int .i32 maxevents, .int .i32 _] =>
    if !(isOpenFd os epfd && maxevents.toInt > 0 && writableAt m (.ptr be oe se) (maxevents.toInt.toNat * sizeofEpollEvent)) then .ub
    else if o.fail then errI32 (oracleErrno o errnoEINTR) m os
    else
      let cnt := min maxevents.toInt.toNat (o.bytes.length / sizeofEpollEvent)
      match m.writeBytes be oe se ((o.bytes.take (cnt * sizeofEpollEvent)).map MemByte.byte) with
      | some m' => okI32 cnt m' os | none => .ub
  | _ => .ub

def epollPwait (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [epfdVal, evVal, maxVal, tmoVal, sigVal] =>
    if optReadable m sigVal sigsetBytes then epollWait o [epfdVal, evVal, maxVal, tmoVal] m os else .ub
  | _ => .ub

/-! ### 3. DNS, Interfaces & Resolver Syscalls -/

private def allocOptRaw (o : Oracle) (idx : Nat) (dom : AllocDomain) (bs : List UInt8) (m : Mem) :
    Option (Val × Mem × Nat) :=
  if bs.isEmpty then some (.null, m, idx)
  else (allocRawBlock o idx 8 (by decide) .rw dom (bs.map MemByte.byte) m).map fun (p, m') => (p, m', idx + 1)

private def allocAddrinfoChain (o : Oracle) (m : Mem) (idx : Nat) (nextPtr : Val) : Nat → Option (Val × Mem)
  | 0 => some (nextPtr, m)
  | rem + 1 =>
    let fam := o.nums[4 * rem + 1]?.getD afInet
    let minLen : Nat := if fam == afInet6 then 28 else 16
    let saRaw := o.bytesList[2 * rem]?.getD []
    let saBs := if saRaw.length ≥ minLen then saRaw
      else if saRaw.isEmpty then
        let f := (BitVec.ofInt 16 fam).toNat
        [UInt8.ofNat (f &&& 0xff), UInt8.ofNat ((f >>> 8) &&& 0xff)] ++ List.replicate (minLen - 2) 0
      else saRaw ++ List.replicate (minLen - saRaw.length) 0
    let dom := AllocDomain.customHeap "addrinfo"
    (allocRawBlock o idx 8 (by decide) .rw dom (saBs.map MemByte.byte) m).bind fun (addrPtr, m1) =>
      let canonBs := o.bytesList[2 * rem + 1]?.getD []
      let step2 := if canonBs.isEmpty then some (.null, m1, idx + 1)
        else (allocCstrBlock o (idx + 1) .rw dom canonBs m1).map fun (p, m2) => (p, m2, idx + 2)
      step2.bind fun (canonPtr, m2, idx2) =>
        let nodeBs := leI32 (o.nums[4 * rem]?.getD 0) ++ leI32 fam ++ leI32 (o.nums[4 * rem + 2]?.getD 1) ++
          leI32 (o.nums[4 * rem + 3]?.getD 0) ++ leU32 saBs.length ++ List.replicate 4 (.byte 0) ++
          encodeValPtr addrPtr ++ encodeValPtr canonPtr ++ encodeValPtr nextPtr
        (allocRawBlock o idx2 8 (by decide) .rw dom nodeBs m2).bind fun (nodePtr, m3) =>
          allocAddrinfoChain o m3 (idx2 + 1) nodePtr rem

def getaddrinfo (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [nodeVal, serviceVal, hintsVal, .ptr bRes oRes sRes] =>
    let strOk : Val → Bool | .null => true | .ptr b off sub => (cstrBytes m b off sub false).isSome | _ => false
    if !(strOk nodeVal && strOk serviceVal && optReadable m hintsVal sizeofAddrinfo && writableAt m (.ptr bRes oRes sRes) 8) then .ub
    else if nodeVal == .null && serviceVal == .null then okI32 eaiNoname m os
    else if o.fail then okI32 (if (BitVec.ofInt 32 o.num).toInt != 0 then o.num else eaiNoname) m os
    else
      let k := min 64 (min (o.nums.length / 4) (o.bytesList.length / 2))
      if k == 0 then okI32 eaiNoname m os
      else match allocAddrinfoChain o m 0 .null k with
        | none => okI32 eaiMemory m os
        | some (headPtr, m1) => match writePtrAt m1 bRes oRes sRes headPtr with | some m2 => okI32 0 m2 os | none => .ub
  | _ => .ub

private def freeLinkedList (dom : AllocDomain) (nodeSize nextOff : Nat) (childOffs : List Nat) :
    Nat → Val → Mem → Option Mem
  | _, .null, m => some m
  | 0, _, _ => none
  | fuel + 1, .ptr b off sub, m =>
    if off != 0 then none
    else match m.blocks b with
      | none => none
      | some blk =>
        if blk.domain != dom || blk.size != nodeSize then none
        else
          (readPtrAt m b (ptrAddOff off nextOff) sub).bind fun nextPtr =>
            (childOffs.foldlM (fun mem co =>
              (readPtrAt mem b (ptrAddOff off co) sub).bind fun cp =>
                match cp with | .null => some mem | .ptr cb coff _ => if coff == 0 then mem.freeInDomain cb dom else none | _ => none) m).bind
              fun m1 => (m1.freeInDomain b dom).bind (freeLinkedList dom nodeSize nextOff childOffs fuel nextPtr)
  | _, _, _ => none

def freeaddrinfo (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [resVal] =>
    match freeLinkedList (.customHeap "addrinfo") sizeofAddrinfo 40 [24, 32] 256 resVal m with
    | some m' => .ok .void m' os | none => .ub
  | _ => .ub

def getnameinfo (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr ba oa sa, .int .u32 salen, hostVal, .int .u32 hostlen, servVal, .int .u32 servlen, .int .i32 _] =>
    let outOk (v : Val) (len : Nat) := match v with | .null => true | _ => if len == 0 then liveOrNull m v else writableAt m v len
    if !(readableAt m (.ptr ba oa sa) salen.toNat && outOk hostVal hostlen.toNat && outOk servVal servlen.toNat) then .ub
    else if o.fail then okI32 (if (BitVec.ofInt 32 o.num).toInt != 0 then o.num else eaiNoname) m os
    else
      let wr (mem : Mem) (v : Val) (len : Nat) (src : List UInt8) : Option Mem := match v with
        | .ptr b off sub => if len == 0 then some mem else mem.writeBytes b off sub ((src.take (len - 1) ++ [0]).map MemByte.byte)
        | _ => some mem
      match (wr m hostVal hostlen.toNat (o.bytesList[0]?.getD [])).bind (wr · servVal servlen.toNat (o.bytesList[1]?.getD [])) with
      | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

private def allocIfaddrsChain (o : Oracle) (m : Mem) (idx : Nat) (nextPtr : Val) : Nat → Option (Val × Mem)
  | 0 => some (nextPtr, m)
  | rem + 1 =>
    let dom := AllocDomain.customHeap "ifaddrs"
    let rawName := o.bytesList[3 * rem]?.getD []
    (allocCstrBlock o idx .rw dom (if rawName.isEmpty then stringToBytes "lo" else rawName) m).bind fun (namePtr, m1) =>
      (allocOptRaw o (idx + 1) dom (o.bytesList[3 * rem + 1]?.getD []) m1).bind fun (addrPtr, m2, idx2) =>
        (allocOptRaw o idx2 dom (o.bytesList[3 * rem + 2]?.getD []) m2).bind fun (maskPtr, m3, idx3) =>
          let nodeBs := encodeValPtr nextPtr ++ encodeValPtr namePtr ++
            leU32 (BitVec.ofInt 32 (o.nums[rem]?.getD 0)).toNat ++ List.replicate 4 (.byte 0) ++
            encodeValPtr addrPtr ++ encodeValPtr maskPtr ++ encodeValPtr .null ++ encodeValPtr .null
          (allocRawBlock o idx3 8 (by decide) .rw dom nodeBs m3).bind fun (nodePtr, m4) =>
            allocIfaddrsChain o m4 (idx3 + 1) nodePtr rem

def getifaddrs (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bRes oRes sRes] =>
    if !writableAt m (.ptr bRes oRes sRes) 8 then .ub
    else if o.fail then errI32 (oracleErrno o errnoENOMEM) m os
    else match allocIfaddrsChain o m 0 .null (min 64 o.nums.length) with
      | none => errI32 errnoENOMEM m os
      | some (headPtr, m1) => match writePtrAt m1 bRes oRes sRes headPtr with | some m2 => okI32 0 m2 os | none => .ub
  | _ => .ub

def freeifaddrs (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [ifaVal] =>
    match freeLinkedList (.customHeap "ifaddrs") sizeofIfaddrs 0 [8, 24, 32, 40, 48] 256 ifaVal m with
    | some m' => .ok .void m' os | none => .ub
  | _ => .ub

def ifNametoindex (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bn on sn] =>
    if (cstrBytes m bn on sn false).isNone then .ub
    else
      let idx := (BitVec.ofNat 32 o.num.toNat).toNat
      if o.fail || o.num ≤ 0 || idx == 0 then okU32 0 (setErrno m os (oracleErrno o errnoENXIO)) os else okU32 idx m os
  | _ => .ub

def ifIndextoname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .u32 _, .ptr bd od sd] =>
    if !writableAt m (.ptr bd od sd) ifNamesize then .ub
    else if o.fail then .ok .null (setErrno m os (oracleErrno o errnoENXIO)) os
    else
      let nameBs := (if o.bytes.isEmpty then stringToBytes "lo" else o.bytes).take (ifNamesize - 1)
      match m.writeBytes bd od sd ((nameBs ++ [0]).map MemByte.byte) with | some m' => .ok (.ptr bd od sd) m' os | none => .ub
  | _ => .ub

def gethostname (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [nameVal, .int .u64 len] =>
    if len.toNat == 0 then if liveOrNull m nameVal then errI32 errnoENAMETOOLONG m os else .ub
    else match nameVal with
      | .ptr bd od sd =>
        if !writableAt m nameVal len.toNat then .ub
        else if o.fail then errI32 (oracleErrno o errnoEINVAL) m os
        else
          let hostBs := if o.bytes.isEmpty then stringToBytes "localhost" else o.bytes
          if hostBs.length + 1 ≤ len.toNat then
            match m.writeBytes bd od sd ((hostBs ++ [0]).map MemByte.byte) with | some m' => okI32 0 m' os | none => .ub
          else
            match m.writeBytes bd od sd ((hostBs.take (len.toNat - 1) ++ [0]).map MemByte.byte) with
            | some m' => errI32 errnoENAMETOOLONG m' os | none => .ub
      | _ => .ub
  | _ => .ub

def resNinit (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] =>
    if !writableAt m (.ptr bs os_ ss) sizeofResState then .ub
    else if o.fail then errI32 (oracleErrno o errnoEIO) m os
    else match m.writeBytes bs os_ ss (List.replicate sizeofResState (.byte 0)) with | some m' => okI32 0 m' os | none => .ub
  | _ => .ub

def resNclose (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss] => if writableAt m (.ptr bs os_ ss) sizeofResState then .ok .void m os else .ub
  | _ => .ub

def resNsearch (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.ptr bs os_ ss, .ptr bd od sd, .int .i32 _, .int .i32 _, ansVal, .int .i32 anslen] =>
    let maxLen := anslen.toInt.toNat
    let ansOk := if maxLen == 0 then liveOrNull m ansVal else writableAt m ansVal maxLen
    if !(writableAt m (.ptr bs os_ ss) sizeofResState && (cstrBytes m bd od sd false).isSome && anslen.toInt ≥ 0 && ansOk) then .ub
    else if o.fail then errI32 (oracleErrno o errnoENOENT) m os
    else
      let chunk := o.bytes.take maxLen
      let m1? := if chunk.isEmpty then some m else match ansVal with
        | .ptr ba oa sa => m.writeBytes ba oa sa (chunk.map MemByte.byte) | _ => none
      match m1? with
      | some m' => okI32 (min (if o.num > o.bytes.length then o.num.toNat else o.bytes.length) (2 ^ 31 - 1)) m' os
      | none => .ub
  | _ => .ub

end Libc
