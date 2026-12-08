import Libc.Common

/-!
# POSIX File-Descriptor & Signal Specifications (`Libc.PosixFd`)

Adversarial specifications of `open`, `close`, `read`, `fcntl(fd, F_GETFD)`, and
`signal(signum, SIG_IGN)` with open-FD double-close tracking.
-/

namespace Libc

open Core Semantics

inductive PosixFdOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | close_ok (fd : Int32) (m : Mem) (os : OSState) (hopen : fd ∈ os.openFds) :
      PosixFdOk pol "close" [.int .i32 (BitVec.ofInt 32 fd.toInt)] m os
        (.int .i32 0) m { os with openFds := os.openFds.erase fd }
  | close_err (fd : Int32) (m : Mem) (os : OSState) (hopen : fd ∈ os.openFds) :
      PosixFdOk pol "close" [.int .i32 (BitVec.ofInt 32 fd.toInt)] m os
        (.int .i32 (BitVec.ofInt 32 (-1))) m { os with openFds := os.openFds.erase fd }
  | open_ok (b : BlockId) (off : Int64) (sub : SubObj) (plen : Nat) (flags : BitVec 32) (rest : List Val) (fd : Int32) (m : Mem) (os : OSState)
      (hpath : m.strlenAt b off sub = some plen)
      (hfd : fd = -1 ∨ (0 ≤ fd.toInt ∧ fd ∉ os.openFds)) :
      PosixFdOk pol "open" (.ptr b off sub :: .int .i32 flags :: rest) m os
        (.int .i32 (BitVec.ofInt 32 fd.toInt)) m (if fd == -1 then os else { os with openFds := fd :: os.openFds })
  | read_ok (fd : Int32) (b : BlockId) (off : Int64) (sub : SubObj) (cnt k : Nat) (bs : List UInt8) (m m' : Mem) (os : OSState)
      (hopen : fd ∈ os.openFds) (hk : k ≤ min cnt (2 ^ 63 - 1)) (hlen : bs.length = k)
      (hwr : m.writeBytes b off sub (bs.map MemByte.byte) = some m') :
      PosixFdOk pol "read" [.int .i32 (BitVec.ofInt 32 fd.toInt), .ptr b off sub, .int .u64 (BitVec.ofNat 64 cnt)]
        m os (.int .i64 (BitVec.ofNat 64 k)) m' os
  | read_err (fd : Int32) (b : BlockId) (off : Int64) (sub : SubObj) (cnt : Nat) (m : Mem) (os : OSState)
      (hopen : fd ∈ os.openFds) :
      PosixFdOk pol "read" [.int .i32 (BitVec.ofInt 32 fd.toInt), .ptr b off sub, .int .u64 (BitVec.ofNat 64 cnt)]
        m os (.int .i64 (BitVec.ofInt 64 (-1))) m os
  | fcntl_getfd_ok (fd : BitVec 32) (res : Int32) (m : Mem) (os : OSState)
      (hres : res = -1 ∨ 0 ≤ res.toInt) :
      PosixFdOk pol "fcntl" [.int .i32 fd, .int .i32 posixFGetfd] m os
        (.int .i32 (BitVec.ofInt 32 res.toInt)) m os
  | signal_ign_ok (signum : BitVec 32) (sig : CTy) (ret : Val) (m : Mem) (os : OSState)
      (hsig : sig.unqual = .fnPtr .void [.int .i32] false)
      (hret : ret = .null ∨ ∃ sym, ret = .fnPtr sym sig) :
      PosixFdOk pol "signal" [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] m os ret m os

end Libc
