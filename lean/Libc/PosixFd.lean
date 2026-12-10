import Libc.Common

/-!
# POSIX File-Descriptor & Signal Model (`Libc.PosixFd`)

Executable model of `open`, `close`, `read`, `fcntl(fd, F_GETFD)`, and
`signal(signum, SIG_IGN)` (which clears the signal's handler-table entry) with open-descriptor tracking. Results that depend on the
environment (the descriptor returned, the bytes read, failure) come from the oracle.
-/

namespace Libc

open Core Semantics

def close (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd] =>
    if Int32.ofInt fd.toInt ∈ os.openFds then
      let m' := if o.fail then setErrno m os (oracleErrno o errnoEIO) else m
      .ok (.int .i32 (if o.fail then BitVec.ofInt 32 (-1) else 0)) m' { os with openFds := os.openFds.erase (Int32.ofInt fd.toInt) }
    else .ub
  | _ => .ub

/-- The descriptor `open` returns: the oracle's choice when it is fresh and non-negative, else `-1`. -/
def openResult (o : Oracle) (os : OSState) : Int32 :=
  if o.fail = false ∧ 0 ≤ (Int32.ofInt o.num).toInt ∧ Int32.ofInt o.num ∉ os.openFds then Int32.ofInt o.num else -1

def «open» (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | .ptr b off sub :: .int .i32 flags :: rest =>
    if (m.strlenAt b off sub).isSome = true ∧ (openNeedsMode flags = true → hasModeArg rest = true) then
      let fd := openResult o os
      if fd == -1 then
        let m' := if openNeedsMode flags then setErrno m os (oracleErrno o errnoEACCES) else m
        .ok (.int .i32 (BitVec.ofInt 32 (-1))) m' os
      else
        .ok (.int .i32 (BitVec.ofInt 32 fd.toInt)) m { os with openFds := fd :: os.openFds }
    else .ub
  | _ => .ub

def read (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 fd, .ptr b off sub, .int .u64 cnt] =>
    if Int32.ofInt fd.toInt ∈ os.openFds ∧ writableAt m (.ptr b off sub) cnt.toNat = true then
      match if o.fail then none else m.writeBytes b off sub ((o.bytes.take (min cnt.toNat (2 ^ 63 - 1))).map MemByte.byte) with
      | some m' => .ok (.int .i64 (BitVec.ofNat 64 (o.bytes.take (min cnt.toNat (2 ^ 63 - 1))).length)) m' os
      | none => .ok (.int .i64 (BitVec.ofInt 64 (-1))) (if o.fail then setErrno m os (oracleErrno o errnoEIO) else m) os
    else .ub
  | _ => .ub

def fcntl (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 cmd] =>
    if cmd.toNat = posixFGetfd.toNat then
      .ok (.int .i32 (BitVec.ofInt 32 (if o.fail = false ∧ 0 ≤ (Int32.ofInt o.num).toInt then Int32.ofInt o.num else (-1 : Int32)).toInt)) m os
    else .ub
  | _ => .ub

def signal (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 signum, .fnPtr sym sig] =>
    if sym = ⟨some "__posix__", "SIG_IGN"⟩ ∧ sig.unqual = .fnPtr .void [.int .i32] false then
      .ok (if o.sym = ⟨none, ""⟩ then .null else .fnPtr o.sym sig) m (setSigHandler os signum.toInt (.fnPtr sym sig))
    else .ub
  | _ => .ub

end Libc
