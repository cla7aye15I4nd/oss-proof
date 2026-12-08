import Libc.Common
import Libc.Alloc
import Libc.MemStr
import Libc.PosixFd
import Libc.Builtins

/-!
# Composed C11 / POSIX External-Call Specification (`Libc`)

Composes the modular library sub-specifications (`AllocOk`, `MemStrOk`,
`PosixFdOk`, `BuiltinsOk`) into the `Semantics.ExtHandler` `Libc.ExtStep`.
Completely decoupled from pure C11 operational semantics (`Semantics.Step`).
-/

namespace Libc

open Core Semantics

/-- Composed non-UB transition relation across all modeled C11/POSIX/builtin externals. -/
inductive ExtOk (pol : SemPolicy) :
    String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | alloc : AllocOk pol fn args m os ret m' os' → ExtOk pol fn args m os ret m' os'
  | memStr : MemStrOk pol fn args m os ret m' os' → ExtOk pol fn args m os ret m' os'
  | posixFd : PosixFdOk pol fn args m os ret m' os' → ExtOk pol fn args m os ret m' os'
  | builtins : BuiltinsOk pol fn args m os ret m' os' → ExtOk pol fn args m os ret m' os'

/-- Parameter-level UB precondition evaluated BEFORE output non-determinism
(prevents `read`/`strftime`/`snprintf` OOB writes and `open(O_CREAT)` missing-mode UB from hiding). -/
def ExtPre (pol : SemPolicy) (fn : String) (args : List Val) (m : Mem) (os : OSState) : Prop :=
  (∃ ret m' os', ExtOk pol fn args m os ret m' os') ∧
  match fn, args with
  | "read", [_, .ptr b off sub, .int .u64 cnt] =>
    ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sub off cnt.toNat = true
  | "strftime", [.ptr bd od sd, .int .u64 maxSz, _, _] =>
    0 < maxSz.toNat ∧ ∃ blk, m.blocks bd = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sd od maxSz.toNat = true
  | "snprintf", dst :: .int .u64 maxSz :: _ =>
    0 < maxSz.toNat → ∃ bd od sd blk, dst = .ptr bd od sd ∧ m.blocks bd = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sd od maxSz.toNat = true
  | "open", _ :: .int .i32 flags :: rest =>
    openNeedsMode flags = true →
      ∃ m0 rest', rest = .int .i32 m0 :: rest' ∨ rest = .int .u32 m0 :: rest'
  | _, _ => True

/-- Standard C11/POSIX external-call handler implementing `Semantics.ExtHandler`. -/
def ExtStep : ExtHandler := fun pol fn args m os out =>
  match out with
  | .ok ret m' os' => ExtPre pol fn args m os ∧ ExtOk pol fn args m os ret m' os'
  | .ub => ¬ ExtPre pol fn args m os

end Libc
