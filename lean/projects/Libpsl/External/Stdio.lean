import C99.Spec

/-!
# External stdio and stat boundary for libpsl's `runtime=no` build

This module specifies the source-level calls in `Code.Stream` and `Code.Stat`.
On the pinned x86-64 glibc build, the source names `fopen` and `stat` link via
the large-file ABI to ELF symbols `fopen64` and `stat64`; the contracts below
are still indexed by the C source names used in the translated bodies. The
opaque `FILE *` carries an external handle token, not a modeled libc object or
a mock filesystem. File contents and syscall scheduling remain external choices.

Only C-level validity requirements are imposed on the arguments: terminated
strings, live stream handles, and writable destination ranges. The relations
allow streamValid/read/stat failures, EOF, and short reads. Successful reads require
concrete initialized bytes; every memory effect is confined to the output
range (plus the modeled `errno` cell). No termination or positive-read claim
is made for these external calls.
-/

namespace Libpsl.External.Stdio

open C99 Machine

/-- C source names covered by this component; `fopen`/`stat` resolve to
`fopen64`/`stat64` in the pinned x86-64 glibc ELF ABI. -/
def coveredSymbols : List String := ["fopen", "fclose", "feof", "fgets", "fread", "stat"]

/-- Runtime interpretation of external open-stream capabilities. Pointer shape
alone never makes a stream valid; the FFI supplies this predicate. -/
abbrev OpenStream := Mem → BlockId → Prop

/-- A C `FILE *` denotes the base pointer of a block carrying the open-stream
capability. -/
def StreamHandle (streamValid : OpenStream) (m : Mem) (p : Val) : Prop :=
  ∃ b, p = .ptr b 0 ∧ streamValid m b

/-- The errno update is the only non-output memory effect allowed by failures.
Leaving errno alone is also allowed (for implementations that do not set it). -/
def ErrnoEffect (m m' : Mem) (os : OSState) : Prop :=
  m' = m ∨ ∃ e : Int32, Libc.writeErrno m os e = some m'

/-- A finite OS read budget bounds and records bytes consumed by stdio. With no
budget, the external file operation has no artificial bound. -/
def ReadBudgetAfter (os os' : OSState) (consumed : Nat) : Prop :=
  os'.errnoBlk = os.errnoBlk ∧ os'.strerrorBlk = os.strerrorBlk ∧
    match os.readBudget with
    | none => os'.readBudget = none
    | some rem => consumed ≤ rem ∧ os'.readBudget = some (rem - consumed)

/-- A successful stat result initializes the seconds field at the Linux
x86-64 `struct stat` offset used by `Code.Stat` (88), while padding and other
fields are left unconstrained. -/
def HasStatMtime (bytes : List MemByte) : Prop :=
  ∃ preBytes : List MemByte, ∃ postBytes : List MemByte, ∃ sec : BitVec 64,
    bytes = preBytes ++ Mem.encodeInt .i64 sec ++ postBytes ∧
    preBytes.length = 88 ∧ postBytes.length = 48

/-- Output bytes of successful `fgets`: at least the terminator, at most `n`
bytes including the terminator. Earlier bytes may contain NULs from the file. -/
def FgetsBytes (n : Nat) (bytes : List UInt8) : Prop :=
  0 < bytes.length ∧ bytes.length ≤ n ∧ bytes.getLast? = some 0 ∧
    (bytes.length = 1 → n = 1)

/-- A null buffer is usable only for a zero-byte `fread`; otherwise writes
must be an ordinary bounded `writeBytes` update to the supplied block. -/
def WriteBuffer (m : Mem) (buf : Val) (bytes : List MemByte) (m' : Mem) : Prop :=
  (buf = .null ∧ bytes = [] ∧ m' = m) ∨
  ∃ b off, buf = .ptr b off ∧ m.writeBytes b off bytes = some m'

/-- Valid C call domains. These conditions describe the external C ABI itself;
they do not constrain libpsl's paths, files, or other public inputs. -/
def ValidCall (streamValid : OpenStream) (fn : String) (args : List Val) (m : Mem) : Prop :=
  match fn, args with
  | "fopen", [path, mode] => C99.Spec.CString m path ∧ C99.Spec.CString m mode
  | "fclose", [fp] => StreamHandle streamValid m fp
  | "feof", [fp] => StreamHandle streamValid m fp
  | "fgets", [buf, .int .i32 n, fp] =>
      0 < n.toInt ∧ (∃ b off, buf = .ptr b off ∧
        C99.Spec.Writable m (.ptr b off) n.toInt.toNat) ∧ StreamHandle streamValid m fp
  | "fread", [buf, .int .u64 size, .int .u64 count, fp] =>
      size.toNat * count.toNat < 2 ^ 64 ∧
      C99.Spec.OptWritable m buf (size.toNat * count.toNat) ∧ StreamHandle streamValid m fp
  | "stat", [path, buf] => C99.Spec.CString m path ∧
      (∃ b off, buf = .ptr b off ∧ C99.Spec.Writable m (.ptr b off) 144)
  | _, _ => False

/-- Calls are indexed by their C source names, argument ABI values, memory and
OS state. Every constructor is an allowed non-UB return transition. -/
inductive Step (streamValid : OpenStream) : String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | fopen_fail (path mode : Val) (m m' : Mem) (os : OSState)
      (hp : C99.Spec.CString m path) (hm : C99.Spec.CString m mode)
      (he : ErrnoEffect m m' os) :
      Step streamValid "fopen" [path, mode] m os .null m' os
  | fopen_ok (path mode : Val) (m m' : Mem) (os : OSState)
      (hp : C99.Spec.CString m path) (hm : C99.Spec.CString m mode)
      (b : BlockId) (halloc : m.alloc 1 1 .rw .heap 0 (fun _ => .undef)
        (by decide) (by decide) (by decide) = (b, m'))
      (hh : streamValid m' b) :
      Step streamValid "fopen" [path, mode] m os (.ptr b 0) m' os
  | fclose_ok (b : BlockId) (m m' : Mem) (os : OSState)
      (hh : streamValid m b) (hfree : m.free b = some m') (hclosed : ¬ streamValid m' b) :
      Step streamValid "fclose" [.ptr b 0] m os (.int .i32 (BitVec.ofInt 32 0)) m' os
  | fclose_error (b : BlockId) (m m1 m' : Mem) (os : OSState) (e : Int32)
      (hh : streamValid m b) (hfree : m.free b = some m1) (hclosed : ¬ streamValid m1 b)
      (herr : Libc.writeErrno m1 os e = some m') :
      Step streamValid "fclose" [.ptr b 0] m os (.int .i32 (BitVec.ofInt 32 (-1))) m' os
  | feof_ok (b : BlockId) (m : Mem) (os : OSState) (r : BitVec 32)
      (hh : streamValid m b) (hr : r = 0 ∨ r = 1) :
      Step streamValid "feof" [.ptr b 0] m os (.int .i32 r) m os
  | fgets_error (b : BlockId) (off : Int64) (n : BitVec 32) (fb : BlockId)
      (fo : Int64) (m m1 m' : Mem) (os os' : OSState) (e : Int32)
      (hn : 0 < n.toInt) (hw : C99.Spec.Writable m (.ptr fb fo) n.toInt.toNat)
      (hh : streamValid m b) (fragment : List MemByte)
      (hpartial : fragment.length ≤ n.toInt.toNat) (consumed : Nat)
      (hconsumed : consumed < n.toInt.toNat)
      (hwrite : m.writeBytes fb fo fragment = some m1)
      (herr : Libc.writeErrno m1 os e = some m')
      (hh' : streamValid m' b) (hbudget : ReadBudgetAfter os os' consumed) :
      Step streamValid "fgets" [.ptr fb fo, .int .i32 n, .ptr b 0] m os .null m' os'
  | fgets_eof (b : BlockId) (n : BitVec 32) (fb : BlockId) (fo : Int64)
      (m : Mem) (os : OSState) (hn : 0 < n.toInt)
      (hw : C99.Spec.Writable m (.ptr fb fo) n.toInt.toNat)
      (hh : streamValid m b) :
      Step streamValid "fgets" [.ptr fb fo, .int .i32 n, .ptr b 0] m os .null m os
  | fgets_ok (b : BlockId) (n : BitVec 32) (fb : BlockId) (fo : Int64)
      (m m' : Mem) (os os' : OSState) (bytes : List UInt8)
      (hn : 0 < n.toInt) (hw : C99.Spec.Writable m (.ptr fb fo) n.toInt.toNat)
      (hh : streamValid m b) (hbytes : FgetsBytes n.toInt.toNat bytes)
      (hwrite : m.writeBytes fb fo (bytes.map MemByte.byte) = some m')
      (hh' : streamValid m' b)
      (hbudget : ReadBudgetAfter os os' (bytes.length - 1)) :
      Step streamValid "fgets" [.ptr fb fo, .int .i32 n, .ptr b 0] m os (.ptr fb fo) m' os'
  | fread (b : BlockId) (size count items : BitVec 64) (buf : Val)
      (m m' : Mem) (os os' : OSState) (bytes : List UInt8) (consumed : Nat)
      (hw : C99.Spec.OptWritable m buf (size.toNat * count.toNat))
      (hh : streamValid m b) (hitems : items.toNat ≤ count.toNat)
      (hcompleteCount : items.toNat =
        if size.toNat = 0 then 0 else consumed / size.toNat)
      (hcomplete : items.toNat * size.toNat ≤ consumed)
      (hconsumed : consumed ≤ size.toNat * count.toNat)
      (hbytes : bytes.length = consumed)
      (hwrite : WriteBuffer m buf (bytes.map MemByte.byte) m')
      (hh' : streamValid m' b)
      (hbudget : ReadBudgetAfter os os' consumed) :
      Step streamValid "fread" [buf, .int .u64 size, .int .u64 count, .ptr b 0] m os
        (.int .u64 items) m' os'
  | fread_eof (b : BlockId) (size count : BitVec 64) (buf : Val)
      (m : Mem) (os : OSState)
      (hw : C99.Spec.OptWritable m buf (size.toNat * count.toNat))
      (hh : streamValid m b) :
      Step streamValid "fread" [buf, .int .u64 size, .int .u64 count, .ptr b 0] m os
        (.int .u64 0) m os
  | fread_error (b : BlockId) (size count : BitVec 64) (buf : Val)
      (m m' : Mem) (os : OSState) (e : Int32)
      (hw : C99.Spec.OptWritable m buf (size.toNat * count.toNat))
      (hh : streamValid m b) (herr : Libc.writeErrno m os e = some m')
      (hh' : streamValid m' b) :
      Step streamValid "fread" [buf, .int .u64 size, .int .u64 count, .ptr b 0] m os
        (.int .u64 0) m' os
  | stat_error (path : Val) (sb : BlockId) (so : Int64) (m m1 m' : Mem)
      (os : OSState) (e : Int32) (hp : C99.Spec.CString m path)
      (hw : C99.Spec.Writable m (.ptr sb so) 144) (bytes : List MemByte)
      (hlen : bytes.length = 144) (hwrite : m.writeBytes sb so bytes = some m1)
      (herr : Libc.writeErrno m1 os e = some m') :
      Step streamValid "stat" [path, .ptr sb so] m os (.int .i32 (BitVec.ofInt 32 (-1))) m' os
  | stat_error_unchanged (path : Val) (sb : BlockId) (so : Int64) (m m' : Mem)
      (os : OSState) (hp : C99.Spec.CString m path)
      (hw : C99.Spec.Writable m (.ptr sb so) 144) (he : ErrnoEffect m m' os) :
      Step streamValid "stat" [path, .ptr sb so] m os (.int .i32 (BitVec.ofInt 32 (-1))) m' os
  | stat_ok (path : Val) (sb : BlockId) (so : Int64) (m m' : Mem)
      (os : OSState) (bytes : List MemByte) (hp : C99.Spec.CString m path)
      (hw : C99.Spec.Writable m (.ptr sb so) 144) (hlen : bytes.length = 144)
      (htime : HasStatMtime bytes) (hwrite : m.writeBytes sb so bytes = some m') :
      Step streamValid "stat" [path, .ptr sb so] m os (.int .i32 0) m' os

/-- Outcome relation formed directly from the fixed transition relation. -/
def Outcome (streamValid : OpenStream) (fn : String) (args : List Val) (m : Mem) (os : OSState) :
    ExtOutcome → Prop
  | .ok rv m' os' => Step streamValid fn args m os rv m' os'
  | .ub => ¬ ValidCall streamValid fn args m

/-- Handler formed directly from the fixed transition relation. -/
def model (streamValid : OpenStream) : ExtHandler := fun fn args m os out => Outcome streamValid fn args m os out

/-- Fixed, handler-parametric obligations for precisely the six stdio/stat
source names used by the `runtime=no` translation. This is a relation contract,
not an unrestricted per-call precondition supplied by libpsl callers. -/
structure StdioContracts (ext : ExtHandler) (streamValid : OpenStream) : Prop where
  fopen : ∀ args m os out, ext "fopen" args m os out ↔ Outcome streamValid "fopen" args m os out
  fclose : ∀ args m os out, ext "fclose" args m os out ↔ Outcome streamValid "fclose" args m os out
  feof : ∀ args m os out, ext "feof" args m os out ↔ Outcome streamValid "feof" args m os out
  fgets : ∀ args m os out, ext "fgets" args m os out ↔ Outcome streamValid "fgets" args m os out
  fread : ∀ args m os out, ext "fread" args m os out ↔ Outcome streamValid "fread" args m os out
  stat : ∀ args m os out, ext "stat" args m os out ↔ Outcome streamValid "stat" args m os out

end Libpsl.External.Stdio
