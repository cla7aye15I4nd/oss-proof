import Logic.Interface.WPRules

/-!
# Abstract POSIX / libc Function Summaries (`Logic.Interface.LibcAxioms`)

Part of the public `Logic/Interface/` layer (NEVER imports `Semantics/` or `Logic/Soundness/`).
Defines reusable, semantics-independent `FnSummary` specifications for standard libc and POSIX
functions (`fcntl`, `open`, `signal`, ...). Their soundness against `Semantics.OS.ExtStep`
is proven locally in `Logic.Soundness.LibcSound`.
-/

namespace Logic.Interface.Libc

open Core Logic.Interface

/-- Summary for POSIX `fcntl(fd, F_GETFD)` where `F_GETFD == 1`.
Returns either `-1` (error, e.g. `EBADF`) or any non-negative flags bitmask (e.g. `0`, `FD_CLOEXEC`). -/
def fcntlGetfdSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .i32, .int .i32]
  retTy := .int .i32
  variadic := true
  pre args := @IProp.pure L.Heap L.sepAlg (∃ fd : Int, args = [.int .i32 fd, .int .i32 1])
  post _args rv := @IProp.pure L.Heap L.sepAlg
    (∃ r : Int, rv = .int .i32 r ∧ (r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal)))

/-- Summary for 2-argument POSIX `open(path, flags)` on a static `.rodata` NUL-terminated C string literal.
Requires `O_CREAT` (`0x40`) and `O_TMPFILE` (`0x410000`) to be clear so no 3rd `mode_t` argument is needed.
Preserves `L.IsRoCStr` untouched and returns an in-range 32-bit `int` file descriptor. -/
def openRoCStrSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.int .i8)), .int .i32]
  retTy := .int .i32
  variadic := true
  pre args h :=
    ∃ p flags bs, args = [p, .int .i32 flags] ∧
      ((BitVec.ofInt 32 flags).toNat &&& 0x40) = 0 ∧
      ((BitVec.ofInt 32 flags).toNat &&& 0x410000) ≠ 0x410000 ∧
      L.IsRoCStr p bs h
  post args rv h :=
    (∃ fd : Int, rv = .int .i32 fd ∧ IntKind.i32.minVal ≤ fd ∧ fd ≤ IntKind.i32.maxVal) ∧
    (∃ p flags bs, args = [p, .int .i32 flags] ∧ L.IsRoCStr p bs h)

/-- Summary for POSIX `signal(signum, SIG_IGN)`.
Returns `SIG_DFL` (`NULL`), `SIG_IGN`, `SIG_ERR`, or any previous `void (*)(int)` handler. -/
def signalIgnSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := [.int .i32, .fnPtr .void [.int .i32] false]
  retTy := .fnPtr .void [.int .i32] false
  variadic := false
  pre args := @IProp.pure L.Heap L.sepAlg
    (∃ signum sig, args = [.int .i32 signum, .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sig] ∧
      sig.unqual = .fnPtr .void [.int .i32] false)
  post _args rv := @IProp.pure L.Heap L.sepAlg
    (rv = .null ∨ ∃ s sig, rv = .fnPtr s sig ∧
      sig.unqual = .fnPtr .void [.int .i32] false)

end Logic.Interface.Libc
