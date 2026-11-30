import C99.Component
import C99.Policy
import X86_64.ABI

namespace Curl.Target

open C99 C99.Sem X86_64 X86_64.ABI Spec C99.Policy

/-- Initial execution state calling `main(argc, argv)` of `curl-cli`. -/
def cliMainState (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState)
    (argc : BitVec 32) (argv : Val) : Option RunState := do
  let (retTy, paramTys, variadic) ← prog.fnProtos "main"
  let fnTy := CTy.fnPtr retTy paramTys variadic
  return .running
    (.expr (.ret (.rval argv .void) [.callArgF "main" fnTy [(.int .i32 argc, .void)] []]) .returnVal [])
    gEnv [] m os (.stop retTy)

/-- Valid POSIX `argc` / `argv` preconditions at `curl` CLI process entry:
`argv[0..argc)` are NUL-terminated C strings and `argv[argc] == NULL`, all
disjoint from OS `errno` and `strerror` blocks. -/
def ValidCliEntry (m : Mem) (os : OSState) (argc : BitVec 32) (argv : Val) : Prop :=
  0 < argc.toNat ∧
  ∃ ab aoff, argv = .ptr ab aoff ∧
    ab ≠ os.errnoBlk ∧ os.strerrorBlk ≠ some ab ∧
    Writable m argv ((argc.toNat + 1) * 8) ∧
    (∀ i < argc.toNat, ∃ sb soff,
      m.readBytes ab (Int64.ofInt (aoff.toInt + (i * 8 : Nat))) 8 = some (Mem.encodePtr sb soff) ∧
      sb ≠ os.errnoBlk ∧ os.strerrorBlk ≠ some sb ∧
      CString m (.ptr sb soff)) ∧
    m.readBytes ab (Int64.ofInt (aoff.toInt + (argc.toNat * 8 : Nat))) 8 = some Mem.encodeNull

/-- Linked C99 + x86-64 external handler combining verified assembly TUs
(`X86_64.ABI.asmExt`) with the safety-only libc/POSIX model (`C99.Libc.ExtStep`). -/
def curlExt (asmProg : AsmProg) (prog : Prog) : ExtHandler :=
  asmExt asmProg prog.fnProtos Libc.ExtStep

/-- Top-level whole-program memory safety, bounded termination (under finite
OS read/network budget), and leak-freedom goal for Debian default `curl-cli`
and all linked C99 and x86-64 assembly translation units. -/
def Goal.curl_cli_safety
    (allCFiles : List TU) (asmProg : AsmProg)
    (globBase staticBase strBase : Nat → UInt64) (errnoBase : UInt64) : Prop :=
  ∀ prog gEnv m0 os0,
    initProg allCFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0) →
    ∀ argc argv s0,
      ValidCliEntry m0 os0 argc argv →
      cliMainState prog gEnv m0 os0 argc argv = some s0 →
      Safe prog strictC17 (curlExt asmProg prog) s0 ∧
      (os0.readBudget.isSome → TerminatesSafely prog strictC17 (curlExt asmProg prog) s0) ∧
      ∀ ret m' os',
        Star (Step prog strictC17 (curlExt asmProg prog)) s0 (.returned ret m' os') →
        NoHeapLeak m0 m' EmptySet

end Curl.Target
