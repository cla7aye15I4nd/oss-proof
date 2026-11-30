import C99.Composition
import X86_64.Composition
import Curl.Target
import Curl.Code.Lib
import Curl.Code.Cli
import Zlib.Code.Component
import Libpsl.Code.Component
import Libidn2.Code.Component
import Brotli.Code.Component
import Zstd.Code.Component
import Nghttp2.Code.Component
import Nghttp3.Code.Component
import Ngtcp2.Code.Component
import OpenSSL.Code.Component
import OpenSSL.Proofs.Cleanse
import Libssh2.Code.Component
import Rtmpdump.Code.Component
import Krb5.Code.Component
import OpenLDAP.Code.Component

/-!
# Top-Down Whole-Program Safety Reduction (`Curl.TopDown`)

Composes the 15 Debian default OpenSSL-flavour `curl-cli` components (`curl-cli`,
`libcurl`, and the 13 other verified libraries) together with verified x86-64
assembly contracts (`OPENSSL_cleanse` and future ASM routines), and proves that
component-level verification entails `Curl.Target.Goal.curl_cli_safety`.
-/

namespace Curl.TopDown

open C99 C99.Sem _root_.Spec Spec.Compose Curl.Target C99.Policy
open X86_64 X86_64.ABI X86_64.Proof

/-- Full 15-component stack for Debian default OpenSSL-flavour `curl-cli`:
`curl-cli` (`cliMainContract` + helper contracts), `libcurl`, all 13 library
components, and the linked x86-64 assembly contracts. -/
structure DebianStack where
  curlCliInv : Mem → Curl.Cli.Spec.CliView → BlockSet → Mem → OSState → Prop
  curlCliFrame : TypeEnv → Mem → Curl.Cli.Spec.CliView → BlockSet → Mem → Mem → OSState → OSState → Prop
  curlCliExtraContracts : List (FnContract Curl.Cli.Spec.CliView) := []
  libcurl : Spec.Component
  zlib : Spec.Component
  libpsl : Spec.Component
  libidn2 : Spec.Component
  brotli : Spec.Component
  zstd : Spec.Component
  nghttp2 : Spec.Component
  nghttp3 : Spec.Component
  ngtcp2 : Spec.Component
  openssl : Spec.Component
  libssh2 : Spec.Component
  rtmpdump : Spec.Component
  krb5 : Spec.Component
  openldap : Spec.Component
  asmContracts : List AsmContract := OpenSSL.Spec.opensslAsmContracts

/-- The top-level `curl-cli` component anchored at `Curl.Cli.Spec.cliMainContract`. -/
def DebianStack.curlCli (s : DebianStack) : Spec.Component :=
  Curl.Cli.Spec.curlCliComponent s.curlCliInv s.curlCliFrame
    (Curl.Cli.Spec.cliMainContract :: s.curlCliExtraContracts)

/-- All 15 components ordered top-down from `curl-cli` through `libcurl` to leaves. -/
def DebianStack.allComponents (s : DebianStack) : List Spec.Component :=
  [ s.curlCli
  , s.libcurl
  , s.zlib
  , s.libpsl
  , s.libidn2
  , s.brotli
  , s.zstd
  , s.nghttp2
  , s.nghttp3
  , s.ngtcp2
  , s.openssl
  , s.libssh2
  , s.rtmpdump
  , s.krb5
  , s.openldap
  ]

/-- Component + x86-64 ASM verification obligation for an initialized Debian `curl-cli` program. -/
def DebianStackVerified (s : DebianStack) (prog : Prog) (gEnv : Env)
    (asmProg : AsmProg) (m0 : Mem) (os0 : OSState) : Prop :=
  ComponentStackVerified prog gEnv strictC17 (curlExt asmProg prog) m0 os0
    s.allComponents EmptySet ∧
  (∀ c ∈ s.asmContracts, AsmContractSafe asmProg prog.fnProtos c)

/-- Top-down reduction theorem: if a `DebianStack` is verified for every initialized
`prog` emitted from `allCFiles` and `asmProg`, then the whole-program goal
`Curl.Target.Goal.curl_cli_safety` (safety, bounded termination, and zero heap leaks
from `main(argc, argv)`) holds. -/
theorem curl_cli_safety_of_stack (s : DebianStack)
    (allCFiles : List TU) (asmProg : AsmProg)
    (globBase staticBase strBase : Nat → UInt64) (errnoBase : UInt64)
    (hverified : ∀ prog gEnv m0 os0,
      initProg allCFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0) →
      DebianStackVerified s prog gEnv asmProg m0 os0) :
    Goal.curl_cli_safety allCFiles asmProg globBase staticBase strBase errnoBase := by
  intro prog gEnv m0 os0 hinit argc argv s0 hvalid hmain
  obtain ⟨hstack, _⟩ := hverified prog gEnv m0 os0 hinit
  have hcliV : ComponentVerified prog gEnv strictC17 (curlExt asmProg prog)
      m0 os0 s.curlCli EmptySet :=
    hstack s.curlCli (.head _)
  have hcall := hcliV.2.2 Curl.Cli.Spec.cliMainContract (.head _)
  rcases hvalid with ⟨hargcPos, ab, aoff, rfl, hneErrno, hneStr, hwr, hstrs, hnull⟩
  have hpre : Curl.Cli.Spec.cliMainContract.pre prog.tags EmptySet
      Curl.Cli.Spec.CliView.empty m0 [.int .i32 argc, .ptr ab aoff] := by
    refine ⟨rfl, fun _ h => h, argc, .ptr ab aoff, rfl, hargcPos, ab, aoff, rfl, hwr, ?_, hnull⟩
    intro i hi
    obtain ⟨sb, soff, hrb, _, _, hcstr⟩ := hstrs i hi
    exact ⟨sb, soff, hrb, hcstr⟩
  have hdisj : ∀ a ∈ ([.int .i32 argc, .ptr ab aoff] : List Val),
      DisjointFrom a (fun b => b = os0.errnoBlk ∨ os0.strerrorBlk = some b) := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · cases hb
    · simp only [PtrBlock, Option.some.injEq] at hb
      subst hb
      rintro (rfl | h)
      · exact hneErrno rfl
      · exact hneStr h
  have hs0 : (match prog.fnProtos Curl.Cli.Spec.cliMainContract.fnName with
      | some (retTy, paramTys, variadic) =>
        let fnTy := CTy.fnPtr retTy paramTys variadic
        (match ([.int .i32 argc, .ptr ab aoff] : List Val).reverse with
         | [] => some (.running (.expr (.ret (.rval (.fnPtr Curl.Cli.Spec.cliMainContract.fnName) fnTy) [.callFnF []]) .returnVal []) gEnv [] m0 os0 (.stop retTy))
         | last :: revInit =>
           let done := revInit.reverse.map (·, .void)
           some (.running (.expr (.ret (.rval last .void) [.callArgF Curl.Cli.Spec.cliMainContract.fnName fnTy done []]) .returnVal []) gEnv [] m0 os0 (.stop retTy))) = some s0
      | none => False) := by
    unfold cliMainState at hmain
    cases hproto : prog.fnProtos "main" with
    | none => simp [hproto] at hmain
    | some p =>
      rcases p with ⟨retTy, paramTys, variadic⟩
      rw [hproto] at hmain
      dsimp only [bind, Option.bind, pure] at hmain
      dsimp [Curl.Cli.Spec.cliMainContract, List.reverse, List.reverseAux, List.map]
      rw [hproto]
      exact hmain
  obtain ⟨hsafe, hterm, hret⟩ := hcall Curl.Cli.Spec.CliView.empty EmptySet m0 os0
    [.int .i32 argc, .ptr ab aoff] s0 hcliV.1 hpre hdisj hs0
  refine ⟨hsafe, hterm, ?_⟩
  intro ret m' os' hstar
  obtain ⟨owned', v', hpost, _, _, hleak, hempty⟩ := hret ret m' os' hstar
  have hv' : s.curlCli.isEmptyView v' := by
    change Curl.Cli.Spec.CliView.isEmpty v'
    rw [hpost.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnone : ∀ b, ¬ owned' b := hempty hv'
  exact NoHeapLeak.mono hleak (fun b hb => False.elim (hnone b hb))

/-- Initial stack invariant + verified OpenSSL x86-64 `OPENSSL_cleanse` composition helper. -/
theorem stack_init_and_asm_compose (s : DebianStack)
    {prog : Prog} {gEnv : Env} {asmProg : AsmProg} {m0 : Mem} {os0 : OSState}
    (hstack : ComponentStackVerified prog gEnv strictC17 (curlExt asmProg prog) m0 os0
      s.allComponents EmptySet)
    (hasm : ∀ c ∈ s.asmContracts, AsmContractSafe asmProg prog.fnProtos c) :
    StackInv s.allComponents m0 (stackEmptyView s.allComponents) EmptySet m0 os0 ∧
    (∀ c ∈ s.asmContracts, ∀ m os args asmArgs,
      args.length = c.paramTys.length →
      c.pre m args →
      args.mapM cValToAsmVal = some asmArgs →
      (∃ ret m', asmExt asmProg prog.fnProtos Libc.ExtStep c.fnName args m os (.ok ret m' os) ∧
        c.post m args ret m') ∧
      ¬ asmExt asmProg prog.fnProtos Libc.ExtStep c.fnName args m os .ub) :=
  ⟨stackInv_init_of_verified hstack, (compose_c_and_asm hasm).1⟩

/-- Wave 0 OpenSSL `OPENSSL_cleanse` contract is already satisfied for the pinned assembly. -/
theorem openssl_cleanse_ready (sigs : String → Option FnSig)
    (hsig : sigs "OPENSSL_cleanse" = some OpenSSL.opensslCleanseSig) :
    AsmContractSafe OpenSSL.opensslAsmProg sigs OpenSSL.opensslCleanseContract :=
  OpenSSL.openssl_cleanse_contract_safe sigs hsig

end Curl.TopDown
