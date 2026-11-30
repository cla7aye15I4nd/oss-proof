import Curl.Code
import Curl.Proofs.TopDown
import Curl.Proofs.Smoke.CleanseCaller
import C99.Logic
import Curl.Target

/-!
# `curl` command-line tool: the safety target (`Curl.Safety`)

`curl_cli_safety` is one safety target among peers: each library has its own
`<library>_safety` theorem stating that its spec table is valid in every program that
links it. This file only connects a valid whole-program table to the process entry
state `Curl.Target.cliMainState`, yielding the trusted `C99.Sem.Safe`.

The table `Γ` is the union of the libraries' tables. Entries not yet verified enter
through the libraries' own `unproven` hypotheses, so the statement below is already
kernel-checked today and becomes unconditional as those lists empty.
-/

namespace Curl

open C99 C99.Sem C99.Logic Curl.Target C99.Policy

/-- **Memory safety of the `curl` command-line tool**, from a valid spec table that
contains `main`: no execution from the process entry state reaches undefined
behaviour. -/
theorem curl_cli_safety {prog : Prog} {ext : ExtHandler} {G : PMem} {Γ : SpecTable}
    (hΓ : ∀ n, TableValid prog strictC17 ext G Γ n)
    {S : FnSpec} (hmain : Γ "main" = some S)
    (hproto : prog.fnProtos "main" = some (S.retTy, S.paramTys, S.variadic))
    {gEnv : Env} {m : Mem} {os : OSState} {argc : BitVec 32} {argv : Val} {s0 : RunState}
    (hs0 : cliMainState prog gEnv m os argc argv = some s0)
    {args : List Val} {g : S.ghost} {h F : PMem}
    (hco : coerceCallArgs m S.paramTys S.variadic [(.int .i32 argc, .void), (argv, .void)] =
      some args)
    (hpre : S.pre g args h) (hro : S.ro g args F) (hH : Holds m h F) (hG : PMem.Sub G F)
    (hret : ∀ rv h' m', S.post g args rv h' →
      S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    Safe prog strictC17 ext s0 := by
  simp only [cliMainState, hproto, bind, Option.bind, pure, Option.some.injEq] at hs0
  subst hs0
  exact entry_safe hΓ hmain (stepDet_callArg_last ..) rfl hco hpre hro hH hG hret

end Curl
