import C99.Component
import Curl.Code.Lib

/-!
# `curl-cli` Top-Down Component Spec (`Curl.Cli.Spec`)

Top-down `Spec.Component` interface and `main(int argc, char **argv)` contract for the
`curl` CLI frontend (`upstream/curl/src/*.c`).
-/

namespace Curl.Cli.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of CLI-level dynamic allocations (`GlobalConfig` / `OperationConfig` lists,
opened output file buffers, and the underlying `libcurl` client view). -/
structure CliView where
  configs : List BlockId := []
  outputs : List BlockId := []
  libcurlView : Curl.Lib.Spec.ClientView := Curl.Lib.Spec.ClientView.empty
  deriving DecidableEq, Repr, Inhabited

namespace CliView

def empty : CliView := {}

def isEmpty (v : CliView) : Prop :=
  v.configs = [] ∧ v.outputs = [] ∧ v.libcurlView.isEmpty

end CliView

/-- Top-level `main(int argc, char **argv)` contract for `curl-cli`:
requires valid CLI entry arguments on an initially empty `CliView` and guarantees
clean integer return with `v' = CliView.empty` (releasing all heap allocations). -/
def cliMainContract : FnContract CliView where
  fnName := "main"
  paramTys := [.int .i32, .ptr (.ptr (.int .i8))]
  variadic := false
  retTy := .int .i32
  pre := fun _ owned v m args =>
    v = CliView.empty ∧
    (∀ b, ¬ owned b) ∧
    ∃ (argc : BitVec 32) (argv : Val),
      args = [.int .i32 argc, argv] ∧
      0 < argc.toNat ∧
      ∃ ab aoff, argv = .ptr ab aoff ∧
        Writable m argv ((argc.toNat + 1) * 8) ∧
        (∀ i < argc.toNat, ∃ sb soff,
          m.readBytes ab (Int64.ofInt (aoff.toInt + (i * 8 : Nat))) 8 = some (Mem.encodePtr sb soff) ∧
          CString m (.ptr sb soff)) ∧
        m.readBytes ab (Int64.ofInt (aoff.toInt + (argc.toNat * 8 : Nat))) 8 = some Mem.encodeNull
  modSet := fun _ _ _ _ _ _ => True
  post := fun _ _ _ _ _ ret _ v' =>
    v' = CliView.empty ∧ ∃ code : BitVec 32, ret = .int .i32 code

def curlCliComponent
    (inv : Mem → CliView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → CliView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract CliView)) : Spec.Component where
  name := "curl-cli"
  View := CliView
  emptyView := CliView.empty
  isEmptyView := CliView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Curl.Cli.Spec
