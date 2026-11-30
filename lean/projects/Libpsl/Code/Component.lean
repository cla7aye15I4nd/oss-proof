import C99.Component

/-!
# Public Suffix List Spec (`Libpsl.Spec`)

Top-down `Spec.Component` interface for `libpsl` (`psl.c`, `lookup_string_in_fixed_set.c`).
-/

namespace Libpsl.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of dynamically loaded `psl_ctx_t` handles (built-in context is global/ro). -/
structure ClientView where
  contexts : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.contexts = []

end ClientView

/-- Symbols imported from `libpsl.so.5` by Debian `libcurl.so.4`. -/
def libpslUsedSyms : List String :=
  [ "psl_builtin"
  , "psl_check_version_number"
  , "psl_free"
  , "psl_is_cookie_domain_acceptable"
  , "psl_is_public_suffix"
  , "psl_latest"
  ]

def libpslComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "libpsl"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Libpsl.Spec
