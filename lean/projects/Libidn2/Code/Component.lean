import C99.Component

/-!
# IDNA2008 Spec (`Libidn2.Spec`)

Top-down `Spec.Component` interface for `libidn2` runtime conversion/lookup APIs.
-/

namespace Libidn2.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of caller-visible strings returned by `idn2_lookup_ul` / `idn2_to_unicode_8z8z`
that must be released via `idn2_free`. -/
structure ClientView where
  outStrings : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.outStrings = []

end ClientView

/-- Symbols imported from `libidn2.so.0` by Debian `libcurl.so.4`. -/
def libidn2UsedSyms : List String :=
  [ "idn2_check_version"
  , "idn2_free"
  , "idn2_lookup_ul"
  , "idn2_to_unicode_8z8z"
  ]

def libidn2Component
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "libidn2"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Libidn2.Spec
