import C99.Component

/-!
# GSSAPI / Kerberos (`krb5`) Spec (`Krb5.Spec`)

Top-down `Spec.Component` interface for MIT Kerberos GSSAPI client symbols
imported by Debian `libcurl.so.4`.
-/

namespace Krb5.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of GSS security contexts, internal names, and output token buffers. -/
structure ClientView where
  secContexts : List BlockId := []
  names : List BlockId := []
  buffers : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}

def isEmpty (v : ClientView) : Prop :=
  v.secContexts = [] ∧ v.names = [] ∧ v.buffers = []

end ClientView

/-- All 10 GSSAPI entrypoints (plus `gss_C_NT_HOSTBASED_SERVICE` OID) imported from `libgssapi_krb5.so.2`. -/
def krb5UsedSyms : List String :=
  [ "gss_delete_sec_context"
  , "gss_display_name"
  , "gss_display_status"
  , "gss_import_name"
  , "gss_init_sec_context"
  , "gss_inquire_context"
  , "gss_release_buffer"
  , "gss_release_name"
  , "gss_unwrap"
  , "gss_wrap"
  ]

def krb5Component
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "krb5"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Krb5.Spec
