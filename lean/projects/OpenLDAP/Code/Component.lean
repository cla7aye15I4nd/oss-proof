import C99.Component

/-!
# OpenLDAP (`libldap` + `liblber`) Spec (`OpenLDAP.Spec`)

Top-down `Spec.Component` interface for `libldap` and `liblber` symbols
imported by Debian `libcurl.so.4` (`--with-lber-lib=lber`).
-/

namespace OpenLDAP.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of OpenLDAP connections, URL descriptors, messages, and BER allocations. -/
structure ClientView where
  ldapConns : List BlockId := []
  ldapMsgs : List BlockId := []
  urlDescs : List BlockId := []
  berAllocs : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}

def isEmpty (v : ClientView) : Prop :=
  v.ldapConns = [] ∧ v.ldapMsgs = [] ∧ v.urlDescs = [] ∧ v.berAllocs = []

end ClientView

/-- All 26 `libldap.so.2` + `liblber.so.2` symbols imported by Debian `libcurl.so.4`. -/
def openldapUsedSyms : List String :=
  [ "ber_bvfree", "ber_free", "ber_memfree", "ber_memvfree"
  , "ber_sockbuf_add_io", "ber_sockbuf_ctrl"
  , "ldap_abandon_ext", "ldap_err2string", "ldap_free_urldesc"
  , "ldap_get_attribute_ber", "ldap_get_dn_ber", "ldap_get_option"
  , "ldap_init_fd", "ldap_memfree", "ldap_msgfree", "ldap_msgtype"
  , "ldap_parse_result", "ldap_parse_sasl_bind_result"
  , "ldap_pvt_url_scheme2proto", "ldap_result", "ldap_sasl_bind"
  , "ldap_search_ext", "ldap_set_option", "ldap_start_tls"
  , "ldap_unbind_ext", "ldap_url_parse"
  ]

def openldapComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "openldap"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end OpenLDAP.Spec
