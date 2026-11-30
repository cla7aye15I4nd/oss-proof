import C99.Component
import X86_64.ABI
import OpenSSL.Code.crypto.Cleanse

/-!
# OpenSSL (`libssl` + `libcrypto`) Spec (`OpenSSL.Spec`)

Top-down `Spec.Component` interface for OpenSSL C99 + x86-64 perlasm routines
used by `libcurl.so.4` (`181` `libcrypto` + `66` `libssl` dynamic symbols), anchored
at Wave 0 by verified `OpenSSL.opensslCleanseContract`.
-/

namespace OpenSSL.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract handle inventory for OpenSSL contexts, sessions, BIOs, X.509 stores/certs, and EVP objects. -/
structure ClientView where
  sslCtxs : List BlockId := []
  sslSessions : List BlockId := []
  bios : List BlockId := []
  x509Stores : List BlockId := []
  x509Objs : List BlockId := []
  evpObjs : List BlockId := []
  bnObjs : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}

def isEmpty (v : ClientView) : Prop :=
  v.sslCtxs = [] ∧ v.sslSessions = [] ∧ v.bios = [] ∧
  v.x509Stores = [] ∧ v.x509Objs = [] ∧ v.evpObjs = [] ∧ v.bnObjs = []

end ClientView

/-- x86-64 ELF assembly contracts provided by OpenSSL (Wave 0: `OPENSSL_cleanse`). -/
def opensslAsmContracts : List X86_64.ABI.AsmContract :=
  [OpenSSL.opensslCleanseContract]

def opensslComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "openssl"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end OpenSSL.Spec
