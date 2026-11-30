import C99.Component

/-!
# QUIC (`ngtcp2` + `ngtcp2_crypto_ossl`) Spec (`Ngtcp2.Spec`)

Top-down `Spec.Component` interface for `ngtcp2` QUIC transport connections and OpenSSL
QUIC crypto glue (`upstream/ngtcp2/lib/*.c` and `crypto/ossl/*.c`).
-/

namespace Ngtcp2.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of live `ngtcp2_conn` and `ngtcp2_crypto_ossl_ctx` handles. -/
structure ClientView where
  conns : List BlockId := []
  osslCtxs : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.conns = [] ∧ v.osslCtxs = []

end ClientView

/-- Core `ngtcp2` and `ngtcp2_crypto_ossl` calls observed in `upstream/curl/lib/vquic/*.c`. -/
def ngtcp2UsedSyms : List String :=
  [ "ngtcp2_addr_init"
  , "ngtcp2_ccerr_default"
  , "ngtcp2_ccerr_set_application_error"
  , "ngtcp2_ccerr_set_liberr"
  , "ngtcp2_ccerr_set_tls_alert"
  , "ngtcp2_conn_client_new"
  , "ngtcp2_conn_del"
  , "ngtcp2_conn_get_ccerr"
  , "ngtcp2_conn_get_expiry"
  , "ngtcp2_conn_get_handshake_completed"
  , "ngtcp2_conn_handle_expiry"
  , "ngtcp2_conn_open_bidi_stream"
  , "ngtcp2_conn_open_uni_stream"
  , "ngtcp2_conn_read_pkt"
  , "ngtcp2_conn_shutdown_stream"
  , "ngtcp2_conn_write_connection_close"
  , "ngtcp2_conn_writev_stream"
  , "ngtcp2_crypto_ossl_configure_client_session"
  , "ngtcp2_crypto_ossl_ctx_del"
  , "ngtcp2_crypto_ossl_ctx_new"
  , "ngtcp2_crypto_ossl_init"
  , "ngtcp2_err_is_fatal"
  , "ngtcp2_settings_default"
  , "ngtcp2_strerror"
  , "ngtcp2_transport_params_default"
  , "ngtcp2_version"
  ]

def ngtcp2Component
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "ngtcp2"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Ngtcp2.Spec
