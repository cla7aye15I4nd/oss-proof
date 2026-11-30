import C99.Component

/-!
# HTTP/3 & QPACK (`nghttp3`) Spec (`Nghttp3.Spec`)

Top-down `Spec.Component` interface for `nghttp3` HTTP/3 connections, QPACK tables, and streams
called by `curl/lib/vquic/*.c` under Debian `--with-nghttp3`.
-/

namespace Nghttp3.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of active `nghttp3_conn` handles and bound control/QPACK/request streams. -/
structure ClientView where
  conns : List (BlockId × List Int) := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.conns = []

end ClientView

/-- `nghttp3` API functions observed in `upstream/curl/lib/vquic/*.c`. -/
def nghttp3UsedSyms : List String :=
  [ "nghttp3_conn_add_ack_offset"
  , "nghttp3_conn_add_write_offset"
  , "nghttp3_conn_bind_control_stream"
  , "nghttp3_conn_bind_qpack_streams"
  , "nghttp3_conn_block_stream"
  , "nghttp3_conn_client_new"
  , "nghttp3_conn_close_stream"
  , "nghttp3_conn_del"
  , "nghttp3_conn_read_stream"
  , "nghttp3_conn_resume_stream"
  , "nghttp3_conn_set_stream_user_data"
  , "nghttp3_conn_shutdown_stream_read"
  , "nghttp3_conn_shutdown_stream_write"
  , "nghttp3_conn_submit_request"
  , "nghttp3_conn_unblock_stream"
  , "nghttp3_conn_writev_stream"
  , "nghttp3_err_infer_quic_app_error_code"
  , "nghttp3_rcbuf_get_buf"
  , "nghttp3_settings_default"
  , "nghttp3_strerror"
  , "nghttp3_version"
  ]

def nghttp3Component
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "nghttp3"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Nghttp3.Spec
