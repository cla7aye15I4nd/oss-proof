import C99.Component

/-!
# HTTP/2 (`nghttp2`) Spec (`Nghttp2.Spec`)

Top-down `Spec.Component` interface for `nghttp2` framing, flow control, and HPACK decoding.
Includes a callback frame stability predicate (`CallbackSafe`) for `nghttp2_session_callbacks`.
-/

namespace Nghttp2.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of `nghttp2` options, callbacks, sessions, and active HTTP/2 stream IDs. -/
structure ClientView where
  options : List BlockId := []
  callbacks : List BlockId := []
  sessions : List (BlockId × List Int) := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}

def isEmpty (v : ClientView) : Prop :=
  v.options = [] ∧ v.callbacks = [] ∧ v.sessions = []

end ClientView

/-- Callback frame requirement: user callbacks invoked during `nghttp2_session_mem_recv` /
`nghttp2_session_send` preserve `nghttp2`'s own session-owned heap blocks. -/
def CallbackSafe (cbBlocks owned : BlockSet) : Prop :=
  DisjointSets cbBlocks owned

/-- Key `nghttp2` entrypoints imported by Debian `libcurl.so.4`. -/
def nghttp2UsedSyms : List String :=
  [ "nghttp2_http2_strerror"
  , "nghttp2_is_fatal"
  , "nghttp2_option_del"
  , "nghttp2_option_new"
  , "nghttp2_option_set_no_auto_window_update"
  , "nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation"
  , "nghttp2_pack_settings_payload"
  , "nghttp2_priority_spec_init"
  , "nghttp2_session_callbacks_del"
  , "nghttp2_session_callbacks_new"
  , "nghttp2_session_callbacks_set_error_callback"
  , "nghttp2_session_callbacks_set_on_begin_headers_callback"
  , "nghttp2_session_callbacks_set_on_data_chunk_recv_callback"
  , "nghttp2_session_callbacks_set_on_frame_recv_callback"
  , "nghttp2_session_callbacks_set_on_frame_send_callback"
  , "nghttp2_session_callbacks_set_on_header_callback"
  , "nghttp2_session_callbacks_set_on_invalid_frame_recv_callback"
  , "nghttp2_session_callbacks_set_on_stream_close_callback"
  , "nghttp2_session_callbacks_set_send_callback"
  , "nghttp2_session_check_request_allowed"
  , "nghttp2_session_client_new3"
  , "nghttp2_session_consume"
  , "nghttp2_session_del"
  , "nghttp2_session_get_local_window_size"
  , "nghttp2_session_get_remote_settings"
  , "nghttp2_session_get_remote_window_size"
  , "nghttp2_session_get_stream_effective_local_window_size"
  , "nghttp2_session_get_stream_effective_recv_data_length"
  , "nghttp2_session_get_stream_remote_window_size"
  , "nghttp2_session_get_stream_user_data"
  , "nghttp2_session_mem_recv"
  , "nghttp2_session_resume_data"
  , "nghttp2_session_send"
  , "nghttp2_session_set_local_window_size"
  , "nghttp2_session_set_stream_user_data"
  , "nghttp2_session_upgrade2"
  , "nghttp2_session_want_read"
  , "nghttp2_session_want_write"
  , "nghttp2_strerror"
  , "nghttp2_submit_goaway"
  , "nghttp2_submit_ping"
  , "nghttp2_submit_priority"
  , "nghttp2_submit_request"
  , "nghttp2_submit_rst_stream"
  , "nghttp2_submit_settings"
  , "nghttp2_submit_window_update"
  , "nghttp2_version"
  ]

def nghttp2Component
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "nghttp2"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Nghttp2.Spec
