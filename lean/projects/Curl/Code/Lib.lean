import C99.Component

/-!
# `libcurl` Top-Down Component Spec (`Curl.Lib.Spec`)

Top-down `Spec.Component` interface for `libcurl` (`upstream/curl/lib/*.c` and subdirectories
`curlx`, `vauth`, `vdns`, `vquic`, `vssh`, `vtls`). Tracks global initialization, `CURL` easy
handles, `CURLM` multi handles, `curl_slist` chains, `curl_mime`, `CURLU` URL handles, and
`CURLSH` share handles.
-/

namespace Curl.Lib.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract handle inventory managed by `libcurl`. -/
structure ClientView where
  globalInitCount : Nat := 0
  easyHandles : List BlockId := []
  multiHandles : List BlockId := []
  slists : List BlockId := []
  mimeHandles : List BlockId := []
  urlHandles : List BlockId := []
  shareHandles : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}

def isEmpty (v : ClientView) : Prop :=
  v.globalInitCount = 0 ∧
  v.easyHandles = [] ∧
  v.multiHandles = [] ∧
  v.slists = [] ∧
  v.mimeHandles = [] ∧
  v.urlHandles = [] ∧
  v.shareHandles = []

end ClientView

/-- Core `libcurl` public API entrypoints used by Debian `curl-cli` (`tool_*.c`). -/
def libcurlCliEntrySyms : List String :=
  [ "curl_global_init", "curl_global_cleanup"
  , "curl_easy_init", "curl_easy_cleanup", "curl_easy_setopt", "curl_easy_perform"
  , "curl_easy_getinfo", "curl_easy_reset", "curl_easy_duphandle", "curl_easy_strerror"
  , "curl_multi_init", "curl_multi_cleanup", "curl_multi_add_handle", "curl_multi_remove_handle"
  , "curl_multi_perform", "curl_multi_poll", "curl_multi_info_read", "curl_multi_strerror"
  , "curl_slist_append", "curl_slist_free_all"
  , "curl_mime_init", "curl_mime_free", "curl_mime_addpart", "curl_mime_name"
  , "curl_mime_data", "curl_mime_filedata", "curl_mime_filename", "curl_mime_type"
  , "curl_url", "curl_url_cleanup", "curl_url_set", "curl_url_get"
  , "curl_share_init", "curl_share_cleanup", "curl_share_setopt"
  , "curl_free", "curl_version", "curl_version_info"
  ]

def libcurlComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "libcurl"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Curl.Lib.Spec
