import C99.Component

/-!
# SSH2 (`libssh2`) Spec (`Libssh2.Spec`)

Top-down `Spec.Component` interface for `libssh2` (`upstream/libssh2/src/*.c`),
covering sessions, channels, SFTP subsystems/handles, knownhosts, and SSH agents.
-/

namespace Libssh2.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of `libssh2` heap-managed handles. -/
structure ClientView where
  initialized : Bool := false
  sessions : List BlockId := []
  channels : List BlockId := []
  sftpSessions : List BlockId := []
  sftpHandles : List BlockId := []
  agents : List BlockId := []
  knownHosts : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}

def isEmpty (v : ClientView) : Prop :=
  v.initialized = false ∧ v.sessions = [] ∧ v.channels = [] ∧
  v.sftpSessions = [] ∧ v.sftpHandles = [] ∧ v.agents = [] ∧ v.knownHosts = []

end ClientView

/-- Representative `libssh2.so.1` symbols imported by Debian `libcurl.so.4`. -/
def libssh2UsedSyms : List String :=
  [ "libssh2_init", "libssh2_exit", "libssh2_version"
  , "libssh2_session_init_ex", "libssh2_session_free", "libssh2_session_handshake"
  , "libssh2_session_disconnect_ex", "libssh2_channel_free", "libssh2_channel_read_ex"
  , "libssh2_channel_write_ex", "libssh2_sftp_init", "libssh2_sftp_shutdown"
  , "libssh2_sftp_open_ex", "libssh2_sftp_close_handle", "libssh2_sftp_read", "libssh2_sftp_write"
  , "libssh2_knownhost_init", "libssh2_knownhost_free"
  , "libssh2_agent_init", "libssh2_agent_free"
  ]

def libssh2Component
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "libssh2"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Libssh2.Spec
