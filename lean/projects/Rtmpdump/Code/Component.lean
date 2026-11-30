import C99.Component

/-!
# RTMP (`librtmp`) Spec (`Rtmpdump.Spec`)

Top-down `Spec.Component` interface for `librtmp` (`upstream/rtmpdump/librtmp/*.c`, OpenSSL backend).
-/

namespace Rtmpdump.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of heap-allocated `RTMP` connection handles. -/
structure ClientView where
  handles : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.handles = []

end ClientView

/-- All 10 `librtmp.so.1` symbols imported by Debian `libcurl.so.4`. -/
def rtmpdumpUsedSyms : List String :=
  [ "RTMP_Alloc"
  , "RTMP_Close"
  , "RTMP_Connect1"
  , "RTMP_ConnectStream"
  , "RTMP_Free"
  , "RTMP_Init"
  , "RTMP_Read"
  , "RTMP_SetBufferMS"
  , "RTMP_SetupURL"
  , "RTMP_Write"
  ]

def rtmpdumpComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "rtmpdump"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Rtmpdump.Spec
