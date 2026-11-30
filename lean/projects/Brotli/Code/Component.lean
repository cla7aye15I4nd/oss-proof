import C99.Component

/-!
# Brotli Decoder Spec (`Brotli.Spec`)

Top-down `Spec.Component` interface for `libbrotlidec` + `common` (`c/common`, `c/dec`).
-/

namespace Brotli.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of active `BrotliDecoderState` instances managed by `libbrotlidec`. -/
structure ClientView where
  decoders : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.decoders = []

end ClientView

/-- Symbols imported from `libbrotlidec.so.1` by Debian `libcurl.so.4`. -/
def brotliUsedSyms : List String :=
  [ "BrotliDecoderCreateInstance"
  , "BrotliDecoderDecompressStream"
  , "BrotliDecoderDestroyInstance"
  , "BrotliDecoderGetErrorCode"
  , "BrotliDecoderVersion"
  ]

def brotliComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "brotli"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Brotli.Spec
