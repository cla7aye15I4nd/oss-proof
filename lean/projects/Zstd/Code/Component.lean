import C99.Component

/-!
# Zstandard Decoder Spec (`Zstd.Spec`)

Top-down `Spec.Component` interface for `libzstd` decompression closure
(`lib/common/*.c`, `lib/decompress/*.c`, and `huf_decompress_amd64.S`).
-/

namespace Zstd.Spec

open C99 C99.Sem _root_.Spec

/-- Abstract view of active `ZSTD_DStream` instances managed by `libzstd`. -/
structure ClientView where
  dstreams : List BlockId := []
  deriving DecidableEq, Repr, Inhabited

namespace ClientView

def empty : ClientView := {}
def isEmpty (v : ClientView) : Prop := v.dstreams = []

end ClientView

/-- Symbols imported from `libzstd.so.1` by Debian `libcurl.so.4`. -/
def zstdUsedSyms : List String :=
  [ "ZSTD_createDStream"
  , "ZSTD_decompressStream"
  , "ZSTD_freeDStream"
  , "ZSTD_isError"
  , "ZSTD_versionNumber"
  ]

/-- ELF x86-64 assembly entrypoints in `upstream/zstd/lib/decompress/huf_decompress_amd64.S`. -/
def zstdAsmSyms : List String :=
  [ "HUF_decompress4X1_usingDTable_internal_fast_asm_loop"
  , "HUF_decompress4X2_usingDTable_internal_fast_asm_loop"
  ]

def zstdComponent
    (inv : Mem → ClientView → BlockSet → Mem → OSState → Prop)
    (cf : TypeEnv → Mem → ClientView → BlockSet → Mem → Mem → OSState → OSState → Prop)
    (contracts : List (FnContract ClientView)) : Spec.Component where
  name := "zstd"
  View := ClientView
  emptyView := ClientView.empty
  isEmptyView := ClientView.isEmpty
  Protected := fun _ owned _ _ b => owned b
  ClientFrame := cf
  Inv := inv
  contracts := contracts

end Zstd.Spec
