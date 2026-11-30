import C99
import Zlib.Code.«abi.h»
import Zlib.Code.«gzclose.c»
import Zlib.Code.«zutil.c»
import Zlib.Code.«adler32.c»
import Zlib.Code.«compress.c»
import Zlib.Code.«uncompr.c»
import Zlib.Code.«inftrees.c»
import Zlib.Code.«inffast.c»
import Zlib.Code.«crc32.c»
import Zlib.Code.«trees.c»
import Zlib.Code.«infback.c»
import Zlib.Code.«inflate.c»
import Zlib.Code.«deflate.c»
import Zlib.Code.«gzlib.c»
import Zlib.Code.«gzread.c»
import Zlib.Code.«gzwrite.c»

namespace Zlib

/-- Header files emitted verbatim into the standalone C output directory. -/
def allHeaders : List C99.TU := Zlib.Headers.allABIHeaders

/-- All 15 C translation units of patched zlib 1.4.0.1-motley. -/
def allTUs : List C99.TU := [
  Zlib.Gzclose.gzcloseTU,
  Zlib.Zutil.zutilTU,
  Zlib.Adler32.adler32TU,
  Zlib.Compress.compressTU,
  Zlib.Uncompr.uncomprTU,
  Zlib.Inftrees.inftreesTU,
  Zlib.Inffast.inffastTU,
  Zlib.Crc32.crc32TU,
  Zlib.Trees.treesTU,
  Zlib.Infback.infbackTU,
  Zlib.Inflate.inflateTU,
  Zlib.Deflate.deflateTU,
  Zlib.Gzlib.gzlibTU,
  Zlib.Gzread.gzreadTU,
  Zlib.Gzwrite.gzwriteTU
]

/-- Combined list of emitted headers and translation units. -/
def allFiles : List C99.TU := allHeaders ++ allTUs

/-- All 86 Verus-style public API contracts embedded across the translation units. -/
def allContracts : List (C99.FnContract Zlib.Spec.ClientView) :=
  Zlib.Gzclose.gzcloseTUContracts ++
  Zlib.Zutil.zutilTUContracts ++
  Zlib.Adler32.adler32TUContracts ++
  Zlib.Compress.compressTUContracts ++
  Zlib.Uncompr.uncomprTUContracts ++
  Zlib.Inftrees.inftreesTUContracts ++
  Zlib.Inffast.inffastTUContracts ++
  Zlib.Crc32.crc32TUContracts ++
  Zlib.Trees.treesTUContracts ++
  Zlib.Infback.infbackTUContracts ++
  Zlib.Inflate.inflateTUContracts ++
  Zlib.Deflate.deflateTUContracts ++
  Zlib.Gzlib.gzlibTUContracts ++
  Zlib.Gzread.gzreadTUContracts ++
  Zlib.Gzwrite.gzwriteTUContracts

/-- Linked C99 program built from all translation units and shared tag declarations. -/
def prog : C99.Prog :=
  let p := C99.Sem.progOfTUs allFiles
  { p with fnProtos := fun sym =>
      if sym == "LSEEK" then p.fnProtos "lseek64" else p.fnProtos sym }

end Zlib
