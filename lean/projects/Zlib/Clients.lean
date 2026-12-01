import Zlib
import Zlib.Code.examples.«segmented-header.c»
import Zlib.Code.contrib.minizip.«ioapi.c»
import Zlib.Code.contrib.minizip.«mztools.c»
import Zlib.Code.contrib.minizip.«unzip.c»
import Zlib.Code.contrib.minizip.«zip.c»
import Zlib.Code.contrib.minizip.«miniunz.c»
import Zlib.Code.contrib.minizip.«minizip.c»
import Zlib.Code.contrib.blast.«blast-test.c»
import Zlib.Code.contrib.blast.«blast.c»
import Zlib.Code.contrib.infback9.«infback9.c»
import Zlib.Code.contrib.infback9.«inftree9.c»
import Zlib.Code.contrib.puff.«bin-writer.c»
import Zlib.Code.contrib.puff.«puff.c»
import Zlib.Code.contrib.puff.«pufftest.c»

import Zlib.Code.examples.«enough.c»
import Zlib.Code.examples.«fitblk.c»
import Zlib.Code.examples.«gun.c»
import Zlib.Code.examples.«gzappend.c»
import Zlib.Code.examples.«gzjoin.c»
import Zlib.Code.examples.«gzlog.c»
import Zlib.Code.examples.«gznorm.c»
import Zlib.Code.examples.«zpipe.c»
import Zlib.Code.examples.«zran.c»
import Zlib.Code.test.«example.c»
import Zlib.Code.test.«infcover.c»
import Zlib.Code.test.«minigzip.c»

namespace Zlib.Clients

/-- Translation units for the upstream MiniZip library and both executables on x86-64 Linux. -/
def minizipLinux : List C99.TU := [
  MiniZip.ioapi.sourceTU, MiniZip.mztools.sourceTU, MiniZip.unzip.sourceTU,
  MiniZip.zip.sourceTU, MiniZip.miniunz.sourceTU, MiniZip.minizip.sourceTU]

/-- C units from contrib for the pinned x86-64 Linux release configuration. -/
def contrib : List C99.TU := minizipLinux ++ [
  blast.sourceTU, blast_test.sourceTU, infback9.sourceTU, inftree9.sourceTU,
  puff.sourceTU, pufftest.sourceTU, bin_writer.sourceTU]

/-- The examples directory and the C programs in the upstream test directory for this release. -/
def examples : List C99.TU := [
  Examples.enough.sourceTU, Examples.fitblk.sourceTU, Examples.gun.sourceTU,
  Examples.gzappend.sourceTU, Examples.gzjoin.sourceTU, Examples.gzlog.sourceTU,
  Examples.gznorm.sourceTU, Examples.zpipe.sourceTU, Examples.zran.sourceTU,
  Examples.example.sourceTU, Examples.infcover.sourceTU, Examples.minigzip.sourceTU]

def allFiles : List C99.TU := Examples.SegmentedHeader.sourceTU :: (examples ++ contrib)

/-- The two programs have separate entry points and each links one archive implementation. -/
inductive MiniZipCommand where
  | minizip
  | miniunz

/-- Client objects linked alongside libz in the upstream Linux Makefile. -/
def MiniZipCommand.units : MiniZipCommand → List C99.TU
  | .minizip => [MiniZip.minizip.sourceTU, MiniZip.zip.sourceTU, MiniZip.ioapi.sourceTU]
  | .miniunz => [MiniZip.miniunz.sourceTU, MiniZip.unzip.sourceTU, MiniZip.ioapi.sourceTU]

/-- The executable links the selected client units against the pinned libz implementation. -/
abbrev MiniZipCommand.program (cmd : MiniZipCommand) : C99.Prog :=
  C99.Sem.progOfTUs (Zlib.allFiles ++ cmd.units)

end Zlib.Clients
