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

namespace Zlib.Clients

/-- Translation units for the upstream MiniZip library and both executables on x86-64 Linux. -/
def minizipLinux : List C99.TU := [
  MiniZip.ioapi.sourceTU, MiniZip.mztools.sourceTU, MiniZip.unzip.sourceTU,
  MiniZip.zip.sourceTU, MiniZip.miniunz.sourceTU, MiniZip.minizip.sourceTU]

/-- C units from contrib for the pinned x86-64 Linux release configuration. -/
def contrib : List C99.TU := minizipLinux ++ [
  blast.sourceTU, blast_test.sourceTU, infback9.sourceTU, inftree9.sourceTU,
  puff.sourceTU, pufftest.sourceTU, bin_writer.sourceTU]

def allFiles : List C99.TU := Examples.SegmentedHeader.sourceTU :: contrib

end Zlib.Clients
